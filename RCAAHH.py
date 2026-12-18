"""
RCAAHH — النسخة المستقلة بلغة Python
المتطلبات: pip install cryptography

الطبقات الست المتسلسلة:
R: Reverse Hybrid Cipher (RHC) — S-Box ديناميكي + Feistel + 411 خطوة
C: ChaCha20 (20 جولة ARX)
A: AES-256-CTR
A: AES-256-GCM
H: HMAC-SHA-512
H: HMAC-SHA-256
"""

import hashlib
import hmac
import os
import struct
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

TOTAL_IDEAS = 411
EULER_E = "271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901"
INV_E   = "036787944117144232159552377016146086744581113103176783450783680169746149574489980335714727434591964374662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195"

burned_keys: set[str] = set()  # قائمة المفاتيح المستهلكة (Burn-After-Decrypt)


def _u32(val: int) -> int:
    return val & 0xFFFFFFFF


def _imul32(a: int, b: int) -> int:
    return ((a & 0xFFFFFFFF) * (b & 0xFFFFFFFF)) & 0xFFFFFFFF


def _rotl8(v: int, n: int) -> int:
    n &= 7
    return ((v << n) | (v >> (8 - n))) & 0xFF if n else (v & 0xFF)


def _rotr8(v: int, n: int) -> int:
    n &= 7
    return ((v >> n) | (v << (8 - n))) & 0xFF if n else (v & 0xFF)


def _rev8(v: int) -> int:
    x = v & 0xFF
    o = 0
    for _ in range(8):
        o = (o << 1) | (x & 1)
        x >>= 1
    return o & 0xFF


def _nib8(v: int) -> int:
    return (((v & 0x0F) << 4) | ((v & 0xF0) >> 4)) & 0xFF


def _gray_enc8(v: int) -> int:
    return (v ^ (v >> 1)) & 0xFF


def _gray_dec8(g: int) -> int:
    v = g & 0xFF
    v ^= v >> 4
    v ^= v >> 2
    v ^= v >> 1
    return v & 0xFF


def _rotl32(v: int, n: int) -> int:
    return _u32((v << n) | (v >> (32 - n)))


def generate_random_key(byte_len: int = 24) -> str:
    return os.urandom(byte_len).hex()


# اشتقاق المفاتيح المستقلة لجميع طبقات RCAAHH عبر PBKDF2 + SHA-512
def derive_keys(secret_key: str, salt32: bytes, iterations: int = 120000) -> dict[str, bytes]:
    iters = max(1000, int(iterations))
    raw = hashlib.pbkdf2_hmac("sha512", secret_key.encode("utf-8"), salt32, iters, dklen=160)
    rhc_key64 = hmac.new(raw[128:160], salt32, hashlib.sha512).digest()
    return {
        "rhcKey64": rhc_key64,
        "chachaKey": raw[0:32],
        "aesCtrKey": raw[32:64],
        "aesGcmKey": raw[64:96],
        "hmac512Key": raw[96:128],
    }


# [R] الطبقة 1: شفرة الهجين العكسي (RHC)
def build_dynamic_sbox(key64: bytes, data_len: int, secret_word: str) -> tuple[list[int], list[int]]:
    s_fwd = list(range(256))
    s_inv = [0] * 256
    word_bytes = secret_word.encode("utf-8")
    seed = _u32(0x6A09E667 ^ _imul32(data_len, 0x517CC1B7))

    for i in range(64):
        wb = word_bytes[i % len(word_bytes)] if word_bytes else 0x5A
        if wb == 0:
            wb = 0x5A
        ed = ord(EULER_E[i % len(EULER_E)]) - 48
        id_ = ord(INV_E[i % len(INV_E)]) - 48
        seed = _imul32(seed ^ key64[i] ^ wb ^ (ed * 19 + id_ * 7), 0x01000193)

    for i in range(255, 0, -1):
        km = key64[i & 63]
        wb = word_bytes[i % len(word_bytes)] if word_bytes else 0x3C
        if wb == 0:
            wb = 0x3C
        ed = ord(EULER_E[i % len(EULER_E)]) - 48
        seed = _u32(_imul32(seed ^ km ^ wb ^ ed, 0x2545F491) + i)
        j = seed % (i + 1)
        s_fwd[i], s_fwd[j] = s_fwd[j], s_fwd[i]

    for i in range(256):
        s_inv[s_fwd[i]] = i
    return s_fwd, s_inv


def feistel4(buf: bytes, key64: bytes, iv16: bytes, rev: bool) -> bytearray:
    out = bytearray(buf)
    quads = len(out) // 4
    for q in range(quads):
        o = q * 4
        b0, b1, b2, b3 = out[o], out[o + 1], out[o + 2], out[o + 3]
        if not rev:
            for s in range(4):
                k = key64[(q + s) & 63]
                iv = iv16[(q + s) & 15]
                ed = ord(EULER_E[(q * 4 + s) % len(EULER_E)]) - 48
                nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF
                nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xFF)) & 0xFF
                b1, b3, b0, b2 = b2, b0, nb0, nb2
        else:
            for s in range(3, -1, -1):
                k = key64[(q + s) & 63]
                iv = iv16[(q + s) & 15]
                ed = ord(EULER_E[(q * 4 + s) % len(EULER_E)]) - 48
                ob0, ob2 = b3, b1
                ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF
                ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xFF)) & 0xFF
                b0, b1, b2, b3 = ob0, ob1, ob2, ob3
        out[o], out[o + 1], out[o + 2], out[o + 3] = b0, b1, b2, b3
    return out


def ideas411(buf: bytearray, key64: bytes, iv16: bytes, rounds: int, rev: bool) -> bytes:
    out = bytearray(buf)
    n = len(out)
    for step in range(TOTAL_IDEAS):
        id_ = (TOTAL_IDEAS - step) if rev else (step + 1)
        k = id_ - 1
        ed = ord(EULER_E[(id_ * 3) % len(EULER_E)]) - 48
        ied = ord(INV_E[(id_ * 5) % len(INV_E)]) - 48
        shift = ((id_ * 7 + ed + 3) % 7) + 1
        xor_mask = ((id_ * 37 + ed * 19 + ied * 11) & 0xFF) or 0x5A
        add_key = (id_ * 53 + ied * 23 + ed * 7) & 0xFF
        stride = ((id_ + ed) % 4) + 2
        ivb = iv16[(k + rounds) & 15]
        kmb = key64[(k + rounds) & 63]
        dyn_add = (add_key + kmb + ivb + (n & 0xFF)) & 0xFF
        dyn_xor = (xor_mask ^ ivb ^ (rounds & 0xFF) ^ ((n >> 8) & 0xFF)) & 0xFF

        for i in range(0, n, stride):
            if not rev:
                v = ((out[i] + dyn_add + (i & 15)) & 0xFF) ^ dyn_xor
                if id_ % 5 == 0 and (i + k) % 5 == 0:
                    v = _gray_enc8(v)
                if (id_ + ied) % 3 == 0 and (i + rounds) % 3 == 0:
                    v = _nib8(v)
                if (id_ + ed) % 2 == 0 and (i + k + rounds) % 7 == 0:
                    v = _rev8(v)
                out[i] = _rotl8(v, shift + (i & 3))
            else:
                v = _rotr8(out[i], shift + (i & 3))
                if (id_ + ed) % 2 == 0 and (i + k + rounds) % 7 == 0:
                    v = _rev8(v)
                if (id_ + ied) % 3 == 0 and (i + rounds) % 3 == 0:
                    v = _nib8(v)
                if id_ % 5 == 0 and (i + k) % 5 == 0:
                    v = _gray_dec8(v)
                out[i] = ((v ^ dyn_xor) - dyn_add - (i & 15)) & 0xFF
    return bytes(out)


def rhc_layer(data: bytes, key64: bytes, iv16: bytes, rounds: int, secret_word: str, rev: bool) -> bytes:
    s_fwd, s_inv = build_dynamic_sbox(key64, len(data), secret_word)
    if not rev:
        x = feistel4(data, key64, iv16, False)
        for i in range(len(x)):
            x[i] = s_fwd[(x[i] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF]
        return ideas411(x, key64, iv16, rounds, False)
    x = bytearray(ideas411(bytearray(data), key64, iv16, rounds, True))
    for i in range(len(x)):
        x[i] = (s_inv[x[i]] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF
    return bytes(feistel4(bytes(x), key64, iv16, True))


# [C] الطبقة 2: ChaCha20 (20 جولة ARX)
def _qr(s: list[int], a: int, b: int, c: int, d: int) -> None:
    s[a] = _u32(s[a] + s[b]); s[d] = _rotl32(s[d] ^ s[a], 16)
    s[c] = _u32(s[c] + s[d]); s[b] = _rotl32(s[b] ^ s[c], 12)
    s[a] = _u32(s[a] + s[b]); s[d] = _rotl32(s[d] ^ s[a], 8)
    s[c] = _u32(s[c] + s[d]); s[b] = _rotl32(s[b] ^ s[c], 7)


def chacha20_block(key32: bytes, counter: int, nonce12: bytes) -> bytes:
    init = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]
    init.extend(struct.unpack("<8I", key32))
    init.append(_u32(counter))
    init.extend(struct.unpack("<3I", nonce12))

    work = init.copy()
    for _ in range(10):
        _qr(work, 0, 4, 8, 12); _qr(work, 1, 5, 9, 13); _qr(work, 2, 6, 10, 14); _qr(work, 3, 7, 11, 15)
        _qr(work, 0, 5, 10, 15); _qr(work, 1, 6, 11, 12); _qr(work, 2, 7, 8, 13); _qr(work, 3, 4, 9, 14)

    return struct.pack("<16I", *[_u32(work[i] + init[i]) for i in range(16)])


def chacha20_xor(data: bytes, key32: bytes, nonce12: bytes) -> bytes:
    out = bytearray(len(data))
    blocks = (len(data) + 63) // 64
    for b in range(blocks):
        ks = chacha20_block(key32, _u32(1 + b), nonce12)
        off = b * 64
        chunk_len = min(64, len(data) - off)
        for i in range(chunk_len):
            out[off + i] = data[off + i] ^ ks[i]
    return bytes(out)


# [A, A] AES-256-CTR و AES-256-GCM
def aes_ctr(op: str, key32: bytes, ctr16: bytes, data: bytes) -> bytes:
    cipher = Cipher(algorithms.AES(key32), modes.CTR(ctr16))
    ctx = cipher.encryptor() if op == "encrypt" else cipher.decryptor()
    return ctx.update(data) + ctx.finalize()


def aes_gcm(op: str, key32: bytes, iv12: bytes, data: bytes, aad: bytes) -> bytes:
    aead = AESGCM(key32)
    return aead.encrypt(iv12, data, aad) if op == "encrypt" else aead.decrypt(iv12, data, aad)


# تشفير RCAAHH
def encrypt_rcaahh(plain_text: str, secret_key: str, rounds: int = 120000) -> str:
    if not secret_key:
        raise ValueError("يرجى إدخال أو توليد مفتاح")
    if secret_key in burned_keys:
        raise ValueError("هذا المفتاح تم إتلافه بعد استخدامه، يرجى توليد مفتاح جديد")

    r = max(1000, int(rounds))
    salt = os.urandom(32)
    rhc_iv = os.urandom(16)
    chacha_nonce = os.urandom(12)
    ctr_iv = os.urandom(16)
    gcm_iv = os.urandom(12)

    keys = derive_keys(secret_key, salt, r)

    # R -> C -> A -> A
    cur = rhc_layer(plain_text.encode("utf-8"), keys["rhcKey64"], rhc_iv, r, secret_key, False)
    cur = chacha20_xor(cur, keys["chachaKey"], chacha_nonce)
    cur = aes_ctr("encrypt", keys["aesCtrKey"], ctr_iv, cur)
    cur = aes_gcm("encrypt", keys["aesGcmKey"], gcm_iv, cur, salt)

    unsigned = salt + rhc_iv + chacha_nonce + ctr_iv + gcm_iv + cur

    # H -> H
    mac512 = hmac.new(keys["hmac512Key"], unsigned, hashlib.sha512).digest()
    mac256 = hmac.new(keys["aesGcmKey"], unsigned + mac512, hashlib.sha256).digest()

    return (unsigned + mac512 + mac256).hex()


# فك تشفير RCAAHH (يتلف المفتاح تلقائياً بعد نجاح الفك)
def decrypt_rcaahh(hex_packet: str, secret_key: str, rounds: int = 120000, burn_key: bool = True) -> str:
    if not secret_key:
        raise ValueError("يرجى إدخال المفتاح المستخدم في التشفير")
    if secret_key in burned_keys:
        raise ValueError("تم إتلاف هذا المفتاح مسبقاً ولا يمكن استخدامه مرة أخرى")

    full = bytes.fromhex(hex_packet.strip())
    if len(full) < 200:
        raise ValueError("البيانات المشفرة قصيرة أو غير صالحة")

    mac256 = full[-32:]
    mac512 = full[-96:-32]
    unsigned = full[:-96]

    salt = unsigned[0:32]
    rhc_iv = unsigned[32:48]
    chacha_nonce = unsigned[48:60]
    ctr_iv = unsigned[60:76]
    gcm_iv = unsigned[76:88]
    cipher_body = unsigned[88:]

    r = max(1000, int(rounds))
    keys = derive_keys(secret_key, salt, r)

    expected_mac512 = hmac.new(keys["hmac512Key"], unsigned, hashlib.sha512).digest()
    expected_mac256 = hmac.new(keys["aesGcmKey"], unsigned + mac512, hashlib.sha256).digest()
    if not (hmac.compare_digest(expected_mac512, mac512) and hmac.compare_digest(expected_mac256, mac256)):
        raise ValueError("فشل فك التشفير: المفتاح خاطئ أو عدد الجولات مختلف أو البيانات معدلة")

    # الفك العكسي: A(GCM) -> A(CTR) -> C(ChaCha20) -> R(RHC)
    cur = aes_gcm("decrypt", keys["aesGcmKey"], gcm_iv, cipher_body, salt)
    cur = aes_ctr("decrypt", keys["aesCtrKey"], ctr_iv, cur)
    cur = chacha20_xor(cur, keys["chachaKey"], chacha_nonce)
    cur = rhc_layer(cur, keys["rhcKey64"], rhc_iv, r, secret_key, True)

    if burn_key:
        burned_keys.add(secret_key)
    return cur.decode("utf-8")


if __name__ == "__main__":
    sample_key = generate_random_key()
    msg = "اختبار تشفير RCAAHH بلغة بايثون"
    enc = encrypt_rcaahh(msg, sample_key)
    dec = decrypt_rcaahh(enc, sample_key)
    print("Key:", sample_key)
    print("Encrypted (Hex length):", len(enc))
    print("Decrypted matches:", dec == msg)
