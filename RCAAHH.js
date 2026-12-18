/**
 * RCAAHH — النسخة المستقلة بلغة JavaScript (تعمل في المتصفح و Node.js الحديث 18+)
 * الطبقات الست المتسلسلة:
 * R: Reverse Hybrid Cipher (RHC) — S-Box ديناميكي + Feistel + 411 خطوة
 * C: ChaCha20 (20 جولة ARX)
 * A: AES-256-CTR
 * A: AES-256-GCM
 * H: HMAC-SHA-512
 * H: HMAC-SHA-256
 */

const TOTAL_IDEAS = 411;
const EULER_E = "271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901";
const INV_E   = "036787944117144232159552377016146086744581113103176783450783680169746149574489980335714727434591964374662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195";

const burnedKeys = new Set(); // قائمة المفاتيح المستهلكة (Burn-After-Decrypt)
const utf8Enc = new TextEncoder();
const utf8Dec = new TextDecoder("utf-8", { fatal: true });

// الحصول على كائن crypto سواء في المتصفح أو Node.js
const cryptoObj = globalThis.crypto;

function toHex(u8) {
  let s = "";
  for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, "0");
  return s;
}

function fromHex(hex) {
  const clean = String(hex || "").trim();
  if (!clean || clean.length % 2 !== 0 || !/^[0-9a-fA-F]+$/.test(clean)) {
    throw new Error("النص المدخل ليس بصيغة تشفير صالحة");
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  return out;
}

function concatU8(...list) {
  let len = 0;
  for (const item of list) len += item.length;
  const out = new Uint8Array(len);
  let pos = 0;
  for (const item of list) { out.set(item, pos); pos += item.length; }
  return out;
}

function timingSafeEqual(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
  return diff === 0;
}

const rotl8  = (v, n) => (((v << (n & 7)) | (v >>> (8 - (n & 7)))) & 0xff);
const rotr8  = (v, n) => (((v >>> (n & 7)) | (v << (8 - (n & 7)))) & 0xff);
const rev8   = (v) => { let x = v & 0xff, o = 0; for (let i = 0; i < 8; i++) { o = (o << 1) | (x & 1); x >>>= 1; } return o & 0xff; };
const nib8   = (v) => (((v & 0x0f) << 4) | ((v & 0xf0) >>> 4)) & 0xff;
const grayEnc8 = (v) => (v ^ (v >>> 1)) & 0xff;
const grayDec8 = (g) => { let v = g & 0xff; v ^= v >>> 4; v ^= v >>> 2; v ^= v >>> 1; return v & 0xff; };
const rotl32 = (v, n) => ((v << n) | (v >>> (32 - n))) >>> 0;

function readLE32(u8, off) {
  return (u8[off] | (u8[off + 1] << 8) | (u8[off + 2] << 16) | (u8[off + 3] << 24)) >>> 0;
}
function writeLE32(u8, off, val) {
  u8[off] = val & 0xff; u8[off + 1] = (val >>> 8) & 0xff;
  u8[off + 2] = (val >>> 16) & 0xff; u8[off + 3] = (val >>> 24) & 0xff;
}

function generateRandomKey(byteLen = 24) {
  return toHex(cryptoObj.getRandomValues(new Uint8Array(byteLen)));
}

// اشتقاق المفاتيح المستقلة لجميع طبقات RCAAHH عبر PBKDF2 + SHA-512
async function deriveKeys(secretKey, salt32, iterations = 120000) {
  const iter = Math.max(1000, parseInt(iterations, 10) || 120000);
  const baseKey = await cryptoObj.subtle.importKey("raw", utf8Enc.encode(secretKey), "PBKDF2", false, ["deriveBits"]);
  const bits = await cryptoObj.subtle.deriveBits(
    { name: "PBKDF2", salt: salt32, iterations: iter, hash: "SHA-512" },
    baseKey,
    1280
  );
  const raw = new Uint8Array(bits);

  const hSigner = await cryptoObj.subtle.importKey("raw", raw.slice(128, 160), { name: "HMAC", hash: "SHA-512" }, false, ["sign"]);
  const rhcKey64 = new Uint8Array(await cryptoObj.subtle.sign("HMAC", hSigner, salt32));

  return {
    rhcKey64,
    chachaKey:  raw.slice(0, 32),
    aesCtrKey:  raw.slice(32, 64),
    aesGcmKey:  raw.slice(64, 96),
    hmac512Key: raw.slice(96, 128)
  };
}

// [R] الطبقة 1: شفرة الهجين العكسي (RHC)
function buildDynamicSBox(key64, dataLen, secretWord) {
  const sFwd = new Uint8Array(256);
  const sInv = new Uint8Array(256);
  for (let i = 0; i < 256; i++) sFwd[i] = i;

  const wordBytes = utf8Enc.encode(secretWord);
  let seed = (0x6a09e667 ^ (dataLen * 0x517cc1b7)) >>> 0;

  for (let i = 0; i < 64; i++) {
    const wb = wordBytes[i % wordBytes.length] || 0x5a;
    const ed = EULER_E.charCodeAt(i % EULER_E.length) - 48;
    const id = INV_E.charCodeAt(i % INV_E.length) - 48;
    seed = Math.imul((seed ^ key64[i] ^ wb ^ (ed * 19 + id * 7)) >>> 0, 0x01000193) >>> 0;
  }

  for (let i = 255; i > 0; i--) {
    const km = key64[i & 63];
    const wb = wordBytes[i % wordBytes.length] || 0x3c;
    const ed = EULER_E.charCodeAt(i % EULER_E.length) - 48;
    seed = (Math.imul((seed ^ km ^ wb ^ ed) >>> 0, 0x2545f491) + i) >>> 0;
    const j = seed % (i + 1);
    const tmp = sFwd[i]; sFwd[i] = sFwd[j]; sFwd[j] = tmp;
  }
  for (let i = 0; i < 256; i++) sInv[sFwd[i]] = i;
  return { sFwd, sInv };
}

function feistel4(buf, key64, iv16, rev) {
  const out = new Uint8Array(buf);
  const quads = Math.floor(out.length / 4);
  for (let q = 0; q < quads; q++) {
    const o = q * 4;
    let b0 = out[o], b1 = out[o + 1], b2 = out[o + 2], b3 = out[o + 3];
    if (!rev) {
      for (let s = 0; s < 4; s++) {
        const k = key64[(q + s) & 63], iv = iv16[(q + s) & 15];
        const ed = EULER_E.charCodeAt((q * 4 + s) % EULER_E.length) - 48;
        const nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xff)) & 0xff;
        const nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xff)) & 0xff;
        b1 = b2; b3 = b0; b0 = nb0; b2 = nb2;
      }
    } else {
      for (let s = 3; s >= 0; s--) {
        const k = key64[(q + s) & 63], iv = iv16[(q + s) & 15];
        const ed = EULER_E.charCodeAt((q * 4 + s) % EULER_E.length) - 48;
        const ob0 = b3, ob2 = b1;
        const ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xff)) & 0xff;
        const ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xff)) & 0xff;
        b0 = ob0; b1 = ob1; b2 = ob2; b3 = ob3;
      }
    }
    out[o] = b0; out[o + 1] = b1; out[o + 2] = b2; out[o + 3] = b3;
  }
  return out;
}

function ideas411(buf, key64, iv16, rounds, rev) {
  const out = new Uint8Array(buf);
  const n = out.length;
  for (let step = 0; step < TOTAL_IDEAS; step++) {
    const id = rev ? (TOTAL_IDEAS - step) : (step + 1);
    const k = id - 1;
    const ed  = EULER_E.charCodeAt((id * 3) % EULER_E.length) - 48;
    const ied = INV_E.charCodeAt((id * 5) % INV_E.length) - 48;
    const shift   = ((id * 7 + ed + 3) % 7) + 1;
    const xorMask = ((id * 37 + ed * 19 + ied * 11) & 0xff) || 0x5a;
    const addKey  = (id * 53 + ied * 23 + ed * 7) & 0xff;
    const stride  = ((id + ed) % 4) + 2;
    const ivb = iv16[(k + rounds) & 15];
    const kmb = key64[(k + rounds) & 63];
    const dynAdd = (addKey + kmb + ivb + (n & 0xff)) & 0xff;
    const dynXor = (xorMask ^ ivb ^ (rounds & 0xff) ^ ((n >>> 8) & 0xff)) & 0xff;

    for (let i = 0; i < n; i += stride) {
      if (!rev) {
        let v = ((out[i] + dynAdd + (i & 15)) & 0xff) ^ dynXor;
        if (id % 5 === 0 && (i + k) % 5 === 0) v = grayEnc8(v);
        if ((id + ied) % 3 === 0 && (i + rounds) % 3 === 0) v = nib8(v);
        if ((id + ed) % 2 === 0 && (i + k + rounds) % 7 === 0) v = rev8(v);
        out[i] = rotl8(v, shift + (i & 3));
      } else {
        let v = rotr8(out[i], shift + (i & 3));
        if ((id + ed) % 2 === 0 && (i + k + rounds) % 7 === 0) v = rev8(v);
        if ((id + ied) % 3 === 0 && (i + rounds) % 3 === 0) v = nib8(v);
        if (id % 5 === 0 && (i + k) % 5 === 0) v = grayDec8(v);
        out[i] = ((v ^ dynXor) - dynAdd - (i & 15)) & 0xff;
      }
    }
  }
  return out;
}

function rhcLayer(bytes, key64, iv16, rounds, secretWord, rev) {
  const { sFwd, sInv } = buildDynamicSBox(key64, bytes.length, secretWord);
  if (!rev) {
    let x = feistel4(bytes, key64, iv16, false);
    for (let i = 0; i < x.length; i++) x[i] = sFwd[(x[i] ^ key64[i & 63] ^ iv16[i & 15]) & 0xff];
    return ideas411(x, key64, iv16, rounds, false);
  }
  let x = ideas411(bytes, key64, iv16, rounds, true);
  for (let i = 0; i < x.length; i++) x[i] = (sInv[x[i]] ^ key64[i & 63] ^ iv16[i & 15]) & 0xff;
  return feistel4(x, key64, iv16, true);
}

// [C] الطبقة 2: ChaCha20 (20 جولة ARX)
function qr(s, a, b, c, d) {
  s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl32(s[b] ^ s[c], 7);
}

function chacha20Block(key32, counter, nonce12) {
  const init = new Uint32Array(16);
  init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
  for (let i = 0; i < 8; i++) init[4 + i] = readLE32(key32, i * 4);
  init[12] = counter >>> 0;
  for (let i = 0; i < 3; i++) init[13 + i] = readLE32(nonce12, i * 4);

  const work = new Uint32Array(init);
  for (let r = 0; r < 10; r++) {
    qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
    qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
  }
  const block = new Uint8Array(64);
  for (let i = 0; i < 16; i++) writeLE32(block, i * 4, (work[i] + init[i]) >>> 0);
  return block;
}

function chacha20Xor(bytes, key32, nonce12) {
  const out = new Uint8Array(bytes.length);
  const blocks = Math.ceil(bytes.length / 64);
  for (let b = 0; b < blocks; b++) {
    const ks = chacha20Block(key32, (1 + b) >>> 0, nonce12);
    const off = b * 64;
    const len = Math.min(64, bytes.length - off);
    for (let i = 0; i < len; i++) out[off + i] = bytes[off + i] ^ ks[i];
  }
  return out;
}

// [A, A, H, H] الطبقات 3 و4 و5 و6 عبر Web Crypto API
async function aesCtr(op, rawKey32, ctr16, data) {
  const k = await cryptoObj.subtle.importKey("raw", rawKey32, "AES-CTR", false, [op]);
  const r = op === "encrypt"
    ? await cryptoObj.subtle.encrypt({ name: "AES-CTR", counter: ctr16, length: 64 }, k, data)
    : await cryptoObj.subtle.decrypt({ name: "AES-CTR", counter: ctr16, length: 64 }, k, data);
  return new Uint8Array(r);
}

async function aesGcm(op, rawKey32, iv12, data, aad) {
  const k = await cryptoObj.subtle.importKey("raw", rawKey32, "AES-GCM", false, [op]);
  const r = op === "encrypt"
    ? await cryptoObj.subtle.encrypt({ name: "AES-GCM", iv: iv12, additionalData: aad }, k, data)
    : await cryptoObj.subtle.decrypt({ name: "AES-GCM", iv: iv12, additionalData: aad }, k, data);
  return new Uint8Array(r);
}

async function hmacDigest(hashAlg, rawKey32, data) {
  const k = await cryptoObj.subtle.importKey("raw", rawKey32, { name: "HMAC", hash: hashAlg }, false, ["sign"]);
  return new Uint8Array(await cryptoObj.subtle.sign("HMAC", k, data));
}

// تشفير RCAAHH
async function encryptRCAAHH(plainText, secretKey, rounds = 120000) {
  if (!secretKey) throw new Error("يرجى إدخال أو توليد مفتاح");
  if (burnedKeys.has(secretKey)) throw new Error("هذا المفتاح تم إتلافه بعد استخدامه، يرجى توليد مفتاح جديد");

  const r = Math.max(1000, parseInt(rounds, 10) || 120000);
  const salt = cryptoObj.getRandomValues(new Uint8Array(32));
  const rhcIv = cryptoObj.getRandomValues(new Uint8Array(16));
  const chachaNonce = cryptoObj.getRandomValues(new Uint8Array(12));
  const ctrIv = cryptoObj.getRandomValues(new Uint8Array(16));
  const gcmIv = cryptoObj.getRandomValues(new Uint8Array(12));

  const keys = await deriveKeys(secretKey, salt, r);

  // R -> C -> A -> A
  let cur = rhcLayer(utf8Enc.encode(plainText), keys.rhcKey64, rhcIv, r, secretKey, false);
  cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
  cur = await aesCtr("encrypt", keys.aesCtrKey, ctrIv, cur);
  cur = await aesGcm("encrypt", keys.aesGcmKey, gcmIv, cur, salt);

  const unsigned = concatU8(salt, rhcIv, chachaNonce, ctrIv, gcmIv, cur);

  // H -> H
  const mac512 = await hmacDigest("SHA-512", keys.hmac512Key, unsigned);
  const mac256 = await hmacDigest("SHA-256", keys.aesGcmKey, concatU8(unsigned, mac512));

  return toHex(concatU8(unsigned, mac512, mac256));
}

// فك تشفير RCAAHH (يتلف المفتاح تلقائياً بعد نجاح الفك)
async function decryptRCAAHH(hexPacket, secretKey, rounds = 120000, burnKey = true) {
  if (!secretKey) throw new Error("يرجى إدخال المفتاح المستخدم في التشفير");
  if (burnedKeys.has(secretKey)) throw new Error("تم إتلاف هذا المفتاح مسبقاً ولا يمكن استخدامه مرة أخرى");

  const full = fromHex(hexPacket);
  if (full.length < 200) throw new Error("البيانات المشفرة قصيرة أو غير صالحة");

  const mac256 = full.subarray(full.length - 32);
  const mac512 = full.subarray(full.length - 96, full.length - 32);
  const unsigned = full.subarray(0, full.length - 96);

  const salt        = unsigned.subarray(0, 32);
  const rhcIv       = unsigned.subarray(32, 48);
  const chachaNonce = unsigned.subarray(48, 60);
  const ctrIv       = unsigned.subarray(60, 76);
  const gcmIv       = unsigned.subarray(76, 88);
  const cipherBody  = unsigned.subarray(88);

  const r = Math.max(1000, parseInt(rounds, 10) || 120000);
  const keys = await deriveKeys(secretKey, salt, r);

  const expectedMac512 = await hmacDigest("SHA-512", keys.hmac512Key, unsigned);
  const expectedMac256 = await hmacDigest("SHA-256", keys.aesGcmKey, concatU8(unsigned, mac512));
  if (!timingSafeEqual(expectedMac512, mac512) || !timingSafeEqual(expectedMac256, mac256)) {
    throw new Error("فشل فك التشفير: المفتاح خاطئ أو عدد الجولات مختلف أو البيانات معدلة");
  }

  let cur = await aesGcm("decrypt", keys.aesGcmKey, gcmIv, cipherBody, salt);
  cur = await aesCtr("decrypt", keys.aesCtrKey, ctrIv, cur);
  cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
  cur = rhcLayer(cur, keys.rhcKey64, rhcIv, r, secretKey, true);

  if (burnKey) burnedKeys.add(secretKey);
  return utf8Dec.decode(cur);
}

// التصدير لبيئات Node.js و المتصفح
if (typeof module !== "undefined" && module.exports) {
  module.exports = { encryptRCAAHH, decryptRCAAHH, generateRandomKey, burnedKeys };
} else {
  globalThis.RCAAHH = { encryptRCAAHH, decryptRCAAHH, generateRandomKey, burnedKeys };
}
