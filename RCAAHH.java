import javax.crypto.Cipher;
import javax.crypto.Mac;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.PBEKeySpec;
import javax.crypto.spec.SecretKeySpec;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.SecureRandom;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;

/**
 * RCAAHH — النسخة المستقلة بلغة Java (Java 11+)
 * الطبقات الست المتسلسلة:
 * R: Reverse Hybrid Cipher (RHC) — S-Box ديناميكي + Feistel + 411 خطوة
 * C: ChaCha20 (20 جولة ARX)
 * A: AES-256-CTR
 * A: AES-256-GCM
 * H: HMAC-SHA-512
 * H: HMAC-SHA-256
 */
public class RCAAHH {

    private static final int TOTAL_IDEAS = 411;
    private static final String EULER_E = "271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901";
    private static final String INV_E   = "036787944117144232159552377016146086744581113103176783450783680169746149574489980335714727434591964374662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195";

    private static final SecureRandom RNG = new SecureRandom();
    public static final Set<String> burnedKeys = new HashSet<>(); // Burn-After-Decrypt

    private static class DerivedKeys {
        byte[] rhcKey64, chachaKey, aesCtrKey, aesGcmKey, hmac512Key;
    }

    public static String toHex(byte[] bytes) {
        StringBuilder sb = new StringBuilder(bytes.length * 2);
        for (byte b : bytes) sb.append(String.format("%02x", b & 0xff));
        return sb.toString();
    }

    public static byte[] fromHex(String hex) {
        String clean = hex == null ? "" : hex.trim();
        if (clean.isEmpty() || clean.length() % 2 != 0 || !clean.matches("^[0-9a-fA-F]+$")) {
            throw new IllegalArgumentException("النص المدخل ليس بصيغة تشفير صالحة");
        }
        byte[] out = new byte[clean.length() / 2];
        for (int i = 0; i < out.length; i++) {
            out[i] = (byte) Integer.parseInt(clean.substring(i * 2, i * 2 + 2), 16);
        }
        return out;
    }

    private static byte[] concat(byte[]... arrays) {
        int total = 0;
        for (byte[] a : arrays) total += a.length;
        byte[] out = new byte[total];
        int pos = 0;
        for (byte[] a : arrays) {
            System.arraycopy(a, 0, out, pos, a.length);
            pos += a.length;
        }
        return out;
    }

    private static int rotl8(int v, int n) {
        n &= 7;
        return (((v & 0xff) << n) | ((v & 0xff) >>> (8 - n))) & 0xff;
    }

    private static int rotr8(int v, int n) {
        n &= 7;
        return (((v & 0xff) >>> n) | ((v & 0xff) << (8 - n))) & 0xff;
    }

    private static int rev8(int v) {
        int x = v & 0xff, o = 0;
        for (int i = 0; i < 8; i++) { o = (o << 1) | (x & 1); x >>>= 1; }
        return o & 0xff;
    }

    private static int nib8(int v) {
        return (((v & 0x0f) << 4) | ((v & 0xf0) >>> 4)) & 0xff;
    }

    private static int grayEnc8(int v) { return (v ^ (v >>> 1)) & 0xff; }

    private static int grayDec8(int g) {
        int v = g & 0xff;
        v ^= v >>> 4; v ^= v >>> 2; v ^= v >>> 1;
        return v & 0xff;
    }

    private static int readLE32(byte[] u8, int off) {
        return (u8[off] & 0xff) | ((u8[off + 1] & 0xff) << 8)
                | ((u8[off + 2] & 0xff) << 16) | ((u8[off + 3] & 0xff) << 24);
    }

    private static void writeLE32(byte[] u8, int off, int val) {
        u8[off] = (byte) (val & 0xff);
        u8[off + 1] = (byte) ((val >>> 8) & 0xff);
        u8[off + 2] = (byte) ((val >>> 16) & 0xff);
        u8[off + 3] = (byte) ((val >>> 24) & 0xff);
    }

    public static String generateRandomKey(int byteLen) {
        byte[] k = new byte[byteLen];
        RNG.nextBytes(k);
        return toHex(k);
    }

    private static byte[] hmac(String alg, byte[] key, byte[] data) throws Exception {
        Mac mac = Mac.getInstance(alg);
        mac.init(new SecretKeySpec(key, alg));
        return mac.doFinal(data);
    }

    private static DerivedKeys deriveKeys(String secretKey, byte[] salt32, int iterations) throws Exception {
        int iter = Math.max(1000, iterations);
        PBEKeySpec spec = new PBEKeySpec(secretKey.toCharArray(), salt32, iter, 1280);
        SecretKeyFactory skf = SecretKeyFactory.getInstance("PBKDF2WithHmacSHA512");
        byte[] raw = skf.generateSecret(spec).getEncoded();

        DerivedKeys dk = new DerivedKeys();
        dk.chachaKey  = Arrays.copyOfRange(raw, 0, 32);
        dk.aesCtrKey  = Arrays.copyOfRange(raw, 32, 64);
        dk.aesGcmKey  = Arrays.copyOfRange(raw, 64, 96);
        dk.hmac512Key = Arrays.copyOfRange(raw, 96, 128);
        dk.rhcKey64   = hmac("HmacSHA512", Arrays.copyOfRange(raw, 128, 160), salt32);
        return dk;
    }

    // [R] الطبقة 1: شفرة الهجين العكسي (RHC)
    private static int[][] buildDynamicSBox(byte[] key64, int dataLen, String secretWord) {
        int[] sFwd = new int[256];
        int[] sInv = new int[256];
        for (int i = 0; i < 256; i++) sFwd[i] = i;

        byte[] wordBytes = secretWord.getBytes(StandardCharsets.UTF_8);
        int seed = 0x6a09e667 ^ (dataLen * 0x517cc1b7);

        for (int i = 0; i < 64; i++) {
            int wb = wordBytes.length > 0 ? (wordBytes[i % wordBytes.length] & 0xff) : 0x5a;
            if (wb == 0) wb = 0x5a;
            int ed = EULER_E.charAt(i % EULER_E.length()) - '0';
            int id = INV_E.charAt(i % INV_E.length()) - '0';
            seed = (seed ^ (key64[i] & 0xff) ^ wb ^ (ed * 19 + id * 7)) * 0x01000193;
        }

        for (int i = 255; i > 0; i--) {
            int km = key64[i & 63] & 0xff;
            int wb = wordBytes.length > 0 ? (wordBytes[i % wordBytes.length] & 0xff) : 0x3c;
            if (wb == 0) wb = 0x3c;
            int ed = EULER_E.charAt(i % EULER_E.length()) - '0';
            seed = ((seed ^ km ^ wb ^ ed) * 0x2545f491) + i;
            int j = (int) (Integer.toUnsignedLong(seed) % (i + 1));
            int tmp = sFwd[i]; sFwd[i] = sFwd[j]; sFwd[j] = tmp;
        }
        for (int i = 0; i < 256; i++) sInv[sFwd[i]] = i;
        return new int[][]{sFwd, sInv};
    }

    private static byte[] feistel4(byte[] buf, byte[] key64, byte[] iv16, boolean rev) {
        byte[] out = Arrays.copyOf(buf, buf.length);
        int quads = out.length / 4;
        for (int q = 0; q < quads; q++) {
            int o = q * 4;
            int b0 = out[o] & 0xff, b1 = out[o + 1] & 0xff, b2 = out[o + 2] & 0xff, b3 = out[o + 3] & 0xff;
            if (!rev) {
                for (int s = 0; s < 4; s++) {
                    int k = key64[(q + s) & 63] & 0xff, iv = iv16[(q + s) & 15] & 0xff;
                    int ed = EULER_E.charAt((q * 4 + s) % EULER_E.length()) - '0';
                    int nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xff)) & 0xff;
                    int nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xff)) & 0xff;
                    b1 = b2; b3 = b0; b0 = nb0; b2 = nb2;
                }
            } else {
                for (int s = 3; s >= 0; s--) {
                    int k = key64[(q + s) & 63] & 0xff, iv = iv16[(q + s) & 15] & 0xff;
                    int ed = EULER_E.charAt((q * 4 + s) % EULER_E.length()) - '0';
                    int ob0 = b3, ob2 = b1;
                    int ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xff)) & 0xff;
                    int ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xff)) & 0xff;
                    b0 = ob0; b1 = ob1; b2 = ob2; b3 = ob3;
                }
            }
            out[o] = (byte) b0; out[o + 1] = (byte) b1; out[o + 2] = (byte) b2; out[o + 3] = (byte) b3;
        }
        return out;
    }

    private static byte[] ideas411(byte[] buf, byte[] key64, byte[] iv16, int rounds, boolean rev) {
        byte[] out = Arrays.copyOf(buf, buf.length);
        int n = out.length;
        for (int step = 0; step < TOTAL_IDEAS; step++) {
            int id = rev ? (TOTAL_IDEAS - step) : (step + 1);
            int k = id - 1;
            int ed  = EULER_E.charAt((id * 3) % EULER_E.length()) - '0';
            int ied = INV_E.charAt((id * 5) % INV_E.length()) - '0';
            int shift   = ((id * 7 + ed + 3) % 7) + 1;
            int xorMask = ((id * 37 + ed * 19 + ied * 11) & 0xff);
            if (xorMask == 0) xorMask = 0x5a;
            int addKey  = (id * 53 + ied * 23 + ed * 7) & 0xff;
            int stride  = ((id + ed) % 4) + 2;
            int ivb = iv16[(k + rounds) & 15] & 0xff;
            int kmb = key64[(k + rounds) & 63] & 0xff;
            int dynAdd = (addKey + kmb + ivb + (n & 0xff)) & 0xff;
            int dynXor = (xorMask ^ ivb ^ (rounds & 0xff) ^ ((n >>> 8) & 0xff)) & 0xff;

            for (int i = 0; i < n; i += stride) {
                if (!rev) {
                    int v = (((out[i] & 0xff) + dynAdd + (i & 15)) & 0xff) ^ dynXor;
                    if (id % 5 == 0 && (i + k) % 5 == 0) v = grayEnc8(v);
                    if ((id + ied) % 3 == 0 && (i + rounds) % 3 == 0) v = nib8(v);
                    if ((id + ed) % 2 == 0 && (i + k + rounds) % 7 == 0) v = rev8(v);
                    out[i] = (byte) rotl8(v, shift + (i & 3));
                } else {
                    int v = rotr8(out[i] & 0xff, shift + (i & 3));
                    if ((id + ed) % 2 == 0 && (i + k + rounds) % 7 == 0) v = rev8(v);
                    if ((id + ied) % 3 == 0 && (i + rounds) % 3 == 0) v = nib8(v);
                    if (id % 5 == 0 && (i + k) % 5 == 0) v = grayDec8(v);
                    out[i] = (byte) (((v ^ dynXor) - dynAdd - (i & 15)) & 0xff);
                }
            }
        }
        return out;
    }

    private static byte[] rhcLayer(byte[] bytes, byte[] key64, byte[] iv16, int rounds, String secretWord, boolean rev) {
        int[][] sbox = buildDynamicSBox(key64, bytes.length, secretWord);
        if (!rev) {
            byte[] x = feistel4(bytes, key64, iv16, false);
            for (int i = 0; i < x.length; i++) {
                x[i] = (byte) sbox[0][((x[i] & 0xff) ^ (key64[i & 63] & 0xff) ^ (iv16[i & 15] & 0xff)) & 0xff];
            }
            return ideas411(x, key64, iv16, rounds, false);
        }
        byte[] x = ideas411(bytes, key64, iv16, rounds, true);
        for (int i = 0; i < x.length; i++) {
            x[i] = (byte) ((sbox[1][x[i] & 0xff] ^ (key64[i & 63] & 0xff) ^ (iv16[i & 15] & 0xff)) & 0xff);
        }
        return feistel4(x, key64, iv16, true);
    }

    // [C] الطبقة 2: ChaCha20 (20 جولة ARX)
    private static void qr(int[] s, int a, int b, int c, int d) {
        s[a] += s[b]; s[d] = Integer.rotateLeft(s[d] ^ s[a], 16);
        s[c] += s[d]; s[b] = Integer.rotateLeft(s[b] ^ s[c], 12);
        s[a] += s[b]; s[d] = Integer.rotateLeft(s[d] ^ s[a], 8);
        s[c] += s[d]; s[b] = Integer.rotateLeft(s[b] ^ s[c], 7);
    }

    private static byte[] chacha20Block(byte[] key32, int counter, byte[] nonce12) {
        int[] init = new int[16];
        init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
        for (int i = 0; i < 8; i++) init[4 + i] = readLE32(key32, i * 4);
        init[12] = counter;
        for (int i = 0; i < 3; i++) init[13 + i] = readLE32(nonce12, i * 4);

        int[] work = Arrays.copyOf(init, 16);
        for (int r = 0; r < 10; r++) {
            qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
            qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
        }
        byte[] block = new byte[64];
        for (int i = 0; i < 16; i++) writeLE32(block, i * 4, work[i] + init[i]);
        return block;
    }

    private static byte[] chacha20Xor(byte[] bytes, byte[] key32, byte[] nonce12) {
        byte[] out = new byte[bytes.length];
        int blocks = (bytes.length + 63) / 64;
        for (int b = 0; b < blocks; b++) {
            byte[] ks = chacha20Block(key32, 1 + b, nonce12);
            int off = b * 64;
            int len = Math.min(64, bytes.length - off);
            for (int i = 0; i < len; i++) out[off + i] = (byte) (bytes[off + i] ^ ks[i]);
        }
        return out;
    }

    // [A, A] AES-256-CTR و AES-256-GCM
    private static byte[] aesCtr(int mode, byte[] key32, byte[] ctr16, byte[] data) throws Exception {
        Cipher c = Cipher.getInstance("AES/CTR/NoPadding");
        c.init(mode, new SecretKeySpec(key32, "AES"), new IvParameterSpec(ctr16));
        return c.doFinal(data);
    }

    private static byte[] aesGcm(int mode, byte[] key32, byte[] iv12, byte[] data, byte[] aad) throws Exception {
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(mode, new SecretKeySpec(key32, "AES"), new GCMParameterSpec(128, iv12));
        c.updateAAD(aad);
        return c.doFinal(data);
    }

    public static String encryptRCAAHH(String plainText, String secretKey, int rounds) throws Exception {
        if (secretKey == null || secretKey.isEmpty()) throw new IllegalArgumentException("يرجى إدخال أو توليد مفتاح");
        if (burnedKeys.contains(secretKey)) throw new IllegalStateException("هذا المفتاح تم إتلافه بعد استخدامه");

        int r = Math.max(1000, rounds);
        byte[] salt = new byte[32]; RNG.nextBytes(salt);
        byte[] rhcIv = new byte[16]; RNG.nextBytes(rhcIv);
        byte[] chachaNonce = new byte[12]; RNG.nextBytes(chachaNonce);
        byte[] ctrIv = new byte[16]; RNG.nextBytes(ctrIv);
        byte[] gcmIv = new byte[12]; RNG.nextBytes(gcmIv);

        DerivedKeys keys = deriveKeys(secretKey, salt, r);

        // R -> C -> A -> A
        byte[] cur = rhcLayer(plainText.getBytes(StandardCharsets.UTF_8), keys.rhcKey64, rhcIv, r, secretKey, false);
        cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
        cur = aesCtr(Cipher.ENCRYPT_MODE, keys.aesCtrKey, ctrIv, cur);
        cur = aesGcm(Cipher.ENCRYPT_MODE, keys.aesGcmKey, gcmIv, cur, salt);

        byte[] unsigned = concat(salt, rhcIv, chachaNonce, ctrIv, gcmIv, cur);

        // H -> H
        byte[] mac512 = hmac("HmacSHA512", keys.hmac512Key, unsigned);
        byte[] mac256 = hmac("HmacSHA256", keys.aesGcmKey, concat(unsigned, mac512));

        return toHex(concat(unsigned, mac512, mac256));
    }

    public static String decryptRCAAHH(String hexPacket, String secretKey, int rounds, boolean burnKey) throws Exception {
        if (secretKey == null || secretKey.isEmpty()) throw new IllegalArgumentException("يرجى إدخال المفتاح المستخدم في التشفير");
        if (burnedKeys.contains(secretKey)) throw new IllegalStateException("تم إتلاف هذا المفتاح مسبقاً");

        byte[] full = fromHex(hexPacket);
        if (full.length < 200) throw new IllegalArgumentException("البيانات المشفرة قصيرة أو غير صالحة");

        byte[] mac256 = Arrays.copyOfRange(full, full.length - 32, full.length);
        byte[] mac512 = Arrays.copyOfRange(full, full.length - 96, full.length - 32);
        byte[] unsigned = Arrays.copyOfRange(full, 0, full.length - 96);

        byte[] salt        = Arrays.copyOfRange(unsigned, 0, 32);
        byte[] rhcIv       = Arrays.copyOfRange(unsigned, 32, 48);
        byte[] chachaNonce = Arrays.copyOfRange(unsigned, 48, 60);
        byte[] ctrIv       = Arrays.copyOfRange(unsigned, 60, 76);
        byte[] gcmIv       = Arrays.copyOfRange(unsigned, 76, 88);
        byte[] cipherBody  = Arrays.copyOfRange(unsigned, 88, unsigned.length);

        int r = Math.max(1000, rounds);
        DerivedKeys keys = deriveKeys(secretKey, salt, r);

        byte[] expectedMac512 = hmac("HmacSHA512", keys.hmac512Key, unsigned);
        byte[] expectedMac256 = hmac("HmacSHA256", keys.aesGcmKey, concat(unsigned, mac512));
        if (!MessageDigest.isEqual(expectedMac512, mac512) || !MessageDigest.isEqual(expectedMac256, mac256)) {
            throw new SecurityException("فشل فك التشفير: المفتاح خاطئ أو عدد الجولات مختلف أو البيانات معدلة");
        }

        byte[] cur = aesGcm(Cipher.DECRYPT_MODE, keys.aesGcmKey, gcmIv, cipherBody, salt);
        cur = aesCtr(Cipher.DECRYPT_MODE, keys.aesCtrKey, ctrIv, cur);
        cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
        cur = rhcLayer(cur, keys.rhcKey64, rhcIv, r, secretKey, true);

        if (burnKey) burnedKeys.add(secretKey);
        return new String(cur, StandardCharsets.UTF_8);
    }

    public static void main(String[] args) throws Exception {
        String key = generateRandomKey(24);
        String msg = "اختبار تشفير RCAAHH بلغة Java";
        String enc = encryptRCAAHH(msg, key, 120000);
        String dec = decryptRCAAHH(enc, key, 120000, true);
        System.out.println("Key: " + key);
        System.out.println("Encrypted (Hex length): " + enc.length());
        System.out.println("Decrypted matches: " + msg.equals(dec));
    }
}
