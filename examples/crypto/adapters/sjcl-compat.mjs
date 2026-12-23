// Compatibility for the synchronous SJCL SHA-256/HMAC subset used by byte keys.
// This example is not a production crypto API or a full implementation of SJCL.
import { sha256 } from '../out/llbc.mjs';
import { compress } from '../out/direct.blocks.mjs';
import { hmacSha256 } from './hmac-example.mjs';

const encoder = new TextEncoder();
const PARTIAL = 2 ** 40;

function bytesFromString(text) {
  // The compatibility boundary rejects malformed UTF-16 instead of replacing it.
  encodeURIComponent(text);
  return encoder.encode(text);
}
function wordsFromBytes(bytes) {
  const words = [];
  for (let i = 0; i < bytes.length; i += 4) {
    const n = Math.min(4, bytes.length - i);
    let word = 0;
    for (let j = 0; j < n; ++j) word |= bytes[i + j] << (24 - 8 * j);
    words.push(n === 4 ? word : word + n * 8 * PARTIAL);
  }
  return words;
}
function bytesFromWords(words) {
  if (!Array.isArray(words)) throw new TypeError('Expected an SJCL word array');
  if (!words.length) return new Uint8Array();
  const lastBits = Math.round(words[words.length - 1] / PARTIAL) || 32;
  if (lastBits < 8 || lastBits > 32 || lastBits % 8)
    throw new RangeError('Only byte-aligned bit arrays are supported');
  const bytes = new Uint8Array(4 * (words.length - 1) + lastBits / 8);
  for (let i = 0; i < bytes.length; ++i) bytes[i] = words[i >>> 2] >>> (24 - 8 * (i % 4));
  return bytes;
}
class SHA256 {
  static hash(input) {
    return wordsFromBytes(sha256(typeof input === 'string' ? bytesFromString(input) : bytesFromWords(input)));
  }
}
class Hmac {
  #key;
  constructor(key, hash = SHA256) {
    if (hash !== SHA256) throw new TypeError('Only SHA-256 is supported');
    this.#key = bytesFromWords(key);
  }
  encrypt(message) {
    if (typeof message !== 'number') {
      const bytes = typeof message === 'string' ? bytesFromString(message) : bytesFromWords(message);
      return wordsFromBytes(hmacSha256(this.#key, bytes));
    }
    // A number passed as a word has legacy coercion semantics. It is not
    // standard HMAC over a decimal string or a four-byte number.
    const key = this.#key.length > 64 ? sha256(this.#key) : this.#key;
    const inner = numericInner(key, message);
    const outer = new Uint8Array(64 + inner.length);
    for (let i = 0; i < 64; ++i) outer[i] = (key[i] ?? 0) ^ 0x5c;
    outer.set(inner, 64);
    return wordsFromBytes(sha256(outer));
  }
  mac(message) {
    return this.encrypt(message);
  }
}

export const sjcl = {
  codec: {
    utf8String: { toBits: (text) => wordsFromBytes(bytesFromString(text)) },
    hex: { fromBits: (words) => Array.from(bytesFromWords(words), (b) => b.toString(16).padStart(2, '0')).join('') },
  },
  hash: { sha256: SHA256 },
  misc: { hmac: Hmac },
};

function numericInner(key, number) {
  if (!Number.isFinite(number) || Math.abs(number) > Number.MAX_SAFE_INTEGER)
    throw new RangeError('Expected a bounded finite checksum');
  const state = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
  const ipad = Uint8Array.from({length: 64}, (_, i) => (key[i] ?? 0) ^ 0x36);
  compress(state, [ipad]);
  const words = numericPadding(number);
  for (let i = 0; i < words.length; i += 16) numericBlock(state, words.slice(i, i + 16));
  const out = new DataView(new ArrayBuffer(32));
  state.forEach((x, i) => out.setInt32(4 * i, x));
  return new Uint8Array(out.buffer);
}

function numericPadding(number) {
  // The high bits double as SJCL's partial-word length metadata. Most
  // checksums use the first branch, including fractions smaller than 2^39.
  const unit = 2 ** 40;
  const marker = unit - 0x80000000;
  const length = Math.round(number / unit) || 32;
  const words = [];
  if (length === 32) {
    words.push(number, marker);
  } else {
    const full = Math.max(0, Math.floor(length / 32));
    const tail = length - 32 * full;
    for (let i = 0; i < full; ++i) words.push(i ? 0 : number | 0);
    const carry = full ? 0 : number | 0;
    words.push(tail === 0 ? marker :
      (carry | (0x80000000 >>> tail)) + ((tail + 1) & 31) * unit);
  }
  while (words.length % 16 !== 14) words.push(0);
  words.push(NaN, 0);
  return words;
}

// FIPS 180-4 round constants. The non-byte tail alone needs JS Number
// arithmetic. A u32 input would lose fractions and convert NaN too early.
const K = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
];
const ror = (x, n) => (x >>> n) | (x << (32 - n));
function numericBlock(state, w) {
  let [a,b,c,d,e,f,g,h] = state.map(x => x | 0);
  for (let i = 0; i < 64; ++i) {
    if (i >= 16) {
      const x = w[i-15], y = w[i-2];
      const s0 = ror(x,7) ^ ror(x,18) ^ (x >>> 3);
      const s1 = ror(y,17) ^ ror(y,19) ^ (y >>> 10);
      w[i] = (s0 + s1 + w[i-16] + w[i-7]) | 0;
    }
    const sumE = ror(e,6) ^ ror(e,11) ^ ror(e,25);
    const sumA = ror(a,2) ^ ror(a,13) ^ ror(a,22);
    const t = w[i] + h + sumE + ((e & f) ^ (~e & g)) + (K[i] | 0);
    const majority = (a & b) ^ (a & c) ^ (b & c);
    [a,b,c,d,e,f,g,h] = [(t + majority + sumA) | 0,a,b,c,(d + t) | 0,e,f,g];
  }
  [a,b,c,d,e,f,g,h].forEach((x, i) => { state[i] = (state[i] + x) | 0; });
}
