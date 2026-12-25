import assert from 'node:assert/strict';
import { createHmac } from 'node:crypto';
import { hmacSha256 } from './adapters/hmac-example.mjs';

const bytes = new TextEncoder();
const hex = (x) => Buffer.from(x).toString('hex');
const vectors = [
  [new Uint8Array(20).fill(0x0b), bytes.encode('Hi There'),
    'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7'],
  [bytes.encode('Jefe'), bytes.encode('what do ya want for nothing?'),
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843'],
];
for (const [key, message, expected] of vectors) {
  assert.equal(hex(hmacSha256(key, message)), expected);
}
const lengths = [0, 1, 31, 32, 55, 56, 63, 64, 65, 119, 120, 127, 128, 131, 256];
function input(length, salt) {
  return Uint8Array.from({ length }, (_, i) => (salt + 37 * i + (i % 7) * 11) & 255);
}
for (const k of lengths) {
  for (const m of lengths) {
    const key = input(k, 53);
    const message = input(m, 123);
    assert.equal(hex(hmacSha256(key, message)), createHmac('sha256', key).update(message).digest('hex'));
  }
}
assert.throws(() => hmacSha256('key', bytes.encode('message')), TypeError);
assert.throws(() => hmacSha256(bytes.encode('key'), undefined), TypeError);
console.log('Two standard vectors and 225 HMAC comparisons passed, plus two type rejections.');
