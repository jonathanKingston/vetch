import { createHash, createHmac } from 'node:crypto';
import assert from 'node:assert/strict';

const ascii = s => Buffer.from(s, 'ascii');
const fill = (n, x) => Buffer.alloc(n, x);
const rows = [];
function add(message, key, known) {
  const oracle = key === undefined ? createHash('sha256') : createHmac('sha256', key);
  const expected = oracle.update(message).digest('hex');
  if (known) assert.equal(expected, known);
  rows.push({ message: message.toString('hex'), key: key?.toString('hex'), expected });
}

// NIST SHA256.pdf, then the million-'a' case in RFC 6234.
add(ascii('abc'), undefined, 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
add(ascii('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq'), undefined,
    '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1');
add(fill(1_000_000, 97), undefined, 'cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0');
// RFC 4231 cases 1, 2, 3 and 6.
add(ascii('Hi There'), fill(20, 11), 'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7');
add(ascii('what do ya want for nothing?'), ascii('Jefe'),
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843');
add(fill(50, 0xdd), fill(20, 0xaa),
    '773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe');
add(ascii('Test Using Larger Than Block-Size Key - Hash Key First'), fill(131, 0xaa),
    '60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54');

let seed = 0xd1ff;
function bytes(n) {
  return Buffer.from(Array.from({length: n}, () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed >>> 24;
  }));
}
for (const n of [0,1,2,3,4,7,31,32,54,55,56,57,63,64,65,119,120,121,127,128,129,255,256,257,1024,4097]) {
  const message = bytes(n);
  add(message);
  for (const k of [0,1,31,32,63,64,65,131,256]) add(message, bytes(k));
}
export const cases = rows;
export const workloads = [32, 1024, 65536].flatMap(n =>
  [undefined, bytes(32)].map(key => ({message: bytes(n).toString('hex'), key: key?.toString('hex')})));
