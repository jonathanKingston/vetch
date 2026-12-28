import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const { words, bytes, write_then_index } = await import(pathToFileURL(process.argv[2]));
for (const input of [[0xffffffff, 7], Uint32Array.of(0xffffffff, 7)]) {
  for (const output of [[0, 0], new Uint32Array(2)]) {
    assert.equal(words(input, output), 7);
    assert.deepEqual([...input], [0xffffffff, 7]);
    assert.deepEqual([...output], [42, 0xffffffff]);
  }
}
// Buffer.slice shares storage, unlike Uint32Array.slice.
for (const input of [[11, 255], Uint8Array.of(11, 255), Buffer.from([11, 255])]) {
  const output = new Uint8Array(2);
  assert.equal(bytes(input, output), 11);
  assert.deepEqual([...input], [11, 255]);
  assert.deepEqual([...output], [255, 255]);
}
for (const a of [[1, 2], Uint32Array.of(1, 2)]) {
  assert.throws(() => words(a, a), TypeError);
  assert.deepEqual([...a], [1, 2]);
  assert.throws(() => write_then_index(a, -1), TypeError);
  assert.deepEqual([...a], [1, 2]);
  assert.throws(() => write_then_index(a, 2), /^Error: Rust panic$/);
  assert.deepEqual([...a], [13, 2]);
  assert.equal(write_then_index(a, 1), 2);
}
const backing = Uint32Array.of(10, 20, 30, 40);
assert.throws(() => words(backing.subarray(0, 2), backing.subarray(1, 3)), TypeError);
assert.deepEqual([...backing], [10, 20, 30, 40]);
assert.equal(words(backing.subarray(0, 2), backing.subarray(2, 4)), 20);
assert.deepEqual([...backing], [10, 20, 42, 10]);

const getter = Object.defineProperty([1, 2], 1, {get() { throw new Error('unexpected getter'); }});
for (const invalid of [[], Array(2), [-1, 10], [1, 2 ** 32], [1.5, 3], getter, new Uint8Array(2)]) {
  const out = [1, 2];
  assert.throws(() => words(invalid, out), TypeError);
  assert.deepEqual(out, [1, 2]);
}
assert.throws(() => words([1, 2], Object.freeze([1, 2])), TypeError);
const unusual = [1, 2];
unusual[Symbol.iterator] = () => { throw new Error('unexpected iterator'); };
const out = [0, 0];
assert.equal(words(unusual, out), 2);
assert.deepEqual(out, [42, 1]);
