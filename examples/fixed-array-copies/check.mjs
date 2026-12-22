import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const { words, bytes } = await import(pathToFileURL(process.argv[2]));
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
