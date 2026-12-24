import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const { first } = await import(pathToFileURL(process.argv[2]));
assert.deepEqual(first(new Uint8Array()), Uint8Array.of(0, 0));
for (let i = 0; i <= 255; i++) {
  const data = Uint8Array.of(0, i, 1).subarray(1);
  assert.deepEqual(first(data), Uint8Array.of(i, i));
}
assert.throws(() => first([0]), TypeError);
