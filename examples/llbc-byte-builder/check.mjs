import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const { build } = await import(pathToFileURL(process.argv[2]));
for (let i = 0; i <= 255; i++) {
  const expected = new Uint8Array(16);
  expected[3] = i;
  assert.deepEqual(build(Uint8Array.of(i)), expected);
}
assert.deepEqual(build(new Uint8Array()), new Uint8Array(16));
