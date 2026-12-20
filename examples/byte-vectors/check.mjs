import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const url = pathToFileURL(process.argv[2]);
const { copy_bytes, at, last } = await import(url);
const input = Uint8Array.from({length: 256}, (_, i) => i);
const output = copy_bytes(input);
assert.deepEqual(output, [...input]);
assert.deepEqual(copy_bytes(new Uint8Array()), []);
assert.equal(at(output, 255), 255);
assert.throws(() => at(output, 256), /Rust panic/);
assert.equal(last(output), 255);
assert.equal(output.length, 255);
assert.equal(input.length, 256);
assert.equal(last([]), 256);
assert.throws(() => copy_bytes([1]), TypeError);
for (const invalid of [[-1], [256], [0.5], [NaN], ['1'], [false], Array(1), input]) {
  assert.throws(() => last(invalid), TypeError);
}
const types = readFileSync(new URL(url.href.replace(/\.mjs$/, '.d.mts')), 'utf8');
assert.match(types, /copy_bytes\(bytes: Uint8Array\): Array<number>/);
