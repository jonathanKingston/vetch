import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const url = pathToFileURL(process.argv[2]);
const { copy_bytes, utf8_bytes, utf8_byte, at, last } = await import(url);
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
const text = 'a\0é🍃';
const bytes = [97, 0, 195, 169, 240, 159, 141, 131];
const encoded = utf8_bytes(text);
assert.deepEqual(encoded, bytes);
encoded[0] = 0;
assert.deepEqual(utf8_bytes(text), bytes);
assert.deepEqual(utf8_bytes(''), []);
for (const [index, byte] of bytes.entries()) assert.equal(utf8_byte(text, index), byte);
assert.throws(() => utf8_byte(text, bytes.length), /Rust panic/);
assert.throws(() => utf8_byte('', 0), /Rust panic/);
assert.throws(() => utf8_bytes('\ud800'), TypeError);
assert.throws(() => utf8_byte('\udc00', 0), TypeError);
for (const invalid of [[-1], [256], [0.5], [NaN], ['1'], [false], Array(1), input]) {
  assert.throws(() => last(invalid), TypeError);
}
const types = readFileSync(new URL(url.href.replace(/\.mjs$/, '.d.mts')), 'utf8');
assert.match(types, /copy_bytes\(\w+: Uint8Array\): Array<number>/);
assert.match(types, /utf8_bytes\(\w+: string\): Array<number>/);
assert.match(types, /utf8_byte\(\w+: string, \w+: number\): number/);
