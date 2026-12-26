import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const { byte_empty } = await import(pathToFileURL(emitted));
const lines = execFileSync(native, { encoding: "utf8" }).trim().split("\n");
assert.equal(lines.length, 1310);
const data = Uint8Array.from({ length: 8192 }, (_, i) => i * 31 + 7);
const before = data.slice();
for (const line of lines) {
  const [offset, length, expected] = line.split(" ").map(value => JSON.parse(value));
  assert.equal(byte_empty(data.subarray(offset, offset + length)), expected, line);
}
assert.deepEqual(data, before);
const invalid = { name: "TypeError", message: "Expected a Rust byte slice" };
assert.throws(() => byte_empty(), invalid);
for (const bad of [null, [], [1], new Int8Array(), new Uint16Array(), new Uint32Array(),
                   new Uint8ClampedArray(), new DataView(new ArrayBuffer(0)), "", 0, false, { length: 0 }]) {
  assert.throws(() => byte_empty(bad), invalid);
}
// Probe the upper ABI bound without allocating 4 GiB. The guard runs before
// the predicate and neither operation may consult an element.
for (const length of [0, 0xffffffff, 0x100000000]) {
  let reads = 0;
  const view = Object.create(Uint8Array.prototype, {
    length: { get() { reads++; return length; } },
    0: { get() { assert.fail("is_empty read a byte"); } },
  });
  if (length > 0xffffffff) assert.throws(() => byte_empty(view), invalid);
  else assert.equal(byte_empty(view), length === 0);
  assert.equal(reads, length > 0xffffffff ? 1 : 2);
}
console.log(`Byte-slice emptiness matched ${lines.length} native subarrays and rejected invalid inputs.`);
