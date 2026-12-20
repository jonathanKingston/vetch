// Compares the generated module with the values native Rust gives.
// Usage: node examples/quickstart/check.mjs path/to/quickstart.mjs
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const { play, clampAdd } = await import(pathToFileURL(process.argv[2]).href);

assert.equal(play(3, 10), 60); // 10*1 + 10*2 + 10*3
assert.equal(play(0, 10), 0);
assert.equal(clampAdd(1, 2, 10), 3);
assert.equal(clampAdd(8, 5, 10), 10);
assert.equal(clampAdd(0xffffffff, 1, 7), 7); // checked_add returned None
// Arguments that are not a Rust u32 are rejected at the boundary.
assert.throws(() => play(-1, 2), RangeError);
assert.throws(() => play(1.5, 2), RangeError);
// u32 overflow panics, as native Rust does with overflow checks on.
assert.throws(() => play(100000, 100000), /Rust panic/);
console.log("quickstart: generated JavaScript matches the expected Rust results");
