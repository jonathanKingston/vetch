// Boundary parity on the same shared module that is about to be checked.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {pathToFileURL} from "node:url";

const [native, file, ...exports] = process.argv.slice(2);
const js = await import(pathToFileURL(file));
assert.deepEqual(Object.keys(js), [...exports].sort());
const signed = [-2147483648, -2147483647, -65536, -1, 0, 1, 65535, 2147483647];
const unsigned = [0, 1, 2147483647, 2147483648, 4294967294, 4294967295];
const counts = Array.from({length: 34}, (_, i) => i);
const cases = [];
for (const fn of exports) {
  const fromU32 = fn === "u32_to_i32" || fn === "shr_by_i32";
  const unary = ["u32_to_i32", "i32_to_u32", "not_i32"].includes(fn);
  const unsignedCount = fn === "shl_i32" || fn === "shr_i32";
  const rhs = unsignedCount ? [...counts, 4294967295]
    : fn === "shr_by_i32" ? [-2147483648, -1, ...counts, 2147483647] : signed;
  for (const a of fromU32 ? unsigned : signed) {
    if (unary) cases.push([fn, a]);
    else for (const b of rhs) cases.push([fn, a, b]);
  }
  // JsCore uses mathematical integers. Test the extra JS cases here.
  const invalid = u32 => [
    ...(u32 ? [-1, 4294967296] : [-2147483649, 2147483648, -0]), 0.5, Infinity, NaN, null, "0",
  ];
  for (const bad of invalid(fromU32)) assert.throws(() => js[fn](bad, 0), RangeError);
  if (!unary) {
    for (const bad of invalid(unsignedCount)) assert.throws(() => js[fn](0, bad), RangeError);
  }
}
const input = cases.map(row => row.join(" ")).join("\n") + "\n";
const results = execFileSync(native, {input, encoding: "utf8"}).trim().split("\n");
assert.equal(results.length, cases.length);
for (const [index, [fn, ...args]] of cases.entries()) {
  if (results[index] === "panic") {
    assert.throws(() => js[fn](...args), /^Error: Rust panic$/, cases[index].join(" "));
  } else {
    assert.equal(js[fn](...args), JSON.parse(results[index]), cases[index].join(" "));
  }
}
