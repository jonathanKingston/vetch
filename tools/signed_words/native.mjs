// Boundary parity on the same shared module that is about to be checked.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {pathToFileURL} from "node:url";

const [native, file, ...exports] = process.argv.slice(2);
const js = await import(pathToFileURL(file));
assert.deepEqual(Object.keys(js), [...exports].sort());
const signed = [-2147483648, -2147483647, -65536, -1, 0, 1, 65535, 2147483647];
// Include each side of offset's two underflow cutoffs and every sign arm.
const signedArithmetic = [...signed, -2147483646, -2147483645, -2147483639, -2147483638, -3, 2, 3, 5];
// Include exact products, both signed overflow boundaries and rounding above 2^53.
const signedProduct = [...signed, -715827883, -46341, -46340, -3, 2, 3, 46340, 46341, 65536, 715827883, 1073741824];
// Odd, mixed-sign quotients distinguish truncation from flooring.
const signedDivision = [...signed, -7, -3, -2, 2, 3, 7];
const unsigned = [0, 1, 2147483647, 2147483648, 4294967294, 4294967295];
// Include exact MAX (65535 * 65537), MAX + 1 and products either side of 2^53.
const wideUnsigned = [...unsigned, 2, 3, 5, 7, 17, 65535, 65536, 65537, 2097151, 2097152, 2097153, 4194304];
// Adjacent values at both doubling bounds and at the final sum limit.
const closureEdges = [
  ...unsigned, 2, 3, 858993458, 858993459, 858993460, 1073741823, 1073741824, 1073741825, 2147483649,
];
const counts = Array.from({length: 34}, (_, i) => i);
const invalid = u32 => [
  ...(u32 ? [-1, 4294967296] : [-2147483649, 2147483648, -0]), 0.5, Infinity, NaN, null, "0",
];
const cases = [];
for (const fn of exports) {
  if (fn === "pick_i32") {
    for (const first of [false, true]) {
      for (const left of signed) for (const right of signed) cases.push([fn, first, left, right]);
      // The unselected argument is checked before the generic helper runs.
      for (const bad of invalid(false)) {
        assert.throws(() => js.pick_i32(first, bad, 0), RangeError);
        assert.throws(() => js.pick_i32(first, 0, bad), RangeError);
      }
    }
    for (const bad of [0, 1, null, undefined, "true", new Boolean(false)]) {
      assert.throws(() => js.pick_i32(bad, 1, 2), TypeError);
    }
    continue;
  }
  const wide = ["checked_rem_u32", "checked_mul_u32", "checked_div_u32"].includes(fn);
  const checkedUnsigned = wide || fn === "generic" || fn === "checked_add_u32" || fn === "checked_sub_u32";
  const unsignedCases = fn === "masked" ? [...unsigned, 14, 15, 16, 17, 31, 32, 0x8000000f]
    : fn === "generic" ? closureEdges : wide ? wideUnsigned : unsigned;
  const fromU32 = checkedUnsigned || ["masked", "u32_to_i32", "shr_by_i32", "wrapping_neg_u32"].includes(fn);
  const unary = ["shifted", "masked", "check_unwrap", "u32_to_i32", "i32_to_u32", "not_i32", "neg_i32", "offset", "sign",
    "checked_neg_i32", "wrapping_neg_i32", "wrapping_neg_u32"].includes(fn);
  const wrappingShift = fn === "wrapping_shl_i32" || fn === "wrapping_shr_i32";
  // MIN + 6 panics after adding OFFSET. MIN + 7 is the first valid input.
  const words = fn === "shifted" ? [...signed, -2147483642, -2147483641, 6, 7, 8]
    : ["mul_i32", "checked_mul_i32", "checked"].includes(fn) ? signedProduct
    : ["div_i32", "checked_div_i32"].includes(fn) ? signedDivision : wrappingShift || fn === "wrapping_neg_i32" ? [...signed, -3]
    : ["checked_add_i32", "checked_sub_i32", "add_i32", "sub_i32", "neg_i32", "offset",
      "less_i32", "at_most_i32", "sign", "once"].includes(fn) ? signedArithmetic : signed;
  const unsignedCount = wrappingShift || fn === "shl_i32" || fn === "shr_i32";
  const rhs = wrappingShift ? [...counts, 63, 64, 65, 2147483647, 2147483648, 4294967295]
    : checkedUnsigned ? unsignedCases : unsignedCount ? [...counts, 4294967295]
    : fn === "shr_by_i32" ? [-2147483648, -1, ...counts, 2147483647] : words;
  for (const a of fromU32 ? unsignedCases : words) {
    if (unary) cases.push([fn, a]);
    else for (const b of rhs) cases.push([fn, a, b]);
  }
  if (wrappingShift) assert.equal(js[fn](-3, -0), -3);
  if (fn === "wrapping_neg_u32") assert.equal(js[fn](-0), 0);
  // The JS u32 ABI also admits -0. Successful remainders and quotients preserve the
  // dividend's sign. The zero fallback and checked products return +0.
  if (fn === "masked") assert.equal(js.masked(-0), 0);
  if (checkedUnsigned) assert.equal(js[fn](-0, 0), 0);
  if (fn === "generic") {
    assert.equal(js.generic(0, -0), 0);
    assert.equal(js.generic(-0, -0), -0);
  }
  if (wide) {
    assert.equal(js[fn](-0, 1), fn === "checked_mul_u32" ? 0 : -0);
    assert.equal(js[fn](1, -0), 0);
  }
  // JsCore uses mathematical integers. Test the extra JS cases here.
  for (const bad of invalid(fromU32)) assert.throws(() => js[fn](bad, 0), RangeError);
  if (!unary) {
    for (const bad of invalid(checkedUnsigned || unsignedCount)) assert.throws(() => js[fn](0, bad), RangeError);
  }
}
const input = cases.map(row => row.join(" ")).join("\n") + "\n";
const results = execFileSync(native, {input, encoding: "utf8"}).trim().split("\n");
assert.equal(results.length, cases.length);
for (const [index, [fn, ...args]] of cases.entries()) {
  if (results[index] === "panic") {
    assert.throws(() => js[fn](...args), /^Error: Rust panic$/, cases[index].join(" "));
  } else if (fn === "make_pair") {
    const [left, right] = results[index].split(",").map(Number);
    assert.deepEqual(js[fn](...args), {left, right}, cases[index].join(" "));
  } else {
    assert.equal(js[fn](...args), JSON.parse(results[index]), cases[index].join(" "));
  }
}
