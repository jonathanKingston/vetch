import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, emitted, checker, llbc, manifest] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 18446744073709551615n;
const longs = [0n, 1n, 2n, 7n, 255n, 256n, 4294967295n, 4294967296n, 9007199254740991n,
  9007199254740992n, 9007199254740993n, 9223372036854775807n, 9223372036854775808n,
  MAX - 4294967296n, MAX - 4294967295n, MAX - 1n, MAX];
const cases = [];

for (const name of ["less_u64", "at_most_u64", "same_u64", "larger_u64", "add_u64", "sub_u64",
  "mul_u64", "wrapping_mul_u64", "xor_u64"]) {
  for (const left of longs) for (const right of longs) cases.push([name, left, right]);
}
// Every in-range shift plus counts that would wrap in JavaScript Number arithmetic.
for (const left of longs) {
  for (const count of [...Array.from({length: 66}, (_, i) => BigInt(i)), 127n, 128n, 1n << 32n, MAX]) {
    cases.push(["shl_u64", left, count], ["shr_u64", left, count]);
  }
}
for (const low of longs) for (const high of longs) for (const step of [0n, 1n, MAX]) {
  cases.push(["spread_u64", low, high, step]);
}
for (const value of longs) {
  cases.push(["id_u64", value], ["add_literal_u64", value],
    ["shl_literal_u64", value], ["shr_literal_u64", value]);
}

// Widen only after the checked Number boundary, and narrow the low bits
// before conversion to Number. Include values just above Number's exact range.
for (const value of longs) {
  cases.push(["u64_to_byte", value], ["u64_to_word", value]);
}
for (let value = 0; value < 256; value++) {
  cases.push(["byte_to_u64", value], ["byte_from", value]);
}
const words = [0, 1, 255, 256, 65535, 65536, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff];
for (const a of words) {
  cases.push(["word_to_u64", a], ["word_from", a]);
  for (const b of words) cases.push(["upper_product", a, b]);
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

// Drive Core independently from the same Charon input and native oracle.
const roots = [...new Set(cases.map(([name]) => name))];
assert.deepEqual(Object.keys(js).sort(), roots.slice().sort());
writeFileSync(manifest, JSON.stringify({
  roots, exports: roots.map((name, i) => ({name, function: i})), boundary: "checked_rust_scalars",
}), {flag: "wx"});
const core = execFileSync(checker, ["llbc", llbc, manifest], {
  encoding: "utf8",
  input: cases.map(([name, ...args]) => [roots.indexOf(name), ...args].join(" ")).join("\n") + "\n",
}).trim().split("\n");
assert.deepEqual(core, expected);

for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  const got = js[name](...args);
  const want = expected[index] === "true" || expected[index] === "false"
    ? expected[index] === "true"
    : ["u64_to_byte", "u64_to_word", "upper_product"].includes(name)
      ? Number(expected[index])
      : BigInt(expected[index]);
  assert.ok(Object.is(got, want), `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
// Values outside a u64, and Numbers, must not cross the boundary.
let touched = false;
const hostile = {[Symbol.toPrimitive]() { touched = true; return 1n; }};
for (const bad of [MAX + 1n, -1n, 0, 1, 1.5, "1", null, true, NaN, Symbol(), hostile]) {
  assert.throws(() => js.shl_literal_u64(bad), /Expected a Rust u64/);
  assert.throws(() => js.shr_literal_u64(bad), /Expected a Rust u64/);
  assert.throws(() => js.id_u64(bad), /Expected a Rust u64/);
  assert.throws(() => js.u64_to_byte(bad), /Expected a Rust u64/);
  assert.throws(() => js.u64_to_word(bad), /Expected a Rust u64/);
  for (const binary of [js.shl_u64, js.shr_u64, js.mul_u64, js.wrapping_mul_u64, js.xor_u64]) {
    assert.throws(() => binary(bad, 1n), /Expected a Rust u64/);
    assert.throws(() => binary(1n, bad), /Expected a Rust u64/);
  }
}
for (const bad of [0n, 1n, -1, 2 ** 32, "1", null, true, 1.5, NaN, Symbol(), hostile]) {
  for (const convert of [js.byte_to_u64, js.byte_from, js.word_to_u64, js.word_from]) {
    assert.throws(() => convert(bad), RangeError);
  }
  assert.throws(() => js.upper_product(bad, 0), RangeError);
  assert.throws(() => js.upper_product(0, bad), RangeError);
}
for (const convert of [js.byte_to_u64, js.byte_from]) {
  assert.throws(() => convert(256), RangeError);
}
assert.equal(touched, false);
console.log(`Rust, Core and JavaScript agree on ${cases.length} u64 boundary, comparison, arithmetic, casts and bitwise cases.`);
