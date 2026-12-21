import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const bytes = [0, 1, 2, 3, 7, 8, 9, 15, 16, 100, 127, 128, 200, 254, 255];
const words = [0, 1, 7, 8, 31, 32, 255, 256, 257, 300, 0x7fffffff, 0x80000000, 0xffffffff];
const cases = [];

for (const name of ["less_u8", "at_most_u8", "same_u8", "larger_u8", "add_u8", "sub_u8", "mul_u8", "div_u8", "rem_u8"]) {
  for (const left of bytes) for (const right of bytes) cases.push([name, left, right]);
}
for (const low of bytes) for (const high of bytes) for (const step of [0, 1, 100, 255]) {
  cases.push(["spread_u8", low, high, step]);
}
for (const value of bytes) {
  cases.push(["id_u8", value], ["widen_u8", value]);
}
for (const value of words) cases.push(["narrow_u32", value]);

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  const got = js[name](...args);
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
// Values outside a u8 must not cross the boundary.
for (const bad of [256, -1, 1.5, "1", NaN]) {
  assert.throws(() => js.id_u8(bad), /Expected a Rust u8/);
}
console.log(`Rust and JavaScript agree on ${cases.length} u8 boundary, comparison, arithmetic and cast cases.`);
