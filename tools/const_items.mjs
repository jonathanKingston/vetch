import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 2, 3, 4, 9, 10, 11, 15, 16, 31, 32, 33, 0xffffffeb, 0xffffffec, 0xffffffff];
const cases = [];
for (const name of ["capped", "doubled", "masked", "tier", "max_distance", "bit_index"]) {
  for (const value of unsigned) cases.push([name, value]);
}
for (const name of ["enabled", "byte_limit", "long_limit", "bit_width"]) {
  for (const value of [true, false]) cases.push([name, value]);
}
for (const value of [0, -0, 1, 2.5, -3, 1e308, 0.1]) cases.push(["scaled", value]);
for (const value of [0, 7, -7, 2147483647, -2147483641, -2147483642, -2147483648]) {
  cases.push(["shifted", value]);
}

const lines = cases.map(case_ => case_.map(value => Object.is(value, -0) ? "-0" : String(value)).join(" "));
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
  const want = name === "long_limit" ? BigInt(expected[index])
    : expected[index] === "-0.0" ? -0 : JSON.parse(expected[index]);
  assert.ok(Object.is(got, want), `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
// Neither constants nor their initializers are part of the public surface.
const exports = [...new Set(cases.map(([name]) => name))].sort();
assert.deepEqual(Object.keys(js).sort(), exports);
const declarations = readFileSync(emitted.replace(/\.mjs$/, ".d.mts"), "utf8");
const signatures = exports.map(name => {
  const input = ["enabled", "byte_limit", "long_limit", "bit_width"].includes(name) ? "boolean" : "number";
  const output = name === "long_limit" ? "bigint" : name === "enabled" ? "boolean" : "number";
  return `export function ${name}(p0: ${input}): ${output};`;
});
assert.deepEqual(declarations.trim().split("\n").sort(), signatures);
assert.throws(() => js.long_limit(1), TypeError);
assert.throws(() => js.max_distance(-1), RangeError);
console.log(`Rust and JavaScript agree on ${cases.length} const item cases.`);
