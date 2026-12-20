import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 18446744073709551615n;
const longs = [0n, 1n, 2n, 7n, 255n, 256n, 4294967295n, 4294967296n, 9007199254740991n,
  9007199254740992n, 9007199254740993n, 9223372036854775807n, 9223372036854775808n,
  MAX - 4294967296n, MAX - 4294967295n, MAX - 1n, MAX];
const cases = [];

for (const name of ["less_u64", "at_most_u64", "same_u64", "larger_u64", "add_u64", "sub_u64"]) {
  for (const left of longs) for (const right of longs) cases.push([name, left, right]);
}
for (const low of longs) for (const high of longs) for (const step of [0n, 1n, MAX]) {
  cases.push(["spread_u64", low, high, step]);
}
for (const value of longs) cases.push(["id_u64", value], ["add_literal_u64", value]);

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
  const want = expected[index] === "true" || expected[index] === "false"
    ? expected[index] === "true"
    : BigInt(expected[index]);
  assert.ok(Object.is(got, want), `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
// Values outside a u64, and Numbers, must not cross the boundary.
for (const bad of [MAX + 1n, -1n, 1, 1.5, "1", null]) {
  assert.throws(() => js.id_u64(bad), /Expected a Rust u64/);
}
console.log(`Rust and JavaScript agree on ${cases.length} u64 boundary, comparison and arithmetic cases.`);
