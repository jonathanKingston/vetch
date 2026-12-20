import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 2, 3, 10, 0xfffffffe, 0xffffffff];
const ints = [0, 1, -1, 3, -3, 46341, -46341, 2147483647, -2147483648];
const cases = [];
for (const value of unsigned) {
  for (const name of ["half_unwrap", "half_expect", "parse_unwrap", "parse_expect", "parse_or"]) {
    cases.push([name, value]);
  }
  for (const fallback of [0, 9]) cases.push(["half_or", value, fallback]);
}
for (const value of ints) {
  cases.push(["check_unwrap", value]);
  for (const other of ints) cases.push(["checked", value, other]);
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);
let panics = 0;
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    panics++;
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  const got = js[name](...args);
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
assert.ok(panics > 0, "the fixture exercises failed unwraps");
console.log(`Rust and JavaScript agree on ${cases.length} unwrap cases (${panics} panics).`);
