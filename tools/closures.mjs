import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, ...modules] = process.argv.slice(2);
assert.ok(modules.length, "expected at least one emitted module");
const MAX = 0xffffffff;
const IMAX = 0x7fffffff;
const IMIN = -0x80000000;
const unsigned = [0, 1, 2, 3, 4, 7, 8, 30, 31, 65535, 65536, 131072, 2147483646, MAX - 1, MAX];
const signed = [IMIN, IMIN + 1, -9, -1, 0, 1, 2, 3, 4, 5, 9, IMAX - 1, IMAX];
const cases = [["bumped", 5, 0], ["bumped", 6, 0], ["selected_bump", 5, 0], ["selected_bump", 6, 0]];
for (const x of unsigned) {
  cases.push(["direct", x], ["chained", x], ["flag", x]);
  for (const k of [0, 1, 2, 3, 10, 65535, MAX]) {
    cases.push(["captured", x, k], ["generic", x, k], ["mapped", x, k], ["bumped", x, k], ["selected_bump", x, k],
      ["chained_closure", x, k], ["filtered", x, k]);
  }
}
for (const n of [0, 1, 2, 10, 100, 1000]) {
  for (const k of [0, 1, 2, 3, 7, MAX]) {
    cases.push(["tally", n, k], ["tally_fields", n, k], ["running", n, k]);
  }
}
for (const a of signed) {
  for (const b of signed) cases.push(["once", a, b], ["tests", a, b], ["fallback", a, b]);
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

const arities = new Map(cases.map(([name, ...args]) => [name, args.length]));
assert.equal(arities.size, 16);
const declarations = [...arities].map(([name, count]) => {
  const args = Array.from({length: count}, (_, i) => `p${i}: number`).join(", ");
  return `export function ${name}(${args}): ${name === "flag" ? "boolean" : "number"};`;
}).sort();
for (const file of modules) {
  const js = await import(pathToFileURL(file));
  assert.deepEqual(Object.keys(js), [...arities.keys()].sort());
  const typings = readFileSync(file.replace(/\.mjs$/, ".d.mts"), "utf8").trim().split("\n");
  assert.deepEqual(typings.sort(), declarations);
  for (const [name, count] of arities) {
    assert.equal(js[name].length, count, name);
    for (let i = 0; i < count; ++i) {
      const args = Array(count).fill(1);
      args[i] = 1.5;
      assert.throws(() => js[name](...args), RangeError, name);
    }
  }
  for (const [index, [name, ...args]] of cases.entries()) {
    const label = `${file} ${lines[index]}`;
    if (expected[index] === "panic") {
      assert.throws(() => js[name](...args), /^Error: Rust panic$/, label);
      continue;
    }
    assert.equal(js[name](...args), JSON.parse(expected[index]), label);
  }
}

console.log(`Rust and JavaScript agree on ${cases.length} closure and Option cases in ${modules.length} module(s).`);
