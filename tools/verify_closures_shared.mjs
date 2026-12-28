import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [folder, names, selections] = process.argv.slice(2);
const cuts = JSON.parse(selections);
const modules = new Map();
const counts = new Map();
let malformed = 0;
for (const [source, exports] of Object.entries({ ...JSON.parse(names), ...cuts })) {
  const api = await import(pathToFileURL(join(folder, source + ".mjs")));
  assert.deepEqual(Object.keys(api), exports.toSorted());
  modules.set(source, api);
  for (const name of exports) {
    const f = api[name];
    assert.equal(typeof f, "function");
    counts.set(source + "." + name, new Set());
    const signed = ["once", "tests", "fallback"].includes(name);
    const bounds = signed ? [-(2 ** 31) - 1, 2 ** 31] : [-1, 2 ** 32];
    for (let i = 0; i < f.length; ++i) {
      for (const bad of [...bounds, 0.5, NaN, 1n, "42", null, {}, undefined]) {
        const args = Array(f.length).fill(1);
        args[i] = bad;
        assert.throws(() => f(...args), RangeError);
        malformed++;
      }
    }
  }
}
const rows = readFileSync(0, "utf8").trimEnd().split("\n");
let panics = 0;
let replays = 0;
function compare(source, name, input, expected) {
  const row = [source, name, input, expected].join("\t");
  const f = modules.get(source)[name];
  const args = JSON.parse(input);
  const seen = counts.get(source + "." + name);
  assert.ok(!seen.has(input), row);
  seen.add(input);
  assert.equal(f.length, args.length, row);
  if (expected === "panic") {
    assert.throws(() => f(...args), /^Error: Rust panic$/, row);
  } else {
    assert.equal(f(...args), JSON.parse(expected), row);
  }
}
for (const row of rows) {
  const [source, name, input, expected] = row.split("\t");
  compare(source, name, input, expected);
  if (expected === "panic") panics++;
  if (source === "closures") {
    for (const [label, exports] of Object.entries(cuts)) {
      if (exports.includes(name)) {
        compare(label, name, input, expected);
        replays++;
      }
    }
  }
}
for (const [key, seen] of counts) {
  const [source, name] = key.split(".");
  assert.equal(seen.size, 16 ** modules.get(source)[name].length, key);
}
assert.ok(panics > 0);
console.log(`Checked ${rows.length} native closure calls including ${panics} panics, ${replays} selected-root replays and ${malformed} malformed inputs.`);
