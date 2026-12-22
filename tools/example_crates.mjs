import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const api = {};
for (const module of process.argv.slice(2)) {
  for (const [name, fn] of Object.entries(await import(pathToFileURL(module)))) {
    assert.ok(!Object.hasOwn(api, name), `duplicate example export ${name}`);
    api[name] = fn;
  }
}
const rows = readFileSync(0, "utf8").trimEnd().split("\n");
const returned = new Set();
const trapped = new Set();
let panics = 0;
// Preserve an initial BOM as a Rust string character.
const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
for (const row of rows) {
  const [name, args, expected] = JSON.parse(row);
  if (name === "copy_bytes") args[0] = Uint8Array.from(args[0]);
  if (name === "utf8_byte" || name === "utf8_bytes") args[0] = utf8.decode(Uint8Array.from(args[0]));
  const borrowed = name === "at" || name === "copy_bytes" ? args[0].slice() : null;
  if (expected === "panic") {
    assert.throws(() => api[name](...args), /^Error: Rust panic$/, row);
    trapped.add(name);
    panics++;
  } else {
    const result = api[name](...args);
    assert.deepEqual(name === "last" ? [result, args[0]] : result, expected, row);
    returned.add(name);
  }
  if (borrowed) assert.deepEqual(args[0], borrowed, row);
}
assert.deepEqual(returned, new Set(Object.keys(api)));
assert.deepEqual(trapped, new Set(["play", "area", "at", "utf8_byte"]));
assert.throws(() => api.rotate(-1, 1, 2), RangeError);
assert.throws(() => api.flip(0, 1), TypeError);
console.log(`Native Rust and default JS agree on ${rows.length} example calls (${panics} panics).`);
