import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const dir = process.argv[2];
const lines = await import(pathToFileURL(join(dir, "line_terminator.mjs")));
const chars = await import(pathToFileURL(join(dir, "characters.mjs")));
const names = ["is_regular_line_terminator", "is_irregular_line_terminator", "is_line_terminator"];
assert.deepEqual(Object.keys(lines), [...names].sort());
assert.deepEqual(Object.keys(chars), ["is_line_terminator"]);
const predicates = [...names.map(name => lines[name]), chars.is_line_terminator];
const xid = [];
for (const [stem, mask] of [["xid_ascii", 16], ["xid_ascii-wasm", 16],
                            ["unicode_ident", 64], ["unicode_ident-wasm", 64]]) {
  const module = await import(pathToFileURL(join(dir, stem + ".mjs")));
  const names = ["is_xid_continue", "is_xid_start"];
  assert.deepEqual(Object.keys(module), names);
  const declarations = readFileSync(join(dir, stem + ".d.mts"), "utf8").trimEnd().split("\n").sort();
  assert.deepEqual(declarations, names.map(name => `export function ${name}(p0: string): boolean;`));
  xid.push({ stem, mask, start: module.is_xid_start, more: module.is_xid_continue });
}
const results = readFileSync(0);
const readers = [];
assert.equal(results.length, 4 + (0x110000 - 0x800) * 5);
for (const stem of ["syn_char", "syn_char-wasm"]) {
  const module = await import(pathToFileURL(join(dir, stem + ".mjs")));
  assert.deepEqual(Object.keys(module), ["next_chr"]);
  assert.equal(module.next_chr.length, 1);
  assert.equal(module.next_chr(""), String.fromCodePoint(results.readUInt32LE(0)));
  readers.push(module.next_chr);
}
let row = 0;
for (let point = 0; point <= 0x10ffff; point++) {
  if (point >= 0xd800 && point <= 0xdfff) continue;
  const input = String.fromCodePoint(point);
  const offset = 4 + 5 * row++;
  const expected = results[offset];
  const first = String.fromCodePoint(results.readUInt32LE(offset + 1));
  for (const read of readers) {
    if (read(input + "X") !== first) assert.fail(`syn next_chr disagrees at U+${point.toString(16)}`);
  }
  for (const { stem, mask, start, more } of xid) {
    if (start(input) !== Boolean(expected & mask)) {
      assert.fail(`${stem} is_xid_start disagrees at U+${point.toString(16)}`);
    }
    if (more(input) !== Boolean(expected & (mask << 1))) {
      assert.fail(`${stem} is_xid_continue disagrees at U+${point.toString(16)}`);
    }
  }
  for (let i = 0; i < predicates.length; i++) {
    const observed = predicates[i](input);
    if (observed !== Boolean(expected & (1 << i))) {
      assert.fail(`Oxc predicate ${i} disagrees at U+${point.toString(16)}`);
    }
  }
}
const hostile = { toString() { throw new Error("unexpected coercion"); } };
for (const predicate of [...predicates, ...xid.flatMap(({ start, more }) => [start, more])]) {
  assert.equal(predicate.length, 1);
  for (const bad of [null, 10, "", "ab", "🦀a", "e\u0301", "\ud800", "\udfff", new String("a"), hostile]) {
    assert.throws(() => predicate(bad), TypeError);
  }
}
console.log(`Oxc character predicates agree with Rust on all ${row} Unicode scalar values.`);
console.log(`syn next_chr agrees with Rust on ${(row + 1) * readers.length} host and wasm32 cases.`);
console.log("Both isolated unicode-ident ASCII branches agree with Rust on all 128 ASCII inputs per target.");
console.log(`Full unicode-ident XID predicates agree with Rust on all ${row} scalars for host and wasm32.`);
