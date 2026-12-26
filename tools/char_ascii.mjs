import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const names = ["ascii", "non_ascii", "letter", "edges", "any_ascii", "empty", "composed"];
const modules = process.argv.slice(2);
assert.equal(modules.length, 2);
const oracle = readFileSync(0);
assert.equal(oracle.length, 0x110000 - 0x800);
const hostile = { toString() { throw new Error("unexpected coercion"); } };

for (const file of modules) {
  const module = await import(pathToFileURL(file));
  assert.deepEqual(Object.keys(module), [...names].sort());
  const typings = readFileSync(file.replace(/\.mjs$/, ".d.mts"), "utf8");
  assert.deepEqual(typings.trim().split("\n").sort(),
    names.map(name => `export function ${name}(p0: string): boolean;`).sort());
  const methods = names.map(name => {
    assert.equal(module[name].length, 1);
    for (const bad of [0, null, "", "ab", "🦀a", "e\u0301", "\ud800", "\udfff", new String("a"), hostile]) {
      assert.throws(() => module[name](bad), TypeError);
    }
    return module[name];
  });
  let row = 0;
  for (let cp = 0; cp <= 0x10ffff; cp++) {
    if (cp >= 0xd800 && cp <= 0xdfff) continue;
    const c = String.fromCodePoint(cp);
    const expected = oracle[row++];
    for (let i = 0; i < methods.length; i++) {
      if (methods[i](c) !== Boolean(expected & (1 << i))) {
        assert.fail(`${names[i]} disagrees with Rust at U+${cp.toString(16)}`);
      }
    }
  }
  assert.equal(row, oracle.length);
}
console.log(`ASCII predicates and guarded masks agreed with native Rust on ${oracle.length} scalars per predicate and target.`);
