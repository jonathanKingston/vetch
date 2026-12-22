import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import ts from "typescript-legacy-parser";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 7, 0x7fffffff, 0x80000000, 0xffffffff];
const small = [0, 1, 3];
const ints = [0, -1, 0x7fffffff, -0x80000000];
const cases = [["sides_total"]];

for (const first of [true, false]) {
  for (const left of unsigned) for (const right of [0, 0xffffffff]) cases.push(["pick_u32", first, left, right]);
  for (const left of [true, false]) for (const right of [true, false]) cases.push(["pick_bool", first, left, right]);
  for (const left of ints) cases.push(["pick_i32", first, left, -7]);
  for (const side of unsigned) for (const width of unsigned) cases.push(["chosen_total", first, side, width]);
}
for (const side of unsigned) {
  cases.push(["square_total", side]);
  for (const width of unsigned) {
    cases.push(["rect_total", side, width], ["scores", side, width]);
    for (const height of [0, 1, 0xffffffff]) cases.push(["mixed", side, width, height]);
  }
  for (const times of small) cases.push(["repeated", side, times]);
}
cases.push(["repeated", 1, 2000]);
for (const left of unsigned) for (const right of [0, 0xffffffff]) cases.push(["swapped_left", left, right]);
for (const left of [true, false]) for (const right of [true, false]) cases.push(["swapped_flag", left, right]);
for (const left of ints) for (const right of ints) cases.push(["make_pair", left, right]);
for (const value of unsigned) for (const flag of [true, false]) cases.push(["tiles", value, flag]);

const lines = cases.map(case_ => case_.map(String).join(" "));
const expected = execFileSync(native, { encoding: "utf8", input: lines.join("\n") + "\n" })
  .trim().split("\n");
assert.equal(expected.length, cases.length);
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
  } else {
    const got = js[name](...args);
    assert.equal(name === "make_pair" ? `${got.left},${got.right}` : String(got), expected[index], lines[index]);
  }
}

// Instances are private: only the monomorphic wrappers are exported.
assert.deepEqual(Object.keys(js).sort(), ["chosen_total", "make_pair", "mixed", "pick_bool",
  "pick_i32", "pick_u32", "rect_total", "repeated", "scores", "sides_total", "square_total",
  "swapped_flag", "swapped_left", "tiles"]);
assert.throws(() => js.pick_u32(1, 0, 0), TypeError);
assert.throws(() => js.pick_i32(true, 0.5, 0), RangeError);
// Follow the shared boundary wrapper and the monomorphic Rust wrapper to
// pick<T>. Both u32 callers must share one specialization. The distinct
// bool and i32 instances must remain separate, independent of private names.
const tree = ts.createSourceFile(emitted, readFileSync(emitted, "utf8"), ts.ScriptTarget.Latest);
const functions = new Map();
const aliases = new Map();
for (const node of tree.statements) {
  if (ts.isFunctionDeclaration(node)) functions.set(node.name.text, node.body);
  if (ts.isExportDeclaration(node) && ts.isNamedExports(node.exportClause)) {
    for (const entry of node.exportClause.elements) {
      aliases.set(entry.name.text, (entry.propertyName ?? entry.name).text);
    }
  }
}
function ternaryCallee(name) {
  const calls = [];
  const visit = node => {
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.arguments.length === 3) {
      calls.push(node.expression.text);
    }
    ts.forEachChild(node, visit);
  };
  assert.ok(functions.has(name), `missing local function ${name}`);
  visit(functions.get(name));
  assert.equal(calls.length, 1, `expected one three-argument call in ${name}`);
  assert.ok(functions.has(calls[0]));
  return calls[0];
}
const instance = name => ternaryCallee(ternaryCallee(aliases.get(name)));
assert.equal(instance("chosen_total"), instance("pick_u32"));
assert.equal(new Set(["pick_u32", "pick_bool", "pick_i32"].map(instance)).size, 3);
console.log(`Rust and JavaScript agree on ${cases.length} generic and trait cases.`);
