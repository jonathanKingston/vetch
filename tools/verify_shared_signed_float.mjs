// Fresh, independent native and production outputs are comparison oracles only.
// Exercise every signed/float root, including signed shifts and generic records.
import { llbcDecls } from './llbc.mjs';
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { requireLeanRejection, requireProcessSuccess } from "./lean_rejection.mjs";

const [bin, source, native, reference, dir, tsc] = process.argv.slice(2).map(x => resolve(x));
assert(tsc, "expected BIN_DIR LLBC NATIVE LEGACY.mjs NEW_DIR TSC");
const fixture = basename(source, ".llbc");
assert(["signed_float", "bit_ops", "generics"].includes(fixture));
mkdirSync(dir);
const file = name => join(dir, name);
const text = path => readFileSync(path, "utf8");
const write = (path, data) => writeFileSync(path, JSON.stringify(data), {flag: "wx"});
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const call = (cmd, args, input) => spawnSync(cmd, args, {
  encoding: "utf8", input, timeout: 120000, maxBuffer: 8 * 1024 * 1024,
});
function run(cmd, args, input) {
  const p = call(cmd, args, input);
  if (p.status !== 0) console.error(p.stdout, p.stderr);
  requireProcessSuccess(p, cmd);
  return p.stdout.trim().split("\n");
}

const declarations = path => [...text(path).matchAll(/^export function (\w+)\(/gm)].map(m => m[1]);
const before = reference.replace(/\.mjs$/, ".d.mts");
const roots = declarations(before);
assert.equal(roots.length, {signed_float: 30, bit_ops: 19, generics: 14}[fixture]);
assert.equal(new Set(roots).size, roots.length);
const manifest = file("unit.json");
write(manifest, {
  roots, exports: roots.map((name, i) => ({name, function: i})), boundary: "checked_rust_scalars",
});
const emit = join(bin, "scalar-unit-emit");
const check = join(bin, "scalar-unit-check");
const args = (input, name) => ["llbc", input, manifest, file(name + ".mjs")];
for (const name of ["live", "repeat"]) run(emit, args(source, name));
const hashes = {};
for (const extension of ["mjs", "d.mts"]) {
  const bytes = readFileSync(file("live." + extension));
  assert.deepEqual(bytes, readFileSync(file("repeat." + extension)));
  hashes[extension] = hash(bytes);
}
if (fixture === "signed_float") {
  // Reviewed bytes for the unmodified fixture with all roots in source order.
  // Fail on drift even if the two printer runs agree with one another.
  assert.equal(hash(readFileSync(new URL("./signed_float.rs", import.meta.url))),
    "4a2d4b596c09ec1ac8690f3b3eb6240ed88b59dddff2b1d96ee82c7094821788");
  assert.deepEqual(hashes, {
    mjs: "2d24a12998c74b4d8d5741df335a9dcf8f55afc11f2ed6dee8b84c9a35935fde",
    "d.mts": "30a60b118bc56f3b11873cd291e7ab739c86feee70b49c6760078170168b1a2f",
  });
}
assert.deepEqual(declarations(file("live.d.mts")), roots);
copyFileSync(before, file("old.d.mts"));
writeFileSync(file("types.mts"), [
  'import * as live from "./live.mjs";',
  'import * as old from "./old.mjs";',
  'const forward: typeof old = live;',
  'const reverse: typeof live = old;',
].join("\n"), {flag: "wx"});
run(process.execPath, [tsc, "--strict", "--noEmit", "--target", "es2024", "--module", "nodenext", file("types.mts")]);
const old = await import(pathToFileURL(reference));
const live = await import(pathToFileURL(file("live.mjs")));
for (const module of [old, live]) assert.deepEqual(Object.keys(module).sort(), [...roots].sort());

const min = -(2 ** 31), max = 2 ** 31 - 1, top = 2 ** 32 - 1;
const ints = [min, min+1, min+3, min+9, min+10, -65536, -46341, -32768, -7, -3, -2, -1,
  0, 1, 2, 3, 7, 32768, 46340, 46341, 65536, max-1, max];
const words = [0, 1, max, max+1, top];
const floats = [0, -0, Number.MIN_VALUE, -Number.MIN_VALUE, 2 ** -1022, 0.1, -0.75, 0.75,
  1, -1, 1 + Number.EPSILON, 2.5, -3.99, min-1, min-0.5, min, min+0.5, max-0.5, max, max+0.5,
  max+1, top-0.5, top, top+0.5, top+1, 2 ** 53, 1e300, -1e-300, Number.MAX_VALUE,
  -Number.MAX_VALUE, Infinity, -Infinity, NaN];
const rows = [];
const signatures = new Map();
function cases(names, signature, ...domains) {
  for (const name of names.split(" ")) {
    assert(roots.includes(name), name);
    assert.equal(live[name].length, signature.length);
    assert.equal(old[name].length, signature.length);
    assert.equal(domains.length, signature.length);
    signatures.set(name, signature);
    const product = domains.reduce((rows, values) => rows.flatMap(row => values.map(v => [...row, v])), [[name]]);
    rows.push(...product);
  }
}
if (fixture === "signed_float") {
  cases("add_i32 sub_i32 mul_i32 div_i32 rem_i32 less_i32 at_most_i32 equal_i32", "ii", ints, ints);
  cases("neg_i32 offset sign i32_to_u32 i32_to_f64", "i", ints);
  cases("u32_to_i32 u32_to_f64", "u", words);
  cases("add_f64 sub_f64 mul_f64 div_f64 rem_f64 less_f64 at_least_f64 equal_f64 different_f64",
    "ff", floats, floats);
  cases("neg_f64 scale f64_to_i32 f64_to_u32", "f", floats);
  cases("midpoint", "ffi", floats, [-0, 0, 1, Infinity, -Infinity, NaN], [min, 0, max]);
  cases("make_point", "fi", floats, [min, min/2, -1, 0, 1, 2 ** 30 - 1, 2 ** 30, max]);
  assert.deepEqual([...signatures.keys()].sort(), [...roots].sort());
} else if (fixture === "bit_ops") {
  cases("and_i32 or_i32 xor_i32", "ii", ints, ints);
  cases("not_i32", "i", ints);
  cases("shl_i32 shr_i32", "iu", ints, [0, 1, 15, 16, 31, 32, 33, top]);
  cases("shr_by_i32", "ui", words, [min, -1, 0, 1, 31, 32, max]);
} else {
  cases("pick_i32", "bii", [false, true], ints, ints);
  cases("make_pair", "ii", ints, ints);
}

const encode = x => Object.is(x, -0) ? "-0" : String(x);
const decode = s => JSON.parse(s, (_, x) => {
  if (typeof x !== "string") return x;
  assert(["NaN", "Infinity", "-Infinity", "-0"].includes(x), x);
  return Number(x);
});
const lines = nameOf => rows.map(([name, ...args]) => [nameOf(name), ...args.map(encode)].join(" ")).join("\n") + "\n";
const rust = run(native, [], lines(n => n));
const core = run(check, ["llbc", source, manifest], lines(n => roots.indexOf(n)));
assert.equal(rust.length, rows.length);
assert.equal(core.length, rows.length);
for (const [i, [name, ...args]] of rows.entries()) {
  const label = [name, ...args.map(encode)].join(" ");
  if (rust[i] === "panic") {
    assert.equal(core[i], "panic", label);
    for (const m of [old, live]) assert.throws(() => m[name](...args), /^Error: Rust panic$/, label);
    continue;
  }
  let expected = decode(name === "make_pair" ? "[" + rust[i] + "]" : rust[i]);
  if (name === "make_point") expected = {x: expected[0], y: expected[1], row: expected[2]};
  if (name === "make_pair") expected = {left: expected[0], right: expected[1]};
  // Strict deep equality uses Object.is for numbers, including record fields.
  assert.deepEqual(decode(core[i]), expected, label);
  for (const m of [old, live]) assert.deepEqual(m[name](...args), expected, label);
}

let touches = 0, invalid = 0;
const poison = {[Symbol.toPrimitive]() { touches++; throw new Error("coercion"); }};
const bad = [undefined, null, "1", 1n, Symbol(), poison, new Number(1)];
const invalidInputs = {
  i: [...bad, false, -0, min-1, max+1, 0.1, Infinity, -Infinity, NaN],
  u: [...bad, false, -1, top+1, 0.1, Infinity, -Infinity, NaN],
  f: [...bad, false], b: [...bad, 1],
};
for (const [name, signature] of signatures) {
  for (const [i, type] of [...signature].entries()) {
    const args = [...signature].map(t => t === "b" ? false : 0);
    for (const value of invalidInputs[type]) {
      args[i] = value;
      const error = type === "i" || type === "u" ? RangeError : TypeError;
      let message;
      assert.throws(() => old[name](...args), e => {
        message = e.message;
        return e.constructor === error;
      }, name);
      assert.throws(() => live[name](...args), e => e.constructor === error && e.message === message, name);
      invalid++;
    }
  }
}
assert.equal(touches, 0);
if (fixture === "signed_float") {
  // The public u32 representation admits -0. Its cast to f64 is an identity.
  for (const m of [old, live]) {
    assert(Object.is(m.u32_to_f64(-0), -0));
    assert(Object.is(m.u32_to_i32(-0), 0));
    assert(Object.is(m.mul_i32(0, -1), 0));
    assert(Object.is(m.mul_i32(-1, 0), 0));
    assert.throws(() => m.mul_i32(min, -1), /Rust panic/);
    assert.throws(() => m.make_point("bad", -0), TypeError);
    assert.throws(() => m.make_point(1, -0), RangeError);
    assert.throws(() => m.div_i32(-0, 0), RangeError);
    const p = m.make_point(-0, 2);
    p.row = 3;
    assert.deepEqual(m.make_point(-0, 2), {x: -0, y: 0, row: 4});
  }
}

// Mutations are applied only to fresh copies. Match the complete diagnostic,
// exit status and both missing outputs. A failed process is never a refusal.
let refused = 0;
if (fixture === "signed_float") {
  const raw = JSON.parse(text(source));
  function change(name, label, edit) {
    const changed = structuredClone(raw);
    const found = llbcDecls(changed.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident?.[0] === name);
    assert.equal(found.length, 1, name);
    const f = found[0], body = f.body.Structured.body.statements.map(s => s.kind);
    const expressions = body.flatMap(s => s.Assign ? [s.Assign[1]] : []);
    edit({
      binary: expressions.flatMap(e => e.BinaryOp ? [e.BinaryOp] : []),
      unary: expressions.find(e => e.UnaryOp)?.UnaryOp,
      dispatch: body.find(s => s.Switch)?.Switch.data,
      f,
    });
    const input = file(label + ".llbc");
    write(input, changed);
    return input;
  }
  function refuse(name, label, edit, reason) {
    const input = change(name, label, edit);
    const result = call(emit, args(input, label));
    const diagnostic = "scalar unit refused: " + reason;
    requireLeanRejection(result, label, diagnostic);
    assert.equal(result.stderr, diagnostic + "\n", label);
    assert.equal(result.stdout, "");
    for (const ext of [".mjs", ".d.mts"]) assert(!existsSync(file(label + ext)));
    refused++;
  }
  for (const [name, op, mode] of [
    ["add_i32", "Add", "Wrap"], ["sub_i32", "Sub", "UB"], ["mul_i32", "Mul", "Wrap"],
    ["div_i32", "Div", "UB"], ["rem_i32", "Rem", "Wrap"], ["mul_f64", "Mul", "Panic"],
    ["div_f64", "Div", "Wrap"], ["rem_f64", "Rem", "Panic"],
  ]) {
    refuse(name, "mode-" + name, ({binary}) => {
      assert(Object.hasOwn(binary[0][0], op));
      binary[0][0][op] = mode;
    }, "scalar Core refuses statement/effect");
  }
  refuse("neg_i32", "wrap-neg", ({unary}) => unary[0].Neg = "Wrap", "float negation requires f64");
  refuse("neg_f64", "panic-neg", ({unary}) => unary[0].Neg = "Panic", "checked negation requires i32");
  for (const [name, from, to] of [["neg_f64", "F64", "F32"], ["neg_i32", "I32", "I64"]]) {
    refuse(name, "width-" + to, ({f}) => {
      Object.assign(f, JSON.parse(JSON.stringify(f).replaceAll('"' + from + '"', '"' + to + '"')));
    }, "record/scalar frontend refuses reference or unsupported type");
  }
  for (const [i, spelling] of ["-0", "03", "+3", "-2147483649", "2147483648"].entries()) {
    refuse("offset", "integer-" + i, ({binary}) =>
      binary[0][2].Const.Untagged.kind.Integer.Signed[1] = spelling,
      i < 3 ? "mistyped or noncanonical i32 literal" : "invalid i32 literal");
  }
  refuse("offset", "wrong-sign-width", ({binary}) =>
    binary[0][2].Const.Untagged.kind.Integer.Signed[0] = "I16", "mistyped or noncanonical i32 literal");
  refuse("sign", "duplicate", ({dispatch}) => dispatch.branches[1][0] = dispatch.branches[0][0],
    "duplicate i32 switch tag");
  refuse("sign", "bad-arm", ({dispatch}) => dispatch.branches[1][1] = 20, "unknown or unselected i32 switch branch");
  refuse("sign", "fallback", ({dispatch}) => dispatch.fallback = null, "i32 switch requires fallback");
  refuse("sign", "wrong-tag", ({dispatch}) => dispatch.branches[0][0].Untagged.kind.Integer.Signed[0] = "I64",
    "mistyped or noncanonical i32 literal");
  refuse("less_i32", "wrong-local", ({binary}) =>
    binary[0][1].Move.ty.Untagged.Scalar = {Float: "F64"}, "LLBC place type mismatch");
  refuse("f64_to_i32", "cast-result", ({unary}) =>
    unary[0].Cast.Scalar = {Integer: {Unsigned: "U32"}}, "LLBC assignment/destination type mismatch");
  const literal = binary => binary[0][2].Const.Untagged.kind.Float;
  refuse("scale", "float-width", ({binary}) => literal(binary).ty = "F32", "mistyped or noncanonical f64 bits");
  for (const [i, bits] of ["-1", "18446744073709551616", "+1", "01"].entries()) {
    refuse("scale", "bits-" + i, ({binary}) => literal(binary).bits = bits,
      i < 2 ? "invalid f64 bits" : "mistyped or noncanonical f64 bits");
  }

  // Valid source edits must change the emitted bytes and the executed result.
  for (const [name, edit, input, expected] of [
    ["add_i32", ({binary}) => binary[0][0] = {Sub: "Panic"}, [8, 3], 5],
    ["scale", ({binary}) => Object.assign(literal(binary), {bits: "4615063718147915776", value: "3.5"}), [1], 3.4],
  ]) {
    const label = "changed-" + name;
    const inputPath = change(name, label, edit);
    run(emit, args(inputPath, label));
    assert.notEqual(hash(readFileSync(file(label + ".mjs"))), hashes.mjs);
    assert.deepEqual(readFileSync(file(label + ".d.mts")), readFileSync(file("live.d.mts")));
    const module = await import(pathToFileURL(file(label + ".mjs")));
    assert.notEqual(live[name](...input), expected);
    assert.equal(module[name](...input), expected);
    assert.equal(decode(run(check, ["llbc", inputPath, manifest], [roots.indexOf(name), ...input].join(" ") + "\n")[0]), expected);
  }
}

console.log({fixture, refused, exports: roots.length, checked: signatures.size, cases: rows.length,
  traps: rust.filter(x => x === "panic").length, invalid, hashes, input: hash(readFileSync(source))});
