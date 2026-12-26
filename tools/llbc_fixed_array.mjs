// Run the original public Rust function and a different literal lookup.
// The new route receives the exact LLBC file for every positive case.
import { llbcTables } from './llbc.mjs';
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [emit, check, original, charon] = process.argv.slice(2);
assert(charon, "usage: node tools/llbc_fixed_array.mjs EMIT CHECK HOST_LLBC CHARON");
const dir = mkdtempSync(join(tmpdir(), "llbc-fixed-array-"));
const file = name => join(dir, name);
const save = (name, value) => {
  writeFileSync(file(name), value, { flag: "wx" });
  return file(name);
};
const run = (cmd, args, input) => execFileSync(cmd, args, { input, encoding: "utf8", timeout: 60000 });
const manifest = name => save(name + ".json", JSON.stringify({
  roots: [name], exports: [{ name, function: 0 }], boundary: "checked_rust_scalars",
}));
const host = manifest("indexed_value"), fixture = manifest("palette");
const rust = save("native.rs", [
  '#[allow(dead_code)] #[path=' + JSON.stringify(resolve("src/host.rs")) + '] mod host;',
  '#[path=' + JSON.stringify(resolve("tools/llbc_fixed_array_fixture.rs")) + '] mod fixture;',
  'fn main() {',
  '    std::panic::set_hook(Box::new(|_| {}));',
  '    for line in std::io::stdin().lines() {',
  '        let i: u32 = line.unwrap().parse().unwrap();',
  '        for f in [host::indexed_value, fixture::palette] {',
  '            match std::panic::catch_unwind(|| f(i)) {',
  '                Ok(value) => println!("{value}"), Err(_) => println!("panic"),',
  '            }',
  '        }',
  '    }',
  '}',
].join("\n"));
const native = file("native");
run("rustc", ["--edition=2024", "-C", "overflow-checks=on", rust, "-o", native]);
const indices = [0, 1, 2, 3, 4, 5, 255, 65536, 2 ** 31, 0xfffffffe, 0xffffffff];
const observations = run(native, [], indices.join("\n") + "\n").trim().split("\n");
assert.equal(observations.length, indices.length * 2);
const invalid = [-1, 0.5, NaN, Infinity, 2 ** 32, 0n, true, null, undefined, "1",
  { valueOf() { assert.fail("coercion"); } }];
let compared = 0, refused = 0;
async function positive(name, label, llbc, spec, column) {
  const path = file(label + ".mjs");
  const core = run(check, ["llbc", llbc, spec], indices.map(i => "0 " + i + "\n").join("")).trim().split("\n");
  assert.equal(core.length, indices.length);
  run(emit, ["llbc", llbc, spec, path]);
  run(emit, ["llbc", llbc, spec, file(label + "-repeat.mjs")]);
  for (const ext of [".mjs", ".d.mts"])
    assert.deepEqual(readFileSync(file(label + ext)), readFileSync(file(label + "-repeat" + ext)));
  assert.equal(readFileSync(file(label + ".d.mts"), "utf8"),
    "export function " + name + "(p0: number): number;\n");
  const module = await import(pathToFileURL(path));
  assert.deepEqual(Object.keys(module), [name]);
  const lookup = module[name];
  for (const [offset, i] of indices.entries()) {
    const expected = observations[2 * offset + column];
    assert.equal(core[offset], expected);
    if (expected === "panic") assert.throws(() => lookup(i), { name: "Error", message: "Rust panic" });
    else assert.equal(lookup(i), Number(expected));
    compared++;
  }
  assert.equal(lookup(-0), Number(observations[column]));
  for (const bad of invalid)
    assert.throws(() => lookup(bad), { name: "RangeError", message: "Expected a Rust u32" });
}
await positive("indexed_value", "host", original, host, 0);
for (const width of [32, 64]) {
  const label = "palette-" + width;
  const llbc = file(label + ".llbc");
  run(charon, ["rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
    "--dest-file=" + llbc, "--", "--crate-name=llbc_fixed_array_fixture", "--crate-type=lib",
    "--edition=2024", "--out-dir", dir, ...(width === 32 ? ["--target=wasm32-unknown-unknown"] : []),
    "tools/llbc_fixed_array_fixture.rs"]);
  assert.equal(JSON.parse(readFileSync(llbc)).translated.target_information[0].value.target_pointer_size, width / 8);
  await positive("palette", label, llbc, fixture, 1);
}

const shape = "fixed array lookup requires a closed safe u32 leaf";
const literal = "fixed array lookup requires 1 to 256 canonical u32 literals";
const schedule = "fixed array lookup requires the original checked index and immediate shared read";
const standard = "fixed array requires the standard array and slice Index implementations";
const raw = readFileSync(original);
for (const [label, reason, change] of [
  ["unsafe", shape, ({ root }) => { root.signature.is_unsafe = true; }],
  ["private", shape, ({ root }) => { root.item_meta.attr_info.public = false; }],
  ["mutable-input", shape, ({ body }) => { body.locals.locals[1].mutable = true; }],
  ["overflow", literal, ({ elements }) => { elements[0].Const.Untagged.kind.Integer.Unsigned[1] = "4294967296"; }],
  ["leading-zero", literal, ({ elements }) => { elements[0].Const.Untagged.kind.Integer.Unsigned[1] = "07"; }],
  ["budget", literal, ({ elements }) => { elements.push(...Array(255).fill(elements[0])); }],
  ["extent", schedule, ({ call }) => { call.func.Regular.generics.const_generics[0].Untagged.kind.Integer.Unsigned[1] = "3"; }],
  ["cast", schedule, ({ steps }) => { steps[6].Assign[1].UnaryOp[0].Cast.Scalar.Integer.Unsigned = "U32"; }],
  ["mutable-loan", schedule, ({ steps }) => { steps[10].Assign[1].Ref.kind = "Mut"; }],
  ["loan-source", schedule, ({ steps }) => { steps[10].Assign[1].Ref.place.kind.Local = 4; }],
  ["wrong-read", schedule, ({ steps }) => { steps[13].Assign[1].Use[0].Copy[0].kind.Projection[0].kind.Local = 5; }],
  ["wrong-copy", schedule, ({ call }) => { call.args[1].Copy[1].Untagged.kind.TraitImpl.id += 1; }],
  ["wrong-method", schedule, ({ call }) => { call.func.Regular.kind.Fun += 1; }],
  ["erased-region", schedule, ({ call }) => { call.func.Regular.generics.regions = [{ Body: 0 }]; }],
  ["forged-trait", schedule, ({ call }) => { call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id += 1; }],
  ["unwind", schedule, ({ steps }) => { steps[12].Call.on_unwind.statements[0].kind = "UnwindResume"; }],
  ["extra-effect", schedule, ({ body }) => { body.body.statements.push(body.body.statements[12]); }],
  ["local-method", "specialization requires transparent local items without compiler hooks",
    ({ method }) => { method.item_meta.is_local = true; }],
  ["opacity", standard, ({ method }) => { method.item_meta.opacity = "Transparent"; }],
  ["impl", standard, ({ impl }) => { impl.methods[0].skip_binder.id += 1; }],
  ["slice-link", standard, ({ sliceImpl }) => { sliceImpl.is_unsafe = true; }],
]) {
  const doc = JSON.parse(raw);
  const { fun_decls: functions, trait_impls: impls } = llbcTables(doc.translated);
  const root = functions.find(d => d?.item_meta.name.Untagged.elem?.Ident?.[0] === "indexed_value");
  const body = root.body.Structured;
  const steps = body.body.statements.map(s => s.kind);
  const call = steps[12].Call.call;
  const method = functions.find(d => d?.def_id === call.func.Regular.kind.Fun);
  const impl = impls.find(d => d?.def_id === method.src.TraitImpl.impl_ref.id);
  const slice = call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id;
  const sliceImpl = impls.find(d => d?.def_id === slice);
  change({ root, body, steps, call, method, impl, sliceImpl, elements: steps[2].Assign[1].Aggregate[1] });
  const changed = save(label + ".llbc", JSON.stringify(doc));
  const path = file(label + ".mjs");
  const result = spawnSync(emit, ["llbc", changed, host, path], { timeout: 60000, encoding: "utf8" });
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  assert.equal(result.status, 1, label);
  assert.equal(result.stderr.trim(), "scalar unit refused: " + reason, label);
  assert(!existsSync(path) && !existsSync(file(label + ".d.mts")));
  refused++;
}
console.log("Fixed array lookups passed", compared, "native/Core/Oxc cases,",
  3 * invalid.length, "boundary refusals, 3 signed-zero cases and", refused, "exact LLBC refusals.");
