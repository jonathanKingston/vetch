// Focused opt-in check. Run with the original Charon extraction, diagnostic
// Core executor and the unmodified native Rust oracle. An existing legacy
// module is an optional additional oracle, never an input to emission.
import { llbcDecls } from './llbc.mjs';
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [emit, check, llbc, native, reference] = process.argv.slice(2);
assert(native, "usage: node tools/verify_shared_generics.mjs EMIT CHECK LLBC NATIVE [REFERENCE.mjs]");
const dir = mkdtempSync(join(tmpdir(), "shared-generics-"));
const text = path => readFileSync(path, "utf8");
const sha = path => createHash("sha256").update(readFileSync(path)).digest("hex");
const roots = ["pick_u32", "pick_bool", "square_total", "rect_total", "mixed", "scores",
  "sides_total", "repeated", "chosen_total", "swapped_left", "swapped_flag", "tiles"];
const write = (name, data) => {
  const path = join(dir, name + ".json");
  writeFileSync(path, JSON.stringify(data));
  return path;
};
const manifest = (name, names) => write(name, {
  roots: names, exports: names.map((name, i) => ({ name, function: i })),
  boundary: "checked_rust_scalars"
});
const all = manifest("unit", roots);
const source = JSON.parse(text(llbc));
const decl = (t, name) => {
  const found = llbcDecls(t.fun_decls).filter(d => d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident?.[0] === name);
  assert.equal(found.length, 1, name);
  return found[0];
};
const statements = (t, name) => decl(t, name).body.Structured.body.statements.map(s => s.kind);
const call = (t, name) => statements(t, name).find(s => s.Call).Call.call.func.Regular;
const square = t => call(t, "square_total").generics.trait_refs[0].skip_binder.Untagged;
const impl = t => t.trait_impls[square(t).kind.TraitImpl.id].Ok;
const rejected = (name, pattern, mutate, requested = all) => {
  const original = structuredClone(source);
  mutate(original.translated);
  const file = write(name, original);
  const output = join(dir, name + ".mjs");
  const result = spawnSync(emit, ["llbc", file, requested, output], { encoding: "utf8" });
  assert.ifError(result.error);
  assert.equal(result.signal, null, name);
  assert.equal(result.status, 1, name + ": " + result.stderr);
  assert.match(result.stderr, /^scalar unit refused: /);
  assert.match(result.stderr, pattern, name);
  assert(!existsSync(output) && !existsSync(join(dir, name + ".d.mts")), name);
};

try {
  const modules = [];
  for (const name of ["first", "second"]) {
    const js = join(dir, name + ".mjs");
    execFileSync(emit, ["llbc", llbc, all, js]);
    const module = await import(pathToFileURL(js));
    assert.deepEqual(Object.keys(module).sort(), [...roots].sort());
    const types = join(dir, name + ".d.mts");
    assert.deepEqual([...text(types).matchAll(/^export function (\w+)\(/gm)].map(m => m[1]), roots);
    modules.push({ module, js: sha(js), types: sha(types) });
  }
  const [first, second] = modules;
  assert.equal(first.js, second.js);
  assert.equal(first.types, second.types);
  const js = first.module;
  const oracles = [js];
  if (reference) oracles.push(await import(pathToFileURL(reference)));

  const unsigned = [0, 1, 7, 0x3fffffff, 0x40000000, 0x7fffffff, 0x80000000, 0xffffffff];
  const cases = [["sides_total"], ["repeated", 1, 2000]];
  for (const a of unsigned) {
    cases.push(["square_total", a]);
    for (const n of [0, 1, 3]) cases.push(["repeated", a, n]);
    for (const flag of [true, false]) cases.push(["tiles", a, flag]);
    for (const b of unsigned) {
      cases.push(["rect_total", a, b], ["scores", a, b], ["swapped_left", a, b]);
      for (const h of [0, 1, 0xffffffff]) cases.push(["mixed", a, b, h]);
      // Both eagerly computed operands must still trap, even the unselected one.
      for (const first of [true, false]) cases.push(["pick_u32", first, a, b], ["chosen_total", first, a, b]);
    }
  }
  for (const a of [true, false]) for (const b of [true, false]) {
    cases.push(["swapped_flag", a, b], ["pick_bool", true, a, b], ["pick_bool", false, a, b]);
  }
  const run = (bin, args, names) => execFileSync(bin, args, { encoding: "utf8",
    input: cases.map(([name, ...values]) => [names(name), ...values].join(" ")).join("\n") + "\n"
  }).trim().split("\n");
  const expected = run(native, [], name => name);
  assert.equal(expected.length, cases.length);
  assert.deepEqual(run(check, ["llbc", llbc, all], name => roots.indexOf(name)), expected);
  for (const [i, [name, ...args]] of cases.entries()) {
    for (const output of oracles) {
      if (expected[i] === "panic") {
        assert.throws(() => output[name](...args), /^Error: Rust panic$/, cases[i].join(" "));
      } else assert.deepEqual(output[name](...args), JSON.parse(expected[i]), cases[i].join(" "));
    }
  }
  assert.throws(() => js.pick_u32(1, 0, 0), TypeError);
  assert.throws(() => js.pick_bool(true, false, 0), TypeError);
  for (const invalid of [NaN, Infinity, -1, 0.1, 2 ** 32, "1", 1n]) {
    assert.throws(() => js.chosen_total(true, 1, invalid), RangeError);
  }

  // A well-typed source change must change both the body and its result.
  const changed = structuredClone(source);
  const forwarded = statements(changed.translated, "pick_u32").find(s => s.Call).Call.call.args;
  [forwarded[1], forwarded[2]] = [forwarded[2], forwarded[1]];
  const variant = join(dir, "changed.mjs");
  execFileSync(emit, ["llbc", write("changed", changed), all, variant]);
  assert.notEqual(first.js, sha(variant));
  assert.equal((await import(pathToFileURL(variant))).pick_u32(true, 5, 9), 9);
  assert.equal(js.pick_u32(true, 5, 9), 5);

  const controls = [
    ["duplicate-id", /noncanonical fun_decls/, t => { decl(t, "total").def_id = 0; }],
    ["private-root", /public monomorphic roots/, () => {}, manifest("private", ["pick"])],
    ["public-generic", /public generic functions cannot be exported/, t => {
      decl(t, "pick").item_meta.attr_info.public = true;
    }],
    ["missing-type", /argument arity/, t => { call(t, "pick_bool").generics.types = []; }],
    ["wrong-copy", /discharge its declared trait clause/, t => {
      call(t, "pick_bool").generics.trait_refs = call(t, "pick_u32").generics.trait_refs;
    }],
    ["wrong-self", /disagree on Self/, t => {
      square(t).kind.TraitImpl = call(t, "rect_total").generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl;
    }],
    ["wrong-slot", /method slot mismatch/, t => { impl(t).methods[0].kind.TraitMethod[1]++; }],
    ["wrong-method", /method (slot|owner) mismatch/, t => {
      impl(t).methods[0].skip_binder.id = impl(t).methods[2].skip_binder.id;
    }],
    ["wrong-default", /default method owner mismatch/, t => {
      t.trait_decls[impl(t).impl_trait.id].Ok.methods[1].skip_binder.default.id = 0;
    }],
    ["method-signature", /trait slot signature/, t => {
      t.trait_decls[impl(t).impl_trait.id].Ok.methods[0].skip_binder.signature.output.Untagged.Scalar = "Bool";
    }],
    ["wrong-parent", /disagree on Self|supertrait implementation mismatch/, t => {
      const derived = llbcDecls(t.trait_impls).find(d => d?.item_meta.is_local && d.implied_trait_refs.length);
      derived.implied_trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id = derived.def_id;
    }],
    ["negative-impl", /unsupported generic trait implementation|trait implementation provenance/, t => {
      impl(t).is_negative = true;
    }],
    ["compiler-hook", /without compiler hooks/, t => { t.trait_decls[impl(t).impl_trait.id].Ok.item_meta.lang_item = "Drop"; }],
    ["const-argument", /argument arity/, t => {
      call(t, "pick_bool").generics.const_generics.push(1);
    }],
    ["growing-type", /polymorphic type growth/, t => {
      const args = call(t, "forward").generics;
      const type = structuredClone(call(t, "square_total").generics.types[0]);
      type.Untagged.Adt.generics.types.push(args.types[0]);
      args.types[0] = type;
    }],
    ["instance-budget", /more than 512 generic instances/, t => {
      // Force the existing specialization ceiling before any Core budget.
      const template = decl(t, "pick");
      const wrapper = decl(t, "pick_u32").body.Structured.body.statements;
      const idx = wrapper.findIndex(s => s.kind.Call);
      assert(idx >= 0);
      for (let i = 0; i < 513; ++i) {
        const instance = structuredClone(template);
        instance.def_id = t.fun_decls.length;
        instance.item_meta.name.Untagged.elem.Ident[0] = "extra_pick_" + i;
        t.fun_decls.push({Ok: instance});
        const invocation = structuredClone(wrapper[idx]);
        invocation.kind.Call.call.func.Regular.kind.Fun = instance.def_id;
        wrapper.push(invocation);
      }
    }],
    ["receiver-region", /receiver region/, t => {
      decl(t, "total").signature.inputs[0].Untagged.Ref[0].Var.Free = 9;
    }],
    ["unknown-region", /out-of-scope generic call region/, t => {
      call(t, "square_total").generics.regions[0].Body = 99999;
    }],
    ["mutable", /exact shared borrow/, t => {
      statements(t, "square_total").find(s => s.Assign?.[1].Ref).Assign[1].Ref.kind = "Mut";
    }],
    ["wrong-metadata", /exact shared borrow/, t => {
      statements(t, "square_total").find(s => s.Assign?.[1].Ref).Assign[1].Ref.ptr_metadata = null;
    }],
    ["reassign", /reassignment of an immutable generic product/, t => {
      const body = decl(t, "square_total").body.Structured.body.statements;
      const i = body.findIndex(s => s.kind.Assign?.[1].Aggregate);
      assert(i >= 0);
      body.splice(i, 0, structuredClone(body[i]));
    }],
    ["wrong-view", /generic products require an exact shared borrow|generic place annotation mismatch/, t => {
      const read = statements(t, "square_total").find(s => s.Assign?.[1].Ref).Assign[1].Ref;
      read.place.ty = call(t, "rect_total").generics.types[0];
    }],
    ["call-safety", /safety or arity/, t => {
      statements(t, "pick_bool").find(s => s.Call).Call.call.safety = "Unsafe";
    }],
  ];
  for (const args of controls) rejected(...args);
  console.log(JSON.stringify({ roots, nativeCoreJs: cases.length, legacy: Boolean(reference),
    panics: expected.filter(x => x === "panic").length, refusals: controls.length,
    source: sha(llbc), js: first.js, declarations: first.types }));
} finally {
  rmSync(dir, { recursive: true, force: true });
}
