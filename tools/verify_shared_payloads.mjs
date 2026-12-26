// Usage and trust boundary in docs/shared-payloads.md. Each invocation owns a new directory.
import { llbcDecls } from './llbc.mjs';
import assert from "node:assert/strict";
import {requireLeanRejection} from "./lean_rejection.mjs";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const [driver, inputs, native, legacy, out, tsc, compiler, pinned] = process.argv.slice(2).map(p => resolve(p));
assert(compiler, "missing scalar-unit-emit CLI");
assert(tsc, "expected DRIVER LLBC_DIR NATIVE_DIR LEGACY_DIR NEW_OUTPUT TSC SCALAR_UNIT_EMIT [PINNED_RECEIPT]");
mkdirSync(out);
const read = path => readFileSync(path, "utf8");
const sha = path => createHash("sha256").update(readFileSync(path)).digest("hex");
const save = (name, data) => {
  const path = join(out, name);
  writeFileSync(path, typeof data === "string" ? data : JSON.stringify(data) + "\n", { flag: "wx" });
  return path;
};
const manifest = (name, roots) => save(name + ".json", {
  roots, exports: roots.map((name, functionIndex) => ({ name, function: functionIndex })),
  boundary: "checked_rust_scalars"
});
const modules = {
  payload_enum: ["shape", "event", "perimeter", "pair", "score", "tag", "tagged_size", "reshape"],
  result_try: ["checked_sub", "span", "chain", "guarded", "recover", "describe", "nested", "widen"],
  try_from_enum: ["classify", "remapped"],
};
const run = (bin, args, lines = []) => execFileSync(bin, args, {
  encoding: "utf8", input: lines.map(x => x + "\n").join(""), timeout: 60000
}).trimEnd();
const load = file => import(pathToFileURL(file));
const observations = {};
// Optional, additive replay of the same sources and mutations. Keep the
// owned driver, CLI comparisons and original receipt independent.
const liveDriver = process.env.LIVE_PAYLOAD_CHECK;
const live = {};
let typeChecks = "";

function samples(name, ref) {
  const cases = [];
  function add(op, args, input = args) { cases.push({ line: [op, ...args].join(" "), op, input }); }
  if (name === "payload_enum") {
    const shapes = [];
    for (const k of [0, 1, 2]) for (const a of [0, 1, 7, 0xfffffffe, 0xffffffff])
      for (const b of [0, 7, 0xffffffff]) shapes.push([k, a, b]);
    for (const s of shapes) {
      add("shape", s);
      for (const op of ["perimeter", "reshape"]) add(op, s, [ref.shape(...s)]);
    }
    for (const x of shapes.filter((_, i) => i % 3 === 0))
      for (const y of shapes.filter((_, i) => i % 4 === 0))
        add("pair", [...x, ...y], [ref.shape(...x), ref.shape(...y)]);
    for (const k of [0, 1, 2]) for (const a of [0, 1, 2, 3]) for (const b of [0, 1, 7, 0xffffffff])
      for (const flag of [false, true]) {
        const args = [k, a, b, flag];
        add("event", args);
        add("score", args, [ref.event(...args)]);
      }
    for (const id of [0, 3, 0xffffffff]) for (const k of [0, 1, 2]) for (const a of [0, 5, 0xffffffff])
      for (const op of ["tag", "tagged_size"]) add(op, [id, k, a]);
  } else if (name === "result_try") {
    const words = [0, 1, 2, 7, 49, 50, 51, 100, 0xfffffffe, 0xffffffff];
    for (const a of words) for (const b of words) {
      for (const op of ["checked_sub", "recover", "describe", "nested", "widen"]) add(op, [a, b]);
      for (const c of [0, 1, 50, 0xffffffff]) for (const op of ["span", "chain"]) add(op, [a, b, c]);
      for (const flag of [false, true]) add("guarded", [flag, a, b]);
    }
  } else {
    for (const code of [...Array.from({ length: 128 }, (_, i) => i), 0xfffffffe, 0xffffffff, 8])
      for (const op of modules[name]) add(op, [code]);
  }
  return cases;
}

const decl = (t, name) => {
  const found = llbcDecls(t.fun_decls).filter(d => d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident?.[0] === name);
  assert.equal(found.length, 1);
  return found[0];
};
const type = (t, name) => llbcDecls(t.type_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === name);
const body = (t, name) => decl(t, name).body.Structured.body.statements;
function search(node, key) {
  if (!node || typeof node !== "object") return [];
  return [...(Object.hasOwn(node, key) ? [node[key]] : []), ...Object.values(node).flatMap(v => search(v, key))];
}
const first = (t, name, key) => search(body(t, name), key)[0];
const residual = t => search(body(t, "widen"), "Regular").find(f => f.generics.trait_refs.length);
const method = t => t.fun_decls[first(t, "classify", "Regular").kind.Fun].Ok;
const bad = {
  payload_enum: [
    ["bad-id", /noncanonical payload declaration/, t => type(t, "Shape").def_id++],
    ["discriminant", /variant identity or discriminant/, t => type(t, "Shape").kind.Enum[1].discriminant.Signed[1] = "0"],
    ["wrong-name", /DuplicateField/, t => type(t, "Shape").kind.Enum[0].name = "Rect"],
    ["tuple-index", /positional label/, t => type(t, "Event").kind.Enum[0].fields[1].name = "_2"],
    ["missing-field", /payload field arity/, t => first(t, "shape", "Aggregate")[1].pop()],
    ["unknown-tag", /unknown payload constructor tag/, t => first(t, "shape", "Aggregate")[0].Adt[1] = 9],
    ["wrong-payload", /payload field type mismatch/, t => first(t, "event", "Aggregate")[1].reverse()],
    ["nominal", /payload discriminant/, t => first(t, "reshape", "Switch").data.branches[0][0].Untagged.kind.Discriminant[0].id++],
    ["duplicate-case", /payload discriminant/, t => first(t, "reshape", "Switch").data.branches[0][0].Untagged.kind.Discriminant[1] = 1],
    ["missing-case", /non-exhaustive/, t => first(t, "reshape", "Switch").data.branches.pop()],
    ["wrong-arm", /outside selected arm/, t => first(t, "reshape", "Field")[0] = 0],
    ["double-move", /after payload move/, t => {
      const args = first(t, "shape", "Aggregate")[1];
      args[1] = structuredClone(args[0]);
    }],
    ["recursion", /recursive payload call graph/, t => {
      const d = decl(t, "shape");
      const target = body(t, "shape");
      const args = d.signature.inputs.map((ty, i) => ({ Move: { kind: { Local: i + 1 }, ty } }));
      target.splice(1, 0, { kind: { Call: {
        call: { func: { Regular: { kind: { Fun: d.def_id },
          generics: { regions: [], types: [], const_generics: [], trait_refs: [] } } }, args, safety: "Inherit" },
        dest: { kind: { Local: 0 }, ty: d.signature.output },
        on_unwind: { statements: [{ kind: "UnwindResume" }] }
      } } });
      target.splice(2, target.length - 2, { kind: "Return" });
    }],
    ["copy-provenance", /Copy witness/, t => first(t, "reshape", "Copy")[1].Untagged.kind.TraitImpl.id++],
    ["owner-lifetime", /outlives its owner/, t => {
      const steps = body(t, "perimeter");
      steps.splice(steps.findIndex(s => s.kind.Call), 0, {kind: {StorageDead: 1}});
    }],
    ["late-effect", /unreachable payload statements/, t => body(t, "shape").push({ kind: "Return" })],
    ["wrong-borrow-region", /local annotation/, t => first(t, "perimeter", "Call").call.args[0].Move.ty.Untagged.Ref[0].Body++],
    ["mutable-loan", /unsupported payload assignment/, t => search(body(t, "perimeter"), "Ref").find(r => r.place).kind = "Mut"],
    ["cleanup", /unwind/, t => first(t, "perimeter", "Call").on_unwind.statements.at(-1).kind = "Return"],
    ["unsafe", /invalid payload call/, t => first(t, "event", "Call").call.safety = "Unsafe"],
    ["private", /unique public monomorphic/, t => decl(t, "shape").item_meta.attr_info.public = false],
  ],
  result_try: [
    ["fake-result", /invalid standard Result/, t => type(t, "Result").item_meta.diagnostic_item = null],
    ["result-field", /invalid standard Result/, t => type(t, "Result").kind.Enum[0].fields[0].ty.Untagged.TypeVar.Free = 1],
    ["result-tag", /invalid Result tag/, t => first(t, "checked_sub", "Aggregate")[0].Adt[1] = 2],
    ["result-arity", /requires one field/, t => first(t, "checked_sub", "Aggregate")[1] = []],
    ["result-payload", /Result payload type mismatch/, t => search(body(t, "limit"), "Aggregate").find(x => x[0].Adt[0].id === type(t, "Result").def_id && x[0].Adt[1] === 1)[0].Adt[1] = 0],
    ["wrong-result-arm", /Result projection outside/, t => first(t, "recover", "Field")[0] = 0],
    ["swapped-flow", /ControlFlow variant/, t => type(t, "ControlFlow").kind.Enum[0].fields[0].ty.Untagged.TypeVar.Free = 0],
    ["try-argument", /branch arity/, t => search(body(t, "chain"), "Regular")[1].generics.types.pop()],
    ["residual-copy", /Copy witness/, t => {
      const copy = search(body(t, "chain"), "Copy").find(([v]) => v.ty.Untagged.Adt);
      copy[1].Untagged.kind.TraitImpl.generics.trait_refs.reverse();
    }],
    ["wrong-trait", /residual From witness/, t => residual(t).generics.trait_refs[0].skip_binder.Untagged.trait_decl_ref.id++],
    ["wrong-conversion", /nonidentity residual/, t => {
      residual(t).generics.trait_refs = search(body(t, "chain"), "Regular").find(f => f.generics.trait_refs.length).generics.trait_refs;
    }],
    ["from-owner", /conversion method owner/, t => decl(t, "from").src.TraitImpl.impl_ref.id++],
    ["residual-signature", /invalid standard from_residual/, t => t.fun_decls[residual(t).kind.Fun].Ok.signature.is_unsafe = true],
    ["erase-panic", /unsupported payload scalar operation/, t => first(t, "from", "BinaryOp")[0].Add = "Wrap"],
  ],
  try_from_enum: [
    ["nonunit-error", /unit error/, t => {
      const types = t.trait_impls[method(t).src.TraitImpl.impl_ref.id].Ok.impl_trait.generics.types;
      types[2] = structuredClone(types[1]);
    }],
    ["try-owner", /conversion method owner/, t => method(t).src.TraitImpl.impl_ref.id++],
    ["try-slot", /conversion trait method slot/, t => t.trait_decls[method(t).src.TraitImpl.trait_ref.id].Ok.methods[0].kind.TraitMethod[1]++],
    ["try-target", /payload destination/, t => first(t, "classify", "Regular").kind.Fun = first(t, "remapped", "Regular").kind.Fun],
    ["numeric-tag", /enum discriminator|discriminant/, t => type(t, "Mode").kind.Enum[0].discriminant.Unsigned[1] = "9"],
    ["negative", /invalid conversion implementation/, t => t.trait_impls[method(t).src.TraitImpl.impl_ref.id].Ok.is_negative = true],
    ["panic-cleanup", /unwind|cleanup/, t => first(t, "check_rejection", "Panic").on_unwind.statements.at(-1).kind = "Return"],
  ]
};

function refuse(label, file, all, pattern) {
  const js = join(out, label + ".mjs");
  const result = spawnSync(driver, [file, all, js], { encoding: "utf8", timeout: 30000 });
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  assert.equal(result.status, 1, label + " " + result.stderr);
  assert.equal(result.stdout, "");
  requireLeanRejection(result, label, "payload check: ");
  assert.match(result.stderr, /^payload check: /);
  assert.doesNotMatch(result.stderr, /panicked|overflowed|out of memory|allocate|os error|permission denied|timed out/i);
  assert.match(result.stderr, pattern, label + " " + result.stderr);
  assert(!existsSync(js) && !existsSync(join(out, label + ".d.mts")));
  const direct = spawnSync(compiler, ["llbc", file, all, js, "--owned-payloads"],
    { encoding: "utf8", timeout: 30000 });
  const expected = result.stderr.replace(/^payload check: /, "scalar unit refused: ");
  requireLeanRejection(direct, label + " CLI", expected.trimEnd());
  assert.equal(direct.stdout, "");
  assert.equal(direct.stderr, expected);
  assert(!existsSync(js) && !existsSync(join(out, label + ".d.mts")));
  if (liveDriver) {
    const check = spawnSync(liveDriver, [file, all, js], { encoding: "utf8", timeout: 30000 });
    requireLeanRejection(check, label + " live", "live payload check: ");
    assert.equal(check.stdout, "");
    assert.equal(check.stderr, "live " + result.stderr);
    assert(!existsSync(js) && !existsSync(join(out, label + ".d.mts")));
  }
}

for (const [name, root, pattern] of [
  ["result_unwrap", "force", /unsupported opaque call/],
  ["owned_drop", "release", /explicit drop/],
]) {
  const input = join(inputs, name + ".llbc");
  assert.equal(JSON.parse(read(input)).translated.files[0].contents, read(new URL(name + ".rs", import.meta.url)));
  refuse(name, input, manifest(name, [root]), pattern);
  observations[name] = { llbc: sha(input), refused: true };
}

for (const [name, roots] of Object.entries(modules)) {
  const llbc = join(inputs, name + ".llbc");
  const old = join(legacy, name + ".old.mjs");
  const oldTypes = join(legacy, name + ".old.d.mts");
  const binary = join(native, name + "-native");
  const source = JSON.parse(read(llbc));
  assert.equal(source.translated.files[0].contents, read(new URL(name + ".rs", import.meta.url)),
    name + " source does not match Charon input");
  const all = manifest(name, roots);
  const emit = (label, file = llbc, requested = all, lines = []) => {
    const js = join(out, label + ".mjs");
    const types = join(out, label + ".d.mts");
    const result = run(driver, [file, requested, js], lines);
    const direct = join(out, label + "-cli.mjs");
    assert.equal(run(compiler, ["llbc", file, requested, direct, "--owned-payloads"]), "");
    const bytes = [sha(js), sha(types)];
    assert.deepEqual([sha(direct), sha(join(out, label + "-cli.d.mts"))], bytes);
    let view;
    if (liveDriver) {
      view = join(out, label + "-live.mjs");
      assert.equal(run(liveDriver, [file, requested, view]), "");
      assert.equal(sha(join(out, label + "-live.d.mts")), bytes[1]);
      assert.doesNotMatch(read(view), /\bimport\b/);
      // The flagless command selects this same live route for unhosted payload
      // modules that the scalar admission refuses. Bind it to these bytes.
      const plain = join(out, label + "-plain.mjs");
      assert.equal(run(compiler, ["llbc", file, requested, plain]), "");
      assert.deepEqual([sha(plain), sha(join(out, label + "-plain.d.mts"))],
        [sha(view), sha(join(out, label + "-live.d.mts"))], label + " plain route");
    }
    return { js, types, result, bytes, view };
  };
  const ref = await load(old);
  const cases = samples(name, ref);
  const expected = run(binary, [], cases.map(x => x.line)).split("\n");
  assert.equal(expected.length, cases.length);
  const unit = emit(name, llbc, all, cases.map(x => JSON.stringify([x.op, x.input])));
  const core = unit.result.split("\n");
  assert.equal(core.length, expected.length);
  const js = await load(unit.js);
  const targets = [ref, js];
  if (liveDriver) targets.push(await load(unit.view));
  if (name !== "try_from_enum") {
    // Retain the original public constructor composition and hostile-input gates too.
    for (const file of [old, unit.js, ...(liveDriver ? [unit.view] : [])]) {
      run(process.execPath, [fileURLToPath(new URL(name + ".mjs", import.meta.url)), binary, file]);
    }
  }
  for (const output of targets) {
    const target = { payload_enum: "shape", result_try: "checked_sub", try_from_enum: "classify" }[name];
    for (const invalid of [NaN, Infinity, -1, 0.5, 2 ** 32, "1", 1n, { valueOf() { throw Error("coerced"); } }]) {
      assert.throws(() => output[target](invalid, 0, 0), RangeError);
    }
  }
  assert.deepEqual(Object.keys(js), [...roots].sort());
  const repeat = emit(name + "-repeat");
  assert.deepEqual(repeat.bytes, unit.bytes);
  if (liveDriver) {
    assert.deepEqual(Object.keys(targets[2]), [...roots].sort());
    assert.equal(sha(repeat.view), sha(unit.view));
    if (name !== "payload_enum") assert.equal(sha(unit.view), sha(unit.js));
    live[name] = { js: sha(unit.view), types: unit.bytes[1], cases: cases.length };
  }
  save(name + "-reference.d.mts", read(oldTypes));
  typeChecks += `import * as a_${name} from "./${name}.mjs";
import * as b_${name} from "./${name}-reference.mjs";
const x_${name}: typeof a_${name} = b_${name};
const y_${name}: typeof b_${name} = a_${name};\n`;
  for (const root of roots) {
    const label = name + "-" + root;
    const single = emit(label, llbc, manifest(label, [root]));
    assert.deepEqual(Object.keys(await load(single.js)), [root]);
    if (liveDriver) assert.deepEqual(Object.keys(await load(single.view)), [root]);
  }
  for (const [i, { line, op, input }] of cases.entries()) {
    const panic = expected[i] === "panic";
    if (panic) assert.equal(core[i], "panic", line);
    else assert.deepEqual(JSON.parse(core[i]), JSON.parse(expected[i]), line);
    for (const output of targets) {
      if (panic) assert.throws(() => output[op](...input), /^Error: Rust panic$/, line);
      else assert.deepStrictEqual(output[op](...input), JSON.parse(expected[i]), line);
    }
  }
  if (name === "payload_enum") {
    // Public within a module cannot establish visibility outside the crate.
    const nested = structuredClone(source);
    const path = decl(nested.translated, "shape").item_meta.name.Untagged;
    path.parent = {Untagged: {parent: path.parent, elem: {Ident: ["private_module", 0]}}};
    refuse("nested-root", save("nested-root.llbc", nested), all, /unique public monomorphic/);
    // Force a filesystem failure after staging the declaration. This is
    // solely a no-overwrite check and cannot satisfy semantic rejection.
    const collision = save("occupied.mjs", "sentinel");
    const conflict = spawnSync(compiler, ["llbc", llbc, all, collision, "--owned-payloads"],
      {encoding: "utf8", timeout: 30000});
    assert.ifError(conflict.error);
    assert.equal(conflict.signal, null);
    assert.equal(conflict.status, 1);
    assert.equal(conflict.stdout, "");
    assert.equal(conflict.stderr, "scalar unit refused: " + collision + ": File exists (os error 17)\n");
    assert.equal(read(collision), "sentinel");
    assert(!existsSync(join(out, "occupied.d.mts")));
    for (const module of targets) {
      const same = Object.freeze({ $tag: "Circle", _0: 9 });
      assert.equal(module.pair(same, same), 18);
      assert.notEqual(module.reshape(same), same);
      const sentinel = new Error("getter");
      const field = { $tag: "Rect", get w() { throw sentinel; }, h: 4 };
      assert.throws(() => module.pair(field, null), e => e === sentinel);
      assert.throws(() => module.pair(null, field), TypeError);
      assert.throws(() => module.score({ $tag: "Draw", _0: same, _1: 1 }), TypeError);
      assert.throws(() => module.perimeter({ $tag: "Circle", w: 1 }), TypeError);
    }
  }
  for (const [label, pattern, mutate] of bad[name]) {
    const doc = structuredClone(source);
    mutate(doc.translated);
    assert.notDeepEqual(doc, source);
    const file = save(label + ".llbc", doc);
    refuse(label, file, all, pattern);
  }

  // A valid change must affect the actual selected computation and its bytes.
  const changed = structuredClone(source);
  const t = changed.translated;
  let probe;
  if (name === "payload_enum") {
    first(t, "shape", "Aggregate")[1].reverse();
    probe = ["shape", [1, 3, 8], { $tag: "Rect", w: 8, h: 3 }];
  } else if (name === "result_try") {
    first(t, "checked_sub", "Aggregate")[0].Adt[1] = 1;
    probe = ["checked_sub", [7, 5], { err: 2 }];
  } else {
    const d = method(t);
    search(d.body, "Aggregate").find(a => a[0].Adt[0].id === type(t, "Mode").def_id && a[0].Adt[1] === 0)[0].Adt[1] = 1;
    probe = ["classify", [8], 200];
  }
  const alt = emit(name + "-changed", save(name + "-changed.llbc", changed), all, [JSON.stringify(probe.slice(0, 2))]);
  assert.notEqual(alt.bytes[0], unit.bytes[0]);
  assert.deepEqual(JSON.parse(alt.result), probe[2]);
  assert.deepEqual((await load(alt.js))[probe[0]](...probe[1]), probe[2]);
  assert.notDeepEqual(js[probe[0]](...probe[1]), probe[2]);
  if (liveDriver) {
    assert.notEqual(sha(alt.view), sha(unit.view));
    assert.deepEqual((await load(alt.view))[probe[0]](...probe[1]), probe[2]);
    live[name].changed = sha(alt.view);
    if (name === "payload_enum") {
      const { livePayload, reverseReads, projectionOrder, escapingIdentity } =
        await import("./observable_views/live_payload.mjs");
      const traces = livePayload(ref, js, targets[2]);
      const reversed = emit("reverse-reads", save("reverse-reads.llbc", reverseReads(source)));
      assert.notEqual(sha(reversed.view), sha(unit.view));
      live[name].reversed = sha(reversed.view);
      if (pinned) {
        const saved = new URL("./observable_views/live_payload_bytes.json", import.meta.url);
        assert.deepEqual(live[name], JSON.parse(read(saved)), "stale live payload evidence");
      }
      traces.original = projectionOrder(ref);
      traces.reversed = projectionOrder(await load(reversed.view));
      assert.deepEqual(projectionOrder(targets[2]), traces.original);
      assert.deepEqual(traces.original, { result: 3, trace: "wwwhhhwh" });
      assert.deepEqual(traces.reversed, { result: 19, trace: "wwwhhhhw" });
      const escaping = save("escaping.llbc", escapingIdentity(source));
      const output = join(out, "escaping.mjs");
      assert.equal(run(driver, [escaping, all, output]), "");
      const input = { $tag: "Circle", _0: 7 };
      const copy = (await load(output)).reshape(input);
      assert.deepEqual(copy, input);
      assert.notEqual(copy, input);
      const refused = join(out, "escaping-live.mjs");
      const failure = spawnSync(liveDriver, [escaping, all, refused], { encoding: "utf8", timeout: 30000 });
      requireLeanRejection(failure, "borrowed return", "live payload identity cannot escape");
      assert.match(failure.stderr, /^live payload check: live payload function \d+: live payload identity cannot escape\n$/);
      assert(!existsSync(refused) && !existsSync(join(out, "escaping-live.d.mts")));
      save("live-observations.json", traces);
      live[name].observations = traces.summary;
    }
  }
  observations[name] = {
    roots, cases: cases.length, panics: expected.filter(s => s === "panic").length,
    refusals: bad[name].length, llbc: sha(llbc), rust: sha(new URL(name + ".rs", import.meta.url)),
    manifest: sha(all), legacy: sha(old), scalar: name === "try_from_enum" ? null : sha(join(legacy, "scalar.mjs")), legacyTypes: sha(oldTypes), oxc: unit.bytes[0], types: unit.bytes[1],
    changedOxc: alt.bytes[0]
  };
}
run(tsc, ["--strict", "--noEmit", "--module", "NodeNext", "--target", "ES2022", save("equivalent.mts", typeChecks)]);
save("receipt.json", JSON.stringify(observations, null, 2) + "\n");
if (pinned) assert.deepEqual(observations, JSON.parse(read(pinned)), "stale payload evidence");
if (liveDriver) {
  save("live-receipt.json", live);
  console.log(live);
}
console.log(JSON.stringify(observations, null, 2));
