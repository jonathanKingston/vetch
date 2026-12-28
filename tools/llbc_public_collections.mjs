// Exercise genuine public roots. No browser driver or private helper exports.
import { llbcDecls } from './llbc.mjs';
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [compiler, source, legacyPath, native, tsc] = process.argv.slice(2);
assert(tsc, "usage: node tools/llbc_public_collections.mjs SCALAR_UNIT_EMIT TODO_LLBC LEGACY_TODO_MJS TODO_NATIVE TSC");
const dir = mkdtempSync(join(tmpdir(), "llbc-public-collections-"));
const path = name => join(dir, name);
const json = (name, data) => {
  writeFileSync(path(name), JSON.stringify(data), { flag: "wx" });
  return path(name);
};
const empty = json("no-hosts.json", { imports: {}, host_signatures: {} });
const external = bindings => ["--host-bindings", bindings, "--wire-views", "--external-views"];
const roots = ["new_model", "set_all", "clear_completed"];
const input = readFileSync(source);
let refusals = 0;
function emit(label, names, { llbc = source, flags = external(empty), refusal } = {}) {
  const manifest = json(label + ".json", {
    roots: names,
    exports: names.map((name, index) => ({ name, function: index })),
    boundary: "checked_rust_scalars",
  });
  const js = path(label + ".mjs"), ts = path(label + ".d.mts");
  assert(!existsSync(js) && !existsSync(ts));
  const result = spawnSync(compiler, ["llbc", llbc, manifest, js, ...flags],
    { encoding: "utf8", timeout: 60000 });
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  assert.equal(result.status, refusal ? 1 : 0, label + " " + result.stderr);
  if (refusal) {
    assert.equal(result.stderr.trim(), "scalar unit refused: " + refusal, label);
    assert(!existsSync(js) && !existsSync(ts));
    refusals++;
    return;
  }
  assert(existsSync(ts));
  assert.doesNotMatch(readFileSync(js, "utf8"), /\bimport\b/);
  return js;
}

const load = name => import(pathToFileURL(name));
const legacy = await load(legacyPath);
const combined = await load(emit("combined", roots));
assert.deepEqual(Object.keys(combined).sort(), [...roots].sort());
emit("repeat", roots);
for (const ext of [".mjs", ".d.mts"])
  assert.deepEqual(readFileSync(path("combined" + ext)), readFileSync(path("repeat" + ext)));
const singles = {};
for (const root of roots.slice(1)) {
  const module = await load(emit(root, [root]));
  assert.deepEqual(Object.keys(module), [root]);
  singles[root] = module[root];
  const refusal = "storage plan refuses public or returned references";
  // The flagless command selects the same standalone external route.
  emit(root + "-plain", [root], { flags: [] });
  for (const ext of [".mjs", ".d.mts"])
    assert.deepEqual(readFileSync(path(root + "-plain" + ext)), readFileSync(path(root + ext)));
  emit(root + "-wire", [root], { flags: ["--host-bindings", empty, "--wire-views"], refusal });
}

writeFileSync(path("consumer.mts"), [
  'import { new_model, set_all, clear_completed } from "./combined.mjs";',
  'type Model = { tasks: Array<{ id: number; done: boolean; title: string }>; next_id: number; filter: 0 | 1 | 2 };',
  'const m: Model = new_model();',
  'const changed: boolean = set_all(m, clear_completed(m));',
  'm.tasks.push({ id: 1, done: changed, title: "🦀" });',
  '// @ts-expect-error no truthy coercion',
  'set_all(m, 1);',
  '// @ts-expect-error invalid filter tag',
  'clear_completed({ ...m, filter: 3 });',
].join("\n"));
execFileSync(tsc, ["--strict", "--noEmit", "--target", "ES2022", "--module", "NodeNext",
  "--moduleResolution", "NodeNext", path("consumer.mts")], { stdio: "inherit" });

// Native setup actions are mirrored by constructing the same plain input
// records in JS. Only the emitted public operations perform the bulk updates.
let histories = 0;
for (let count = 0; count <= 4; count++) {
  for (let mask = 0; mask < 2 ** count; mask++) {
    const actions = [];
    for (let i = 0; i < count; i++) {
      actions.push([0, 0, ["α", "🦀", "nul\0title", "e\u0301"][i]]);
      if (mask & (1 << i)) actions.push([1, i + 1, ""]);
    }
    actions.push([7, 0, ""], [6, 0, ""], [6, 1, ""], [6, 1, ""], [6, 0, ""],
      [6, 1, ""], [7, 0, ""], [7, 0, ""]);
    // Restart at id 1 for each native input independently.
    const expected = execFileSync(native, [], {
      input: actions.map(a => a.join("\t") + "\n").join(""), encoding: "utf8",
    });
    for (const api of [legacy, combined, singles]) {
      const model = api.new_model?.() ?? { tasks: [], next_id: 1, filter: 0 };
      const array = model.tasks;
      let output = "";
      for (const [code, id, title] of actions) {
        const before = [...array];
        let changed = true;
        if (code === 0) array.push({ id: model.next_id++, title, done: false });
        else if (code === 1) array[id - 1].done = true;
        else if (code === 6) changed = api.set_all(model, id === 1);
        else {
          const kept = before.filter(row => !row.done);
          changed = api.clear_completed(model);
          assert.equal(array.length, kept.length);
          kept.forEach((row, index) => assert.equal(array[index], row));
        }
        if (code === 6) before.forEach((row, index) => assert.equal(array[index], row));
        assert.equal(model.tasks, array);
        output += [changed, array.filter(row => !row.done).length, array.length, model.filter].join(" ") + "\n";
        for (const row of array)
          output += [row.id, row.done, Buffer.from(row.title).toString("hex")].join(" ") + "\n";
      }
      assert.equal(model.next_id, count + 1);
      assert.equal(output, expected);
    }
    histories++;
  }
}

function live(api, op, mode) {
  const trace = [], fault = {};
  let first = false, calls = 0, error, result;
  const target = {
    get done() { trace.push("read"); return mode === "untyped" ? "true" : first; },
    set done(v) { trace.push("write"); first = v; },
  };
  const later = {
    get done() { trace.push("late"); if (mode === "read") throw fault; return false; },
    set done(v) { trace.push("late-write"); if (mode === "write") throw fault; },
  };
  const rows = op === "set_all" ? [target, mode === "aliases" ? target : later] :
    [{ done: true }, { done: true }, { done: false }];
  const model = { next_id: 2, filter: 0, get tasks() {
    const call = calls++;
    trace.push("capture" + call);
    if (call === 0) return []; // validation followed by fresh live captures
    if (call === 3 && mode === "capture") throw fault;
    if (call === 2 && mode === "short") return [];
    return new Proxy(rows, { get(array, field) {
      trace.push(field);
      if (field === "splice" && mode === "splice" && rows.length === 2) throw fault;
      if (field === "1" && mode === "index") throw fault;
      if (field === "length" && mode === "wide" && call === 1) return 2 ** 32;
      return array[field];
    } });
  } };
  try { result = op === "set_all" ? api.set_all(model, true) : api.clear_completed(model); }
  catch (caught) { error = caught; }
  if (["splice", "capture", "index", "read", "write"].includes(mode)) assert.equal(error, fault);
  else if (mode === "short") assert.equal(error?.message, "Rust panic");
  else assert.equal(error, undefined);
  if (op === "set_all" && mode !== "short") assert.equal(first, true);
  if (mode === "splice") assert.equal(rows.length, 2);
  return { trace, result, first, length: rows.length, error: error === fault ? "same" : error?.message };
}
let traces = 0;
for (const [op, modes] of [
  ["set_all", ["aliases", "capture", "index", "read", "write", "short", "untyped", "wide"]],
  ["clear_completed", ["wide", "short", "splice"]],
]) for (const mode of modes) {
  traces++;
  const expected = live(legacy, op, mode);
  for (const api of [combined, singles]) assert.deepEqual(live(api, op, mode), expected, mode);
}

// Removal uses a third, writable capture. Its checked splice can commit
// before a getter for the removed row fails.
function removalCapture(api) {
  let reads = 0;
  const fault = {}, observed = [{ done: true }], replacement = [{ done: false }];
  replacement.splice = function(index, count) {
    assert.equal(this, replacement);
    Array.prototype.splice.call(this, index, count);
    return { get 0() { throw fault; } };
  };
  const model = { next_id: 1, filter: 0, get tasks() {
    return [[], observed, observed, replacement][reads++];
  } };
  assert.throws(() => api.clear_completed(model), error => error === fault);
  assert.equal(observed.length, 1);
  assert.equal(replacement.length, 0);
  assert.equal(reads, 4);
}
for (const api of [legacy, combined, singles]) {
  removalCapture(api);
  const row = { id: 1, title: "ok", done: false };
  const model = { tasks: [row], filter: 2, next_id: 2 };
  for (const bad of [null, Object.create(model), { ...model, filter: 3 }, { ...model, tasks: Array(1) },
    { ...model, tasks: [row, { ...row, title: "\ud800" }] }, { ...model, next_id: 2 ** 32 }]) {
    assert.throws(() => api.set_all(bad, 1), { name: "TypeError", message: "Invalid Rust value" });
    assert.throws(() => api.clear_completed(bad), { name: "TypeError", message: "Invalid Rust value" });
  }
  for (const bad of [1, null, new Boolean(false), { valueOf() { assert.fail("coercion"); } }])
    assert.throws(() => api.set_all(model, bad), { name: "TypeError", message: "Expected a Rust bool" });
  assert.equal(row.done, false);
}

traces++;

const mismatch = "bounded Vec traversal data flow mismatch";
for (const [label, change, refusal] of [
  ["index-identity", (a, b) => { a[24].Call.call.func.Regular.kind = b[24].Call.call.func.Regular.kind; },
    "mutable Vec traversal requires its exact standard Vec IndexMut and inherited Index"],
  ["equality", a => { a[34].Assign[1].BinaryOp[0] = "Eq"; }, mismatch],
  ["overflow", a => { a[37].Assign[1].BinaryOp[0].Add = "Wrap"; }, mismatch],
  ["remove-identity", (_, b, yes) => { yes[9].Call.call.func.Regular.kind = b[9].Call.call.func.Regular.kind; },
    "Vec::remove declaration identity or signature mismatch"],
  ["cleanup", (_, b, yes) => { yes[12].Drop.on_unwind.statements[0].kind = { StorageDead: 1 }; }, mismatch],
  ["wrong-model", (_, b, yes, fn) => {
    const receiver = fn.signature.inputs[0].Untagged.Ref[1].Untagged.Adt;
    receiver.id += 1;
  }, "mutable Vec traversal requires the original checked cursor and conditional field write"],
  ["private", (_, b, yes, fn) => { fn.item_meta.attr_info.public = false; },
    "conditional vector update requires a public mutable record root"],
]) {
  const doc = JSON.parse(input);
  const fn = name => llbcDecls(doc.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem?.Ident?.[0] === name);
  const loop = f => f.body.Structured.body.statements.find(s => s.kind.Loop).kind.Loop.statements.map(s => s.kind);
  const set = fn("set_all"), clear = loop(fn("clear_completed"));
  change(loop(set), clear, clear[28].Switch.branches[0].statements.map(s => s.kind), set);
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
for (const [label, extra] of [
  ["unknown", { allow_mutations: true }], ["callback", { callback_state: "other" }],
  ["imports", { imports: { other: ["./other.mjs", "other"] }, host_signatures: { other: [[], "unit"] } }],
]) emit(label, roots, {
  flags: external(json(label + "-bindings.json", { imports: {}, host_signatures: {}, ...extra })),
  refusal: "conditional vector update requires an empty host table without policies",
});
emit("claimed-callback", roots, {
  flags: external(json("claimed-bindings.json", { imports: {}, host_signatures: {}, callback_state: "set_all" })),
  refusal: "invalid callback identity",
});
writeFileSync(path("duplicate-bindings.json"), '{"imports":{"other":[]},"imports":{},"host_signatures":{}}');
emit("duplicate", roots, {
  flags: external(path("duplicate-bindings.json")),
  refusal: "conditional vector update requires an empty host table without policies",
});
console.log("Public collection roots passed", histories, "native histories,", traces, "live traces, strict TS, reproducibility and",
  refusals, "exact refusals. Outputs:", dir);
