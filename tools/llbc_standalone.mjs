// Fresh, ordinary standalone Charon inputs only. The browser has distinct capabilities.
import { llbcDecls } from './llbc.mjs';
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [compiler, input, legacyPath, native, tsc, mode, compared, ...extra] = process.argv.slice(2);
assert.equal(extra.length, 0);
assert(mode === "--compare" ? compared : !compared && (mode === undefined || mode === "--saved"));
const pinned = mode === "--saved";
assert(tsc, "usage: node tools/llbc_standalone.mjs EMITTER LLBC LEGACY_MJS NATIVE TSC [--saved | --compare MODULE.mjs]");
const dir = mkdtempSync(join(tmpdir(), "llbc-standalone-"));
const file = name => join(dir, name);
function json(name, value) {
  const path = file(name);
  writeFileSync(path, JSON.stringify(value), { flag: "wx" });
  return path;
}
const policy = json("empty.json", { imports: {}, host_signatures: {} });
const external = ["--host-bindings", policy, "--wire-views", "--external-views"];
const source = readFileSync(input);
const reference = resolve(legacyPath);
const legacy = await import(pathToFileURL(reference));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
let refusals = 0;
function emit(label, roots, { flags = external, llbc = input, refusal, names = roots } = {}) {
  const manifest = json(label + ".json", { roots, boundary: "checked_rust_scalars",
    exports: names.map((name, i) => ({ name, function: i })) });
  const js = file(label + ".mjs"), types = file(label + ".d.mts");
  const result = spawnSync(compiler, ["llbc", llbc, manifest, js, ...flags],
    { encoding: "utf8", timeout: 60000 });
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  assert.equal(result.status, refusal ? 1 : 0, label + " " + result.stderr);
  assert.equal(result.stdout, "");
  assert.equal(result.stderr, refusal ? "scalar unit refused: " + refusal + "\n" : "", label);
  if (refusal) {
    assert(!existsSync(js) && !existsSync(types));
    refusals++;
    return;
  }
  assert.doesNotMatch(readFileSync(js, "utf8"), /\bimport\b/);
  return { js, types };
}

const model = ["new_model", "dispatch", "edit", "set_all", "clear_completed", "view", "snapshot", "restore"];
const hasJson = llbcDecls(JSON.parse(source).translated.fun_decls).some(fn =>
  fn?.item_meta.is_local && fn.item_meta.attr_info.public && fn.item_meta.name.Untagged.elem?.Ident?.[0] === "encode");
const roots = hasJson ? [...model, "encode", "decode"] : model;
assert.deepEqual(Object.keys(legacy).sort(), [...roots].sort());

function checkBytes(label, names, expected) {
  const output = emit(label, names), repeat = emit(label + "-repeat", names);
  const bytes = ["js", "types"].map(part => {
    const data = readFileSync(output[part]);
    assert.deepEqual(data, readFileSync(repeat[part]));
    return sha(data);
  });
  if (pinned) assert.deepEqual(bytes, expected, label + " changed bytes");
  return output;
}
if (pinned) {
  assert.equal(sha(readFileSync("src/todo.rs")),
    "2d19979a4006aa0f070fd0b2521515ab1b3c6706b1bb365819f5a4d7123752ab");
  if (hasJson) {
    assert.equal(sha(readFileSync("tools/todo_json_fixture.rs")),
      "8f32f5c5a399f237d3d126127d067909a36f462ff7f147218ba3370f140ad8fa");
    assert.equal(sha(readFileSync("browser-rust/todomvc/src/json.rs")),
      "cbfb2a8be02c762c45e1992a5f6b2479c7233d922508f6648a128ba55434beab");
  }
  assert.equal(sha(source), hasJson
    ? "29203111a4ea95c2b7cf5242d2e592fde92f92b9faf00208294813440f2688ab"
    : "a83d49685bd20ddb567337e292b2cfb7463cef5b099d83d4f4536c9e203b173f");
}
const eight = checkBytes(hasJson ? "model" : "live", model, [
  "e734d8e4118088b7c1aed29207de01d1ab867a8b4c8aa90879f13407de7fe59a",
  "32b9db5a1f78a42b07319dde89d234d07cd93c22d20d3b9e971aa53382626246",
]);
const candidate = hasJson ? checkBytes("live", roots, [
  "c14bd5558ad829be9ce4e092e79d121edbecc36ee23ebfdae099fe6b273587d2",
  "0c1bc4daeb3d6a3cfea568f181108f709b83e36cfacbaa94237b300c25179446",
]) : eight;
// The flagless command selects this same standalone external route once the
// scalar admission refuses the public mutable roots.
function samePlain(label, names, expected) {
  const plain = emit(label, names, { flags: [] });
  assert.deepEqual(readFileSync(plain.js), readFileSync(expected.js), label);
  assert.deepEqual(readFileSync(plain.types), readFileSync(expected.types), label);
}
samePlain("ordinary", model, eight);
if (hasJson) samePlain("ordinary-json", roots, candidate);
if (compared) {
  assert(compared.endsWith(".mjs"));
  assert.deepEqual(readFileSync(candidate.js), readFileSync(compared));
  assert.deepEqual(readFileSync(candidate.types), readFileSync(compared.slice(0, -4) + ".d.mts"));
}
const api = await import(pathToFileURL(candidate.js));
assert.deepEqual(Object.keys(api).sort(), [...roots].sort());
const single = await import(pathToFileURL(emit("renamed", ["edit"], { names: ["replace"] }).js));
const consumer = ['type Check<A, B extends A> = B;'];
for (const root of roots) {
  const before = 'typeof import(' + JSON.stringify(reference) + ').' + root;
  const after = 'typeof import("./live.mjs").' + root;
  consumer.push('type A' + root + ' = Check<' + before + ', ' + after + '>;',
    'type B' + root + ' = Check<' + after + ', ' + before + '>;');
}
consumer.push('import { edit, new_model } from "./live.mjs";',
  '// @ts-expect-error numeric text', 'edit(new_model(), 1, 42);',
  '// @ts-expect-error boxed input', 'edit(new_model(), 1, new String("x"));');
if (hasJson) consumer.push('import { encode, decode } from "./live.mjs";',
  '// @ts-expect-error boxed text', 'decode(new String("x"));',
  '// @ts-expect-error wrong row shape', 'encode(new_model());',
  '// @ts-expect-error nullable result', 'decode("").value;');
writeFileSync(file("consumer.mts"), consumer.join("\n"));
execFileSync(tsc, ["--strict", "--noEmit", "--target", "ES2022", "--module", "NodeNext",
  file("consumer.mts")], { stdio: "inherit" });

// Distinct mutable rows must survive, even with duplicate object identities.
for (const filter of [0, 1, 2]) {
  for (const done of [true, false]) {
    const row = { id: 7, done, title: "原🦀" };
    const model = { tasks: [row, row], next_id: 8, filter };
    const view = api.view(model), saved = api.snapshot(model);
    assert.deepEqual(view, legacy.view(model));
    assert.deepEqual(saved, legacy.snapshot(model));
    assert.notEqual(saved.tasks[0], saved.tasks[1]);
    assert.notEqual(saved.tasks[0], row);
    if (view.rows.length) {
      assert.notEqual(view.rows[0], view.rows[1]);
      assert.notEqual(view.rows[0], row);
    }
    const retained = structuredClone([view, saved]);
    api.edit(model, 7, "next");
    api.set_all(model, true);
    api.clear_completed(model);
    assert.deepEqual([view, saved], retained);
  }
}
function observe(read, failure) {
  let captures = 0, reads = 0, error;
  const trace = [], fault = {};
  const row = {
    get id() { trace.push("id"); return 1; },
    get done() { trace.push("done"); return reads++ === 0; },
    get title() { trace.push("title"); if (failure) throw fault; return "x"; },
  };
  const model = {
    get tasks() { trace.push("tasks"); return ++captures === 1 ? [] : [row]; },
    get filter() { trace.push("filter"); return 1; },
    get next_id() { trace.push("next"); return 2; },
  };
  let result;
  try { result = read(model); } catch (caught) { error = caught; }
  assert.equal(error, failure ? fault : undefined);
  return { trace, result };
}
for (const root of ["view", "snapshot"]) {
  for (const failure of [false, true])
    assert.deepEqual(observe(api[root], failure), observe(legacy[root], failure));
  // A different, malformed value may be observed after the entry guard.
  // Never publish an opaque getter result as an owned Rust String.
  let reads = 0;
  assert.throws(() => api[root]({ next_id: 1, filter: 0, get tasks() {
    return reads++ === 0 ? [] : [{ id: 1, done: false, title: {} }];
  } }), TypeError);
}

function replayRestore(restore, mode, writer = false) {
  const trace = [], fault = {};
  let captures = 0, result, error;
  const watch = value => new Proxy(value, { get(object, key) {
    trace.push(key);
    return object[key];
  } });
  const first = watch({ id: 1, completed: true, title: "  🦀  " });
  const later = watch({ id: mode === "duplicate" ? 1 : 2, completed: false,
    get title() { if (mode === "late" && captures > 1) throw fault; return "👾"; } });
  const data = watch({ version: mode === "old" ? 0 : 1, next_id: 3, get tasks() {
    if (++captures === 3 && mode === "short") return watch([]);
    return watch([first, later]);
  } });
  try { result = restore(data); } catch (caught) { error = caught; }
  if (mode === "late") assert.equal(error, fault);
  else if (mode === "short") assert.equal(error?.message, "Rust panic");
  else assert.equal(error, undefined);
  first.title = "changed";
  if (mode === "ok" && !writer) assert.equal(result.tasks[0].title, "🦀");
  return { result, trace };
}
for (const mode of ["ok", "old", "duplicate", "short", "late"])
  assert.deepEqual(replayRestore(api.restore, mode), replayRestore(legacy.restore, mode));

for (const program of ["tools/todo.mjs", "tools/todo_sequences.mjs"])
  execFileSync(process.execPath, [program, native, candidate.js], { stdio: "inherit" });

// At entry each u32 bound is a separate read. Never rely on the first
// typeof/integer result to compare an object returned by a later getter.
const noCoercion = {
  valueOf() { assert.fail("coercion"); },
  toString() { assert.fail("coercion"); },
};
for (const root of ["edit", "dispatch", "snapshot", "view", "restore", ...(hasJson ? ["encode"] : [])]) {
  for (const badRead of [1, 2, 3]) {
    let reads = 0;
    const input = { version: 1, tasks: [], filter: 0,
      get next_id() { return ++reads === badRead ? noCoercion : 2; } };
    assert.throws(() => api[root](input), { name: "TypeError", message: "Invalid Rust value" });
    assert.equal(reads, badRead);
  }
}
// A checked entry does not certify a different vector observed later.
for (const read of hasJson ? [api.restore, api.encode] : [api.restore]) {
  for (const field of ["next_id", "id", "completed", "title", "tasks"]) {
    let captures = 0, next = 0;
    const row = { id: 1, title: "x", completed: true, [field]: noCoercion };
    const input = { version: 1,
      get next_id() { return ++next === 4 && field === "next_id" ? noCoercion : 2; },
      get tasks() { return captures++ === 0 ? [] : field === "tasks" ? noCoercion : [row]; } };
    assert.throws(() => read(input), field === "id" || field === "next_id" ? RangeError : TypeError);
  }
}

// Integrated storage histories always go through the ten public exports.
// Duplicate rows, U+0000, escaped newlines and astral scalars must survive
// byte-for-byte encoding. Restore revalidates order and metadata separately.
if (hasJson) {
  execFileSync(process.execPath, ["tools/todo_json.mjs", candidate.js], { stdio: "inherit" });
  const invalid = { name: "TypeError", message: "Invalid Rust value" };
  const trap = { valueOf() { assert.fail("coercion"); }, toString() { assert.fail("coercion"); } };
  for (const impl of [api, legacy]) {
    for (const value of [null, "\udc00", "\ud800", 1, new String("{}"), trap])
      assert.throws(() => impl.decode(value), invalid);
    const row = { id: 1, completed: false, title: "a" };
    for (const value of [[], null, { version: 1, next_id: 1, tasks: Array(2) },
      { version: trap, next_id: 2, tasks: [] },
      ...[{ title: "\ud800" }, { title: trap }, { id: -1 }, { completed: 1 }]
        .map(bad => ({ version: 1, next_id: 2, tasks: [{ ...row, ...bad }] }))]) {
      assert.throws(() => impl.encode(value), invalid);
      assert.throws(() => impl.restore(value), invalid);
    }
  }
  for (const mode of ["ok", "old", "duplicate", "short", "late"])
    assert.deepEqual(replayRestore(api.encode, mode, true), replayRestore(legacy.encode, mode, true));
  let state = api.new_model();
  for (const value of ["🦀", "a\0b", " \u0085c\u2028d ", "e\u0301", "x\n\"\\y", "界".repeat(201)]) {
    api.dispatch(state, 0, 0, value);
    api.dispatch(state, 1, 1, "");
    const saved = api.snapshot(state), text = api.encode(saved);
    assert.equal(text, JSON.stringify(saved));
    assert.equal(text, legacy.encode(saved));
    for (let i = 0; i < text.length; i++) {
      const prefix = text.slice(0, i);
      if (!/[\ud800-\udbff]$/.test(prefix)) assert.equal(api.decode(prefix), null);
    }
    const first = api.decode(text), second = api.decode(text);
    assert.deepEqual(first, legacy.decode(text));
    state = api.restore(first.value);
    assert.deepEqual(state, legacy.restore(saved));
    first.value.tasks[0].title = "changed";
    assert.deepEqual(second.value, saved);
    api.edit(state, 1, value);
    assert.deepEqual(api.decode(text), second);
  }
  const duplicate = { id: 1, completed: false, title: "x" };
  const bad = { version: 1, next_id: 3, tasks: [duplicate, duplicate] };
  const read = api.decode(api.encode(bad)).value;
  assert.deepEqual(read, bad);
  assert.notEqual(read.tasks[0], read.tasks[1]);
  assert.deepEqual(api.restore(read), api.new_model());
}

function actionTrace(dispatch, mode) {
  let next = 1, reads = 0, captures = 0, flag = false, selected = 0;
  const log = [], fault = {}, tasks = [];
  let error, result;
  const row = { get id() { log.push("id"); return 1; },
    get done() { log.push("get"); return false; } };
  const target = { set done(v) { log.push("set"); flag = v; throw fault; } };
  const model = {
    get tasks() {
      log.push("capture");
      if (mode === "toggle") return ++captures === 1 ? [] : [captures === 5 ? target : row];
      return tasks;
    },
    get next_id() {
      log.push("next");
      if (++reads === 6 && mode === "overflow") return 0xffffffff;
      return next;
    },
    set next_id(value) { log.push("write"); next = value; throw fault; },
    get filter() { log.push("filter"); return 0; },
    set filter(value) { log.push("select"); selected = value; throw fault; },
  };
  const action = { toggle: 1, filter: 3, unknown: 0xffffffff }[mode] ?? 0;
  try { result = dispatch(model, action, 1, " 🦀 "); } catch (e) { error = e; }
  if (mode === "overflow") assert.equal(error?.message, "Rust panic");
  else if (mode === "unknown") assert.equal(result, false);
  else assert.equal(error, fault);
  if (action === 0) assert.equal(tasks.length, 1);
  if (mode === "toggle") assert(flag);
  if (mode === "filter") assert.equal(selected, 1);
  return { result, tasks, log, flag, selected, next };
}
for (const mode of ["toggle", "overflow", "write", "filter", "unknown"])
  assert.deepEqual(actionTrace(api.dispatch, mode), actionTrace(legacy.dispatch, mode));
for (const dispatch of [legacy.dispatch, api.dispatch]) {
  const trap = { valueOf() { assert.fail("coercion"); }, toString() { assert.fail("coercion"); } };
  for (const args of [[trap, 1, ""], [0, trap, ""], [0, 1, trap], [99, 0, "\ud800"]]) {
    const model = api.new_model();
    assert.throws(() => dispatch(model, ...args), args[0] === trap || args[1] === trap ? RangeError : TypeError);
    assert.equal(model.tasks.length, 0);
  }
}

const edit = [legacy.edit, api.edit, single.replace];
let histories = 0;
for (const value of [" \u0085", "\ufeff", " é🦀\u2003", "nul\0e\u0301", "界".repeat(201)]) {
  for (const id of [0, 1, 2, 3, 0xffffffff]) {
    const actions = [[0, 0, "a"], [0, 0, "b"], [5, id, value], [5, 1, "  "], [5, 2, " z "]];
    const oracle = execFileSync(native, [], {
      input: actions.map(a => a.join("\t") + "\n").join(""), encoding: "utf8",
    });
    for (const replace of edit) {
      const model = api.new_model(), alias = model.tasks;
      let output = "";
      for (const [code, id, text] of actions) {
        const before = [...alias];
        const changed = code === 0 ? !!alias.push({ id: model.next_id++, done: false, title: text })
          : replace(model, id, text);
        assert.equal(model.tasks, alias);
        if (code === 5) for (const row of alias) assert(before.includes(row));
        output += [changed, alias.length, alias.length, 0].join(" ") + "\n";
        for (const row of alias)
          output += [row.id, row.done, Buffer.from(row.title).toString("hex")].join(" ") + "\n";
      }
      assert.equal(output, oracle);
    }
    histories++;
  }
}

function trace(replace, mode) {
  const log = [], error = {};
  let count = 0, title = "old", result, fault;
  const row = {
    get id() {
      log.push("read");
      if (mode === "read") throw error;
      return mode === "raw" ? "1" : 1;
    },
    get title() { assert.fail("old title must not be read"); },
    set title(text) {
      log.push("write");
      title = text;
      if (mode === "write") throw error;
    },
  };
  const array = [row, row];
  const replacement = [{ id: 2 }];
  replacement.splice = function (i, n) {
    log.push("splice");
    assert.equal(this, replacement);
    Array.prototype.splice.call(this, i, n);
    return { get 0() { throw error; } };
  };
  const model = { next_id: 2, filter: 1, get tasks() {
    log.push(++count);
    if (count === 1) return [];
    if (count === 3 && mode === "capture") throw error;
    if (count === 3 && mode === "short") return [];
    if (count === 4 && mode === "remove") return replacement;
    return new Proxy(array, { get(a, k) { log.push(k); return a[k]; } });
  } };
  try { result = replace(model, 1, mode === "remove" ? " " : " x "); }
  catch (e) { fault = e; }
  if (["read", "capture", "write", "remove"].includes(mode)) assert.equal(fault, error);
  else if (mode === "short") assert.equal(fault?.message, "Rust panic");
  else assert.equal(fault, undefined);
  if (mode === "write" || mode === "alias") assert.equal(title, "x");
  if (mode === "remove") assert.equal(replacement.length, 0);
  return { result, title, log, remaining: replacement.length };
}
for (const mode of ["read", "write", "alias", "raw", "short", "capture", "remove"])
  for (const replace of edit.slice(1)) assert.deepEqual(trace(replace, mode), trace(edit[0], mode));
for (const replace of edit) {
  const trap = { valueOf() { assert.fail("coercion"); }, toString() { assert.fail("coercion"); } };
  const invalid = { name: "TypeError", message: "Invalid Rust value" };
  const row = { id: 1, title: "old", done: false };
  const m = { tasks: [row], filter: 0, next_id: 2 };
  for (const text of [null, "\udc00", "\ud800", 1, new String("x"), trap])
    assert.throws(() => replace(m, 1, text), invalid);
  for (const bad of [null, Object.create(m), { ...m, tasks: Array(1) }, { ...m, filter: 3 },
    { ...m, tasks: [{ ...row, title: "\ud800" }] }])
    assert.throws(() => replace(bad, trap, trap), invalid);
  for (const id of [-1, 0.1, 2 ** 32, NaN, 1n, "1", trap])
    assert.throws(() => replace(m, id, trap), { name: "RangeError", message: "Expected a Rust u32" });
  assert.equal(row.title, "old");
}

emit("unprivileged", ["edit"], { flags: external.slice(0, -1), refusal: "unsupported storage-plan builtin" });
samePlain("plain-edit", ["edit"], emit("external-edit", ["edit"]));
const imported = json("imported.json", {
  imports: { other: ["./other.mjs", "other"] }, host_signatures: { other: [[], "unit"] },
});
for (const root of roots.filter(name => !["new_model", "set_all", "clear_completed"].includes(name))) {
  emit("imported-" + root, [root], {
    flags: ["--host-bindings", imported, "--wire-views", "--external-views"],
    refusal: "conditional vector update requires an empty host table without policies",
  });
}
const flow = "editing requires its original closed call, branch and store schedule";
for (const [label, mutate, refusal] of [
  ["equality", loop => { loop[34].Assign[1].BinaryOp[0] = "Ne"; }, flow],
  ["cursor", (_, yes, no) => { no[3].Assign[1].BinaryOp[0].Add = "Wrap"; }, flow],
  ["alias", loop => { loop[27].Assign[1].Ref.kind = "Shared"; }, "projected mutable call requires its original closed reservation and String preparation"],
  ["destination", (_, yes) => { yes[8].Assign[0].kind.Projection[1].Field[1] = 0; }, flow],
  ["private", (_, yes, no, fn) => { fn.item_meta.attr_info.public = false; },
    "conditional vector update requires a public mutable record root"],
]) {
  const doc = JSON.parse(source);
  const fn = llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === "edit");
  const kinds = b => b.statements.map(s => s.kind);
  const loop = kinds(kinds(kinds(fn.body.Structured.body)[12].Switch.branches[1])[5].Loop);
  mutate(loop, ...loop[35].Switch.branches.map(kinds), fn);
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
const dispatchFlow = "text dispatch requires exact selector, argument, write and cleanup order";
for (const [label, mutate, refusal] of [
  ["code", x => { x[3].Assign[1].Use[0].Copy[0].kind.Local = 3; }, dispatchFlow],
  ["duplicate", x => { x[10].Switch.data.branches[0][1] = 1; }, dispatchFlow],
  ["inner-tag", (x, arms) => { arms[3][2].Assign[1].Use[0].Copy[0].kind.Local = 2; }, dispatchFlow],
  ["callee", (x, arms) => { arms[1][4].Call.call.func = arms[0][4].Call.call.func; }, flow],
  ["bad-conversion", x => { x[4].Call.call.func.Regular.kind.Fun =
    x[10].Switch.branches[3].statements[3].kind.Call.call.func.Regular.kind.Fun; },
    "dispatch prefix requires the exact pure u32 TryFrom conversion"],
]) {
  const doc = JSON.parse(source);
  const d = llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === "dispatch");
  const kinds = b => b.statements.map(s => s.kind);
  const steps = kinds(d.body.Structured.body);
  mutate(steps, steps[10].Switch.branches.map(kinds));
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
function refuseSource(label, name, mutate, refusal) {
  const doc = JSON.parse(source);
  const fn = llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === name);
  mutate(fn.body.Structured.body.statements.map(s => s.kind), fn);
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
refuseSource("restore-copy", "restore", x => { x[4].Assign[1].Use[1] = "No"; },
  "owned traversal requires a closed readonly receiver");
refuseSource("restore-trait", "restore", x => { x[4].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id++; },
  "owned traversal requires a closed readonly receiver");
refuseSource("restore-dead", "restore", x => { x[3].StorageLive = 1; },
  "wire use requires a live owner or shared loan");
if (hasJson) {
  refuseSource("writer-order", "encode", x => {
    const drops = x[19].Call.on_unwind.statements;
    [drops[0], drops[1]] = [drops[1], drops[0]];
  }, 'string expression requires exact ordered conditional cleanup (call destination {"Local":8})');
  refuseSource("writer-mut", "encode", x => { x[17].Assign[1].Ref.kind = "Mut"; },
    "String::as_str requires an immutable String borrow");
  refuseSource("reader-loan", "decode", x => { x[4].Assign[1].Ref.kind = "Mut"; },
    "string reborrow does not preserve its input type");
  refuseSource("reader-private", "decode", (_, fn) => { fn.item_meta.attr_info.public = false; },
    "borrowed decoder requires a public local declaration");
  refuseSource("reader-abi", "decode", (_, fn) => { fn.signature.abi = "C"; },
    "closed text callee requires exact readonly regions and an owned result");
}
console.log({ histories, refusals, source: sha(source), js: sha(readFileSync(candidate.js)),
  declarations: sha(readFileSync(candidate.types)), dir });
