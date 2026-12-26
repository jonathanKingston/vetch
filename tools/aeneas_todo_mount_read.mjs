// Retained mount storage-read proof and same-browser-boundary controls.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 8, 'usage: aeneas_todo_mount_read.mjs STAGE LEAN CHECKED LLBC CLOSEST_RECEIPT BINDINGS HOST_MJS SHARED_EMITTER');
const [stage, lean, checked, llbc, priorReceipt, table, host, sharedEmitter] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-mount-read-'));
console.log(out);
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const write = (name, data) => writeFileSync(join(out, name), data);

const prior = json(priorReceipt);
assert.equal(prior.revision, 'f6136d18cbf5a1727ae0b10483c952a8ac513189');
assert.equal(prior.complete, true);
const retained = dirname(priorReceipt);
const leanSource = join(checked, 'TodoDom.lean');
const fixture = join(root, 'tools/fixtures/AeneasTodoMountRead.lean');
const inputs = Object.fromEntries(Object.entries({
  llbc, leanSource, leanObject: join(checked, 'TodoDom.olean'), manifest: join(checked, 'input-manifest.json'),
  table, host, lean, sharedEmitter, exporter: join(stage, 'ExportAeneasScalar.olean'),
  platform: join(root, 'proof/BrowserPlatform.lean'), browserBoundary: join(root, 'proof/BrowserBoundary.lean'),
  core: join(retained, 'CoreHostCall.lean'),
}).map(([key, file]) => [key, sha(file)]));
for (const [key, digest] of Object.entries(inputs)) assert.equal(digest, prior.inputs[key], key);
assert.equal(sha(join(retained, 'generated-bindings.json')), prior.generated.table);
assert.equal(sha(join(retained, 'generated-dom-checked.mjs')), inputs.host);

const report = { complete: false, commands: [], inputs: { ...inputs, fixture: sha(fixture), priorReceipt: sha(priorReceipt) } };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, checked, stage, retained, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, command, argv) {
  const result = invoke(label, command, argv);
  requireProcessSuccess(result, label);
  return result.stdout;
}
const localLean = (label, file) => invoke(label, lean, [...kernel, join(out, file)]);
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();

const bindings = json(table);
const generated = json(join(retained, 'generated-bindings.json'));
const shape = '?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}';
assert.deepEqual(bindings.host_signatures.dom_read_json, [['text'], shape]);
assert.deepEqual(bindings.imports.dom_read_json, ['./dom-checked.mjs', 'dom_read_json']);
assert.deepEqual(generated.host_signatures.dom_read_json, bindings.host_signatures.dom_read_json);
assert.deepEqual(generated.imports.dom_read_json, bindings.imports.dom_read_json);
const source = json(llbc).translated;
const declarations = llbcDecls(source.fun_decls).filter(Boolean).filter(decl => decl.body?.Extern?.symbol === 'dom_read_json');
assert.equal(declarations.length, 1);
const [declaration] = declarations;
const qualified = item => llbcPath(item.item_meta.name).map(part => part.Ident[0]).join('::');
const adt = value => value.Untagged.Adt;
const nominal = id => llbcDecls(source.type_decls).find(decl => decl?.def_id === id);
assert.equal(qualified(declaration), 'todomvc::dom_read_json');
assert.deepEqual(declaration.body, { Extern: { symbol: 'dom_read_json', definition: 'Unlinked' } });
const [selector] = declaration.signature.inputs;
assert.deepEqual(selector.Untagged.Ref[0], { Var: { Free: 0 } });
assert.equal(adt(selector.Untagged.Ref[1]).builtin, 'Str');
assert.equal(selector.Untagged.Ref[2], 'Shared');
const optional = adt(declaration.signature.output);
const snapshot = nominal(adt(optional.generics.types[0]).id);
const snapshotFields = snapshot.kind.Struct;
const vector = adt(snapshotFields[2].ty);
const row = nominal(adt(vector.generics.types[0]).id);
const [id, completed, title] = row.kind.Struct;
assert.equal(qualified(nominal(optional.id)), 'core::option::Option');
assert.equal(qualified(snapshot), 'todomvc::todo::Snapshot');
assert.equal(qualified(nominal(vector.id)), 'alloc::vec::Vec');
assert.equal(qualified(row), 'todomvc::todo::SavedTask');
assert.equal(qualified(nominal(adt(title.ty).id)), 'alloc::string::String');
assert.deepEqual(snapshotFields.map(field => field.name), ['version', 'next_id', 'tasks']);
assert.deepEqual(row.kind.Struct.map(field => field.name), ['id', 'completed', 'title']);
const u32 = { Integer: { Unsigned: 'U32' } };
for (const field of [...snapshotFields.slice(0, 2), id]) assert.deepEqual(field.ty.Untagged.Scalar, u32);
assert.equal(completed.ty.Untagged.Scalar, 'Bool');
report.storage = { declaration: declaration.def_id, option: optional.id, snapshot: snapshot.def_id,
  vector: vector.id, row: row.def_id, title: adt(title.ty).id, import: bindings.imports.dom_read_json, shape };

write('mount-roots.json', JSON.stringify({ roots: ['mount'], exports: [{ name: 'mount', function: 0 }],
  boundary: 'checked_rust_scalars' }));
const forged = structuredClone(bindings);
forged.host_signatures.dom_read_json[1] = shape.replace('completed:bool', 'completed:u32');
write('forged-bindings.json', JSON.stringify(forged));
for (const [label, input, diagnostic] of [
  ['shared-authorized', table, 'scalar unit refused: private storage loop has an unchecked lifetime or effect'],
  ['shared-forged-schema', join(out, 'forged-bindings.json'), 'scalar unit refused: host schema disagrees with authorized capability: dom_read_json'],
]) {
  const result = invoke(label, sharedEmitter,
    ['llbc', llbc, 'mount-roots.json', label + '.mjs', '--host-bindings', input, '--wire-views']);
  requireLeanRejection(result, label, diagnostic);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr.trimEnd(), diagnostic);
  assert(!existsSync(join(out, label + '.mjs')));
}

const legacyRevision = 'e43541acb57b86c90672630ad032f9c19f300846';
write('legacy-storage-checks.mjs', run('legacy-storage-checks', 'git',
  ['-C', root, 'show', legacyRevision + ':tools/dom_storage_boundary_checks.mjs']));
const { checkDomStorageBoundary } = await import(pathToFileURL(join(out, 'legacy-storage-checks.mjs')));
const browserHost = await import(pathToFileURL(host));
checkDomStorageBoundary(browserHost);
const saved = { version: 1, next_id: 3,
  tasks: [{ id: 1, completed: true, title: 'first' }, { id: 2, completed: false, title: 'second\u0000🦀' }] };
const previousStorage = Object.getOwnPropertyDescriptor(globalThis, 'localStorage');
const parse = JSON.parse;
const keys = [];
try {
  globalThis.localStorage = { getItem(key) { keys.push(key); return 'observed browser JSON'; } };
  JSON.parse = () => saved;
  const value = browserHost.dom_read_json('todos-rust-llbc').value;
  assert.equal(value, saved);
  assert.equal(value.tasks, saved.tasks);
  assert.equal(value.tasks[0], saved.tasks[0]);
  assert.equal(value.tasks[1], saved.tasks[1]);
  const replacement = [];
  let tasks = saved.tasks;
  Object.defineProperty(saved, 'tasks', { get: () => tasks });
  const observed = browserHost.dom_read_json('todos-rust-llbc').value;
  tasks = replacement;
  assert.equal(observed, saved);
  assert.equal(observed.tasks, replacement, 'the checked boundary does not freeze later observations');
  assert.deepEqual(keys, ['todos-rust-llbc', 'todos-rust-llbc']);
} finally {
  JSON.parse = parse;
  if (previousStorage) Object.defineProperty(globalThis, 'localStorage', previousStorage);
  else delete globalThis.localStorage;
}
report.legacy = { revision: legacyRevision, source: sha(join(out, 'legacy-storage-checks.mjs')),
  snapshotAndTaskIdentity: true, laterObservationsRemainLive: true, observedKeys: keys };

write('AeneasTodoMountRead.lean', read(fixture));
const proof = localLean('mount-read-conditional', 'AeneasTodoMountRead.lean');
requireLeanSuccess(proof, 'mount read conditional certificate', 'Checked the original mount storage read and exact key bytes');
for (const claim of ['read_json_binding', 'mount_key_bytes', 'task_fields', 'snapshot_fields_and_order',
  'null_is_none', 'invalid_payload_is_none', 'checked_snapshot_keeps_payload', 'overwide_snapshot_refuses',
  'mount_prefix', 'mount_read_refines', 'outward_exception_keeps_identity_and_state',
  'mount_read_failure_skips_restore_and_route', 'mount_restore_failure_skips_route',
  'restore_version_guard', 'restore_next_id_guard', 'restore_empty_collection'])
  assert.match(proof.stdout, new RegExp("^'AeneasTodoMountRead." + claim + "' ", 'm'));

const forgedKey = read(fixture).replace(/private def key : Str :=[\s\S]*?(?=\ntheorem mount_key_bytes)/,
  text => text.replaceAll('todos-rust-llbc', 'todos-fake-llbc'));
assert.notEqual(forgedKey, read(fixture));
write('ForgedMountKey.lean', forgedKey);
const rejection = requireLeanRejection(localLean('substituted-key-proof', 'ForgedMountKey.lean'), 'substituted mount storage key');
assert.match(rejection, /error:[\s\S]*(definitional equality|unsolved goals)[\s\S]*dom_read_json/);

const target = source.target_information[0];
assert.equal(source.target_information.length, 1);
assert.equal(target.value.target_pointer_size, 8);
write('source-target.json', JSON.stringify({ version: 1, module_name: 'TodoDom', target_key: target.key, pointer_bytes: 8,
  lean_pointer_bits: 64, llbc_sha256: inputs.llbc, llbc_bytes: statSync(llbc).size,
  lean_sha256: inputs.leanSource, lean_bytes: statSync(leanSource).size }));
const combined = ['--borrowed-text', '--vector-append', '--private-product-results'];
const optionalModes = ['--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32', '--private-optional-record'];
const vectorModes = ['--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
  '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
for (const [label, rootName, mode, expected] of [
  ['mount', 'mount', [...combined, ...optionalModes], 'private optional record requires a flat scalar nominal record'],
  ['storage', 'dom_read_json', [...combined, ...optionalModes], 'source has no unfolding theorem: TodoMvcModel.dom_read_json'],
  ['restore', 'todo.restore', ['--source-target64', 'source-target.json', llbc, leanSource, ...combined, ...vectorModes],
    'source has no unfolding theorem: TodoMvcModel.alloc.string.String.as_str'],
]) {
  const file = label + '-probe.lean';
  const options = ['TodoDom', 'TodoMvcModel.' + rootName, label + '.json', label + '.lean', label + '.json', '--closed-calls', ...mode];
  write(file, ['import TodoDom', 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let env ← getEnv', '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', ''].join('\n'));
  const result = localLean('actual-' + label + '-refusal', file);
  assert.equal(requireLeanRejection(result, label).trimEnd(), join(out, file) + ':4:0: error: ' + expected);
  assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
}
report.complete = true;
save();
console.log('Conditional mount storage-read proof, legacy storage controls and unchanged source refusals passed.');
