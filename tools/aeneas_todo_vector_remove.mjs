// Check pinned Vec::remove extraction and the retained source premises.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 10, 'usage: aeneas_todo_vector_remove.mjs STAGE LEAN CHECKED LLBC TARGET VIEW_RECEIPT LLBC_UNMOUNT_RECEIPT BUNDLE RUSTC AENEAS_SOURCE');
const [stage, lean, checked, llbc, target, viewReceipt, llbcReceipt, bundle, rustc, aeneasSource] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-vector-remove-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const write = (file, data) => writeFileSync(join(out, file), data);

const previous = json(viewReceipt);
assert.equal(previous.complete, true);
assert.equal(previous.revision, '4a09036149603e0d186b724aaefeb0d588fca913');
const leanSource = join(checked, 'TodoDom.lean');
const inputs = Object.fromEntries(Object.entries({
  llbc, target, lean, leanSource, leanObject: join(checked, 'TodoDom.olean'), exporter: join(stage, 'ExportAeneasScalar.olean'),
}).map(([key, path]) => [key, sha(path)]));
for (const [key, digest] of Object.entries(inputs)) assert.equal(digest, previous.inputs[key], key);
const shared = json(llbcReceipt);
assert.equal(shared.head, '27aceec4ee766e97c0d8310df2e6cc48f4c2d140');
assert.equal(shared.inputs.find(input => input.path === llbc).sha256, inputs.llbc);
assert.equal(shared.exactRebuild, true);
assert.equal(shared.browser.onlySwitchedExport, 'unmount');
assert.equal(shared.browser.observationBytesEqual, true);
for (const item of shared.actualOutputs) assert.equal(sha(item.path), item.sha256);

const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
const nativeSource = join(root, 'tools/fixtures/aeneas-vector-remove.rs');
const fixture = join(root, 'tools/fixtures/AeneasTodoVectorRemove.lean');
const report = { complete: false, commands: [], inputs: { ...inputs, source: sha(nativeSource), fixture: sha(fixture),
  charon: sha(charon), aeneas: sha(aeneas), rustc: sha(rustc), previous: sha(viewReceipt), llbcReceipt: sha(llbcReceipt) },
  existingLlbcUnmount: { revision: shared.head, outputs: shared.actualOutputs, browserParity: shared.browser.observationBytesEqual } };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, checked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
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
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const charonPin = 'bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9';
const aeneasPin = '6aaefc2be07fd1dc53a4074c383c29b33ff369fb';
assert.equal(run('charon-version', charon, ['version']).trim(), '0.1.343 (' + charonPin + ')');
assert.equal(run('aeneas-version', aeneas, ['-version']).trim(), 'aeneas nightly-2026.12.21-6aaefc2');
assert.match(run('rust-version', rustc, ['-Vv']), /commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651/);
const sysroot = run('sysroot', rustc, ['--print', 'sysroot']).trim();
const vecSource = join(sysroot, 'lib/rustlib/src/rust/library/alloc/src/vec/mod.rs');
assert.match(read(vecSource), /pub fn remove\(&mut self, index: usize\) -> T[\s\S]{0,450}match self\.try_remove\(index\)/);
assert.match(read(vecSource), /pub fn try_remove\(&mut self, index: usize\)[\s\S]{0,1000}if index >= len[\s\S]{0,1000}ptr::read\(ptr\)[\s\S]{0,500}ptr::copy\(ptr\.add\(1\), ptr, len - index - 1\)[\s\S]{0,250}self\.set_len\(len - 1\)/);
const builtins = run('aeneas-builtins', 'git', ['-C', aeneasSource, 'show', aeneasPin + ':src/extract/ExtractBuiltinLean.ml']);
assert.match(builtins, /alloc\.vec\.Vec\.insert/);
assert.doesNotMatch(builtins, /alloc\.vec\.Vec\.(?:try_)?remove/);
report.pins = { charon: charonPin, aeneas: aeneasPin, rustVec: sha(vecSource) };

run('native-build', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', nativeSource, '-o', join(out, 'native-remove')]);
assert.match(run('native', join(out, 'native-remove'), []), /3 passed; 0 failed/);

const removePattern = '--include=alloc::vec::_::remove';
const tryPattern = '--include=alloc::vec::_::try_remove';
const programs = [
  ['RemoveFresh', 'remove_fresh', [], []],
  ['RemoveWrapper', 'remove_wrapper', [removePattern], [/Can't copy a mutable borrow/, /alloc\/src\/vec\/mod\.rs', lines 2362:4-2362:59/]],
  ['RemoveTry', 'remove_try', [removePattern, tryPattern], [/Could not translate the body of function 'alloc::vec::\{alloc::vec::Vec<T>\}::try_remove/,
    /alloc\/src\/vec\/mod\.rs', lines 3166:18-3166:26/, /Can't copy a mutable borrow/]],
];
report.extraction = {};
for (const [module, crate, includes, refusals] of programs) {
  const artifact = join(out, module + '.llbc');
  run('charon-' + module, charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    ...includes, '--dest-file=' + artifact, '--', '--crate-name=' + crate, '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', nativeSource]);
  const output = join(out, module + '.lean');
  const result = invoke('aeneas-' + module, aeneas, ['-backend', 'lean', artifact, '-dest', out, '-namespace', 'RemoveSource']);
  if (!refusals.length) requireProcessSuccess(result, module);
  else {
    assert.equal(result.error, undefined);
    assert.equal(result.signal, null);
    assert.equal(result.status, 1);
    for (const reason of refusals) assert.match(result.stdout + result.stderr, reason);
    assert.match(read(output), /def alloc\.vec\.Vec\.remove[\s\S]{0,350}\bsorry\b/);
  }
  report.extraction[module] = { llbc: sha(artifact), lean: sha(output), status: result.status };
}

const decls = source => llbcDecls(source.translated.fun_decls).filter(Boolean);
const idents = fn => llbcPath(fn.item_meta.name).flatMap(e => e.Ident ? [e.Ident[0]] : []);
const find = (source, name) => decls(source).find(fn => idents(fn).join('::') === name);
function method(source, name) {
  const item = find(source, 'alloc::vec::' + name);
  const [borrow, index] = item.signature.inputs;
  const [region, owner, mutability] = borrow.Untagged.Ref;
  assert.equal(mutability, 'Mut');
  assert.deepEqual(region, { Var: { Free: 0 } });
  assert.equal(item.item_meta.is_local, false);
  assert.equal(item.item_meta.is_extern, false);
  assert.deepEqual(item.src.InherentImpl.self_ty, owner);
  assert.deepEqual(index.Untagged.Scalar, { Integer: { Unsigned: 'Usize' } });
  return item;
}
const original = json(llbc);
const fresh = json(join(out, 'RemoveFresh.llbc'));
const wrapper = json(join(out, 'RemoveWrapper.llbc'));
const body = json(join(out, 'RemoveTry.llbc'));
for (const checkedSource of [original, fresh, wrapper, body]) assert.equal(checkedSource.has_errors, false);
const remove = method(original, 'remove');
assert.equal(remove.body, 'Opaque');
assert.equal(method(fresh, 'remove').body, 'Opaque');
assert(method(wrapper, 'remove').body.Structured);
assert.equal(method(wrapper, 'try_remove').body, 'Opaque');
assert(method(body, 'try_remove').body.Structured);
function calls(root, callee) {
  const matching = [];
  function walk(node) {
    if (!node || typeof node !== 'object') return;
    if (node.Call?.call.func.Regular?.kind.Fun === callee) matching.push(node.Call);
    for (const child of Object.values(node)) walk(child);
  }
  walk(root.body.Structured);
  return matching;
}
const unmount = find(original, 'todomvc::unmount');
const clear = find(original, 'todomvc::todo::clear_completed');
const click = find(original, 'todomvc::click');
const destroy = find(original, 'todomvc::todo::remove');
const change = find(original, 'todomvc::todo::change');
assert.equal(calls(click, clear.def_id).length, 1);
assert.equal(calls(click, destroy.def_id).length, 1);
assert.equal(calls(destroy, change.def_id).length, 1);
function removedType(root) {
  const hits = calls(root, remove.def_id);
  assert.equal(hits.length, 1);
  const element = hits[0].call.func.Regular.generics.types[0].Untagged.Adt.id;
  return idents(llbcDecls(original.translated.type_decls).find(decl => decl?.def_id === element)).join('::');
}
assert.equal(removedType(unmount), 'js_dom::Listener');
assert.equal(removedType(clear), 'todomvc::todo::Task');
assert.equal(removedType(change), 'todomvc::todo::Task');
report.roots = { declaration: remove.def_id, unmount: unmount.def_id, click: click.def_id,
  clearCompleted: clear.def_id, destroy: destroy.def_id, change: change.def_id };

for (const [file, gitRef] of [
  ['CoreVectorIndex.lean', 'faf5a97008ca3f70ee9bada567ce46a2f90e2e90'],
  ['CoreHostCall.lean', shared.head],
]) {
  write(file, run('shared-' + file, 'git', ['-C', root, 'show', gitRef + ':proof/' + file]));
  run('compile-' + file, lean, [...kernel, '-o', join(out, file.replace(/\.lean$/, '.olean')), join(out, file)]);
}
run('compile-fresh-source', lean, [...kernel, '-o', join(out, 'RemoveFresh.olean'), join(out, 'RemoveFresh.lean')]);
write('AeneasTodoVectorRemove.lean', read(fixture));
const proof = invoke('conditional-source-proof', lean, [...kernel, join(out, 'AeneasTodoVectorRemove.lean')]);
requireLeanSuccess(proof, 'actual vector remove proof', 'Checked the retained Listener and Task calls to opaque Vec::remove');
for (const claim of ['out_of_bounds_refuses', 'full_width_refusal', 'exact_element_and_shift', 'removed_matches_pinned_lookup',
  'controlled_consumer_failure_keeps_shift', 'fresh_remove_source', 'unmount_nonempty_call_order',
  'unmount_remove_failure_precedes_unlisten', 'unmount_uses_the_removed_listener',
  'completed_task_uses_observed_shift', 'open_task_advances_without_removal', 'click_cleanup_failure_precedes_apply'])
  assert.match(proof.stdout, new RegExp("^'AeneasTodoVectorRemove." + claim + "' ", 'm'));

const base = ['--private-product-results', '--private-vector-parameters', '--private-enum-parameters',
  '--private-optional-u32', '--private-vector-length'];
const text = ['--borrowed-text', '--vector-append'];
const clickModes = [...text, ...base, '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
for (const [name, modes] of [['unmount', base], ['click', clickModes]]) {
  const file = name + '-probe.lean';
  const options = ['TodoDom', 'TodoMvcModel.' + name, name + '.json', name + '.lean', name + '.json',
    '--closed-calls', '--source-target64', target, llbc, leanSource, ...modes];
  write(file, ['import TodoDom', 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let env ← getEnv', '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', ''].join('\n'));
  const result = invoke('export-' + name, lean, [...kernel, join(out, file)]);
  assert.equal(requireLeanRejection(result, name).trimEnd(),
    join(out, file) + ':4:0: error: expected monomorphic direct functional call: TodoMvcModel.alloc.vec.Vec.remove');
  assert(!existsSync(join(out, name + '.json')) && !existsSync(join(out, name + '.lean')));
}
report.complete = true;
save();
console.log('Pinned Vec::remove extraction refusals, ordered removal premises and unchanged root probes passed.');
