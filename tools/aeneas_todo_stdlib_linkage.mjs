// Link a fresh approved external and keep the neighboring opaque method refused.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 10, 'usage: aeneas_todo_stdlib_linkage.mjs STAGE BUNDLE LEAN EMITTER CHECKER CHECKED LLBC TARGET REMOVE_RECEIPT AENEAS_SOURCE');
const [stage, bundle, lean, emitter, checker, checked, llbc, target, priorReceipt, upstream] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-stdlib-linkage-'));
console.log(out);
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const write = (name, data) => writeFileSync(join(out, name), data);
const prior = json(priorReceipt);
assert.equal(prior.complete, true);
assert.equal(prior.revision, '2310a3d757ffb49feac2f39f6b38dd21de819a03');
const leanSource = join(checked, 'TodoDom.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
const inputs = Object.fromEntries(Object.entries({
  llbc, target, lean, leanSource, leanObject: join(checked, 'TodoDom.olean'), charon, aeneas,
  exporter: join(stage, 'ExportAeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));
for (const [key, digest] of Object.entries(inputs)) assert.equal(digest, prior.inputs[key], key);
const fixture = join(root, 'tools/fixtures/AeneasTodoStdlibLinkage.lean');
const rust = join(root, 'tools/fixtures/aeneas-stdlib-linkage.rs');
const report = { complete: false, commands: [], inputs: { ...inputs, emitter: sha(emitter), checker: sha(checker),
  fixture: sha(fixture), rust: sha(rust), prior: sha(priorReceipt) } };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
const basePaths = [checked, stage, process.env.LEAN_PATH].filter(Boolean);
const leanEnv = path => ({ ...process.env, LEAN_PATH: [path, ...basePaths].join(':') });
const kernel = path => ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + path];
function invoke(label, command, argv, { input, environment = leanEnv(out) } = {}) {
  const result = spawnSync(command, argv, { cwd: out, env: environment, input, encoding: 'utf8',
    timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, command, argv, options) {
  const result = invoke(label, command, argv, options);
  requireProcessSuccess(result, label);
  return result.stdout;
}
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();

const pin = '6aaefc2be07fd1dc53a4074c383c29b33ff369fb';
const table = run('pinned-generated-registry', 'git', ['-C', upstream, 'show', pin + ':src/extract/ExtractBuiltinLean.ml']);
assert.match(table, /"alloc\.vec\.Vec\.len"\s+~keep_params:\(Some \[ true; false \]\)\s+~can_fail:false ~lift:false/);
assert.match(table, /"alloc\.vec\.Vec\.push"\s+~keep_params:\(Some \[ true; false \]\)/);
for (const name of ['index', 'index_mut'])
  assert.match(table, new RegExp('"alloc\\.vec\\.Vec\\.' + name + '"\\s+~keep_params:\\(Some \\[ true; true; false; true \\]\\)'));
assert.doesNotMatch(table, /alloc\.string\.String\.as_str|alloc\.vec\.Vec\.remove/);
const generator = run('pinned-registry-generator', 'git', ['-C', upstream, 'show', pin + ':backends/lean/AeneasExtract.lean']);
assert.match(generator, /writeToFile `Aeneas "\.\.\/\.\.\/src\/extract\/ExtractBuiltinLean\.ml"/);
report.registry = { revision: pin, table: sha(join(out, 'pinned-generated-registry.stdout')),
  generator: sha(join(out, 'pinned-registry-generator.stdout')) };

const artifact = join(out, 'Linkage.llbc');
const directory = join(out, 'Linkage');
mkdirSync(directory);
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + artifact, '--', '--crate-name=linkage', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', rust]);
run('aeneas-split-files', aeneas, ['-backend', 'lean', artifact, '-dest', directory, '-namespace', 'LinkageProbe', '-split-files']);
const template = read(join(directory, 'FunsExternal_Template.lean'));
const rustFrom = "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from";
assert(template.includes(rustFrom));
assert.throws(() => bindBorrowedText(template.replaceAll(rustFrom, rustFrom.replace('::from', '::other'))), /pinned external Rust name/);
assert.throws(() => bindBorrowedText(template.replace('Str → Result String', 'Str → Result Bool')), /pinned external declaration/);
const linked = bindBorrowedText(template);
const from = 'alloc.string.String.Insts.CoreConvertFromShared0Str.from';
const approved = 'def ' + from + ' : Str → Result String := AeneasBorrowedText.toOwned';
assert(linked.includes(approved));
assert.match(linked, /axiom alloc\.string\.String\.as_str : String → Result Str/);
const caller = read(join(directory, 'Funs.lean'));
assert.match(caller, /public import Linkage\.FunsExternal/);
write('Linkage/FunsExternal.lean', linked);
function compileSplit(parent, label) {
  const subdir = join(parent, 'Linkage');
  for (const module of ['Types', 'FunsExternal', 'Funs']) {
    run(label + '-' + module, lean, [...kernel(parent), '-o', join(subdir, module + '.olean'),
      join(subdir, module + '.lean')], { environment: leanEnv(parent) });
  }
}
compileSplit(out, 'linked');
report.binding = { artifact: sha(artifact), template: sha(join(directory, 'FunsExternal_Template.lean')),
  external: sha(join(directory, 'FunsExternal.lean')), untouchedCaller: sha(join(directory, 'Funs.lean')) };

function probe(label, sourceModule, method, flags, environment = leanEnv(out)) {
  const driver = join(out, label + '-driver.lean');
  const options = [sourceModule, method, label + '.json', label + '.lean', label + '.json', '--closed-calls', ...flags];
  write(label + '-driver.lean', [
    'import ' + sourceModule, 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', '',
  ].join('\n'));
  return [invoke('export-' + label, lean, [...kernel(out), driver], { environment }), driver];
}
function refuse(label, module, name, flags, reason, environment) {
  const [result, driver] = probe(label, module, name, flags, environment);
  assert.equal(requireLeanRejection(result, label).trimEnd(), driver + ':4:0: error: ' + reason);
  assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
}

const rootName = 'LinkageProbe.owned_copy';
const [copied] = probe('copy', 'Linkage.Funs', rootName, ['--borrowed-text']);
requireProcessSuccess(copied, 'export approved copy');
const document = join(out, 'copy.json');
const cert = join(out, 'copy.lean');
const functions = json(document).functions;
assert.deepEqual(functions, [{ name: rootName, parameters: ['str'], result: 'string', body: ['string_from_str', ['param', 0]] }]);
requireClosedCompletion(invoke('copy-source-callee-exact-bytes', lean, [...kernel(out), cert]), read(cert), 'approved bound copy', 1);

write('manifest.json', JSON.stringify({ roots: [rootName], exports: [{ name: 'owned_copy', function: 0 }], boundary: 'checked_rust_text' }));
run('emit-approved-copy', emitter, ['aeneas', document, 'manifest.json', 'copy.mjs']);
const { owned_copy } = await import(pathToFileURL(join(out, 'copy.mjs')));
for (const text of ['', 'é\u0000🦀']) {
  assert.equal(owned_copy(text), text);
  const line = '0 str:' + Buffer.from(text, 'utf8').toString('hex') + '\n';
  assert.equal(JSON.parse(run('core-copy-' + Buffer.from(text, 'utf8').toString('hex'), checker,
    ['aeneas', document, 'manifest.json'], { input: line })), text);
}
assert.throws(() => owned_copy('\ud800'), { name: 'TypeError', message: 'Expected a Rust string slice' });
const bad = invoke('core-invalid-utf8', checker, ['aeneas', document, 'manifest.json'], { input: '0 str:ff\n' });
requireLeanRejection(bad, 'raw invalid UTF-8', 'scalar unit check: invalid utf-8');
assert.equal(bad.stdout, '');

refuse('unknown-owned-view', 'Linkage.Funs', 'LinkageProbe.inspect', ['--borrowed-text'],
  'callee is outside selected source module: alloc.string.String.as_str');
const alternate = join(out, 'alternate');
mkdirSync(join(alternate, 'Linkage'), { recursive: true });
for (const name of ['Types', 'Funs']) write('alternate/Linkage/' + name + '.lean', read(join(directory, name + '.lean')));
const wrongModel = linked.replace(approved, 'def ' + from + ' : Str → Result String := fun _ => .ok ""');
assert.notEqual(wrongModel, linked);
write('alternate/Linkage/FunsExternal.lean', wrongModel);
compileSplit(alternate, 'wrong-definition');
refuse('wrong-model', 'Linkage.Funs', rootName, ['--borrowed-text'],
  'callee is outside selected source module: ' + from, leanEnv(alternate));

write('AeneasTodoStdlibLinkage.lean', read(fixture));
const proof = invoke('retained-index-mut-and-linked-copy', lean, [...kernel(out), join(out, 'AeneasTodoStdlibLinkage.lean')]);
requireLeanSuccess(proof, 'linked source and retained set_all', 'Verified the exact split-file text binding and the retained set_all mutable index');
for (const claim of ['linked_copy_refuses_invalid_utf8', 'linked_copy_preserves_unicode_and_nul', 'set_all_step_uses_linked_mutable_index'])
  assert.match(proof.stdout, new RegExp("^'AeneasTodoStdlibLinkage." + claim + "' ", 'm'));
refuse('set-all', 'TodoDom', 'TodoMvcModel.todo.set_all', ['--source-target64', target, llbc, leanSource,
  '--borrowed-text', '--vector-append', '--private-product-results', '--private-vector-parameters',
  '--private-enum-parameters', '--private-optional-u32', '--private-vector-length', '--private-enum-result',
  '--private-enum-match', '--private-str-literals', '--private-optional-record', '--private-optional-u32-match',
  '--private-vector-index'], 'unsupported functional type: TodoMvcModel.todo.Task → Aeneas.Std.alloc.vec.Vec TodoMvcModel.todo.Task');
assert.equal(sha(join(directory, 'Funs.lean')), report.binding.untouchedCaller);
report.output = { document: sha(document), certificate: sha(cert),
  js: sha(join(out, 'copy.mjs')), typings: sha(join(out, 'copy.d.mts')) };
report.complete = true;
save();
console.log('Approved split linkage executed, wrong mappings refused, and the retained mutable index checked.');
