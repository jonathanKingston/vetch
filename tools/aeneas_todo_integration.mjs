// Recheck public and private roots against the same retained TodoMVC source.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireEnumCompletion, requireEnumResultConversion } from './aeneas_enum_checks.mjs';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert([9, 10].includes(args.length), 'usage: aeneas_todo_integration.mjs STAGE BUNDLE LEAN CHECKED LLBC REPAIRED_AENEAS REPAIR_SOURCE EMITTER CHECKER [LLBC_HANDOFF]');
const [stage, bundle, lean, checked, llbc, repaired, repairSource, emitter, checker, llbcHandoff] =
  args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-integration-'));
console.log(out);
const write = (name, content) => writeFileSync(join(out, name), content);
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const manifestPath = join(checked, 'input-manifest.json');
const acceptedPath = join(checked, 'accepted.json');
const source = join(checked, 'TodoDom.lean');
const manifest = json(manifestPath);
const accepted = json(acceptedPath);
assert(accepted.complete && accepted.checks.every(check => check.status === 0 && check.fresh_object));
assert.equal(sha(manifestPath), accepted.manifest);
assert.equal(sha(repaired), manifest.binary);
assert.equal(sha(llbc), manifest.input);
assert.equal(sha(source), manifest.generated);
assert.equal(accepted.generated, manifest.generated);
assert.equal(accepted.decl_count, manifest.decl_count);
assert.equal(accepted.external_axioms, manifest.external_axioms);
assert.equal(sha(join(checked, 'Completion.lean')), manifest.completion);
for (const module of ['TodoDom', 'Completion']) {
  assert.equal(sha(join(checked, module + '.olean')), accepted.objects[module]);
}

const lake = join(bundle, 'backends/lean/.lake');
const base = join(lake, 'build/lib/lean');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const omittedLakeMetadata = [];
for (const [name, digest] of Object.entries(manifest.aeneas_import_companions)) {
  const candidate = join(base, name);
  if (name.endsWith('.hash') && !existsSync(candidate)) omittedLakeMetadata.push(name);
  else assert.equal(sha(candidate), digest, name);
}
const extracted = json(llbc);
assert.equal(extracted.charon_version, '0.1.343');
assert.equal(extracted.translated.preset, 'Aeneas');
assert.equal(extracted.has_errors, false);
const [target] = extracted.translated.target_information;
assert.equal(extracted.translated.target_information.length, 1);
assert.equal(target.value.target_pointer_size, 8);
const targetPath = join(out, 'source-target.json');
write('source-target.json', JSON.stringify({
  version: 1, module_name: 'TodoDom', target_key: target.key, pointer_bytes: 8, lean_pointer_bits: 64,
  llbc_sha256: manifest.input, llbc_bytes: readFileSync(llbc).length,
  lean_sha256: manifest.generated, lean_bytes: readFileSync(source).length,
}));
const report = { complete: false, commands: [], roots: {}, proofs: {}, inputs: {
  manifest: sha(manifestPath), accepted: sha(acceptedPath), fullAppLlbc: manifest.input, leanSource: manifest.generated,
  sourceObjects: accepted.objects, repairedTranslator: manifest.binary, lean: sha(lean),
  exporter: sha(join(stage, 'ExportAeneasScalar.olean')), emitter: sha(emitter), checker: sha(checker),
  importedStdlib: manifest.aeneas_import_companions, omittedLakeMetadata, target: sha(targetPath),
} };
const env = { ...process.env, LEAN_PATH: [out, checked, stage, base, ...packages, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, bin, argv) {
  const result = spawnSync(bin, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024 });
  write(label + '.stdout', result.stdout ?? '');
  write(label + '.stderr', result.stderr ?? '');
  report.commands.push({ label, bin, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, command, argv) {
  const result = invoke(label, command, argv);
  requireProcessSuccess(result, label);
  return result.stdout.trim();
}
const git = (label, repo, args) => run(label, 'git', ['-C', repo, ...args]);
report.revision = git('integration-revision', root, ['rev-parse', 'HEAD']);
const baseRevision = '7d2dc3990a5947c7769da8ef5e16c028fc49b592';
const printerRepair = 'fe27db2b1e1a03cd27c92d279b0c44665d74ef56';
assert.equal(git('printer-repair', repairSource, ['rev-parse', printerRepair + '^{commit}']), printerRepair);
assert.equal(git('printer-repair-parent', repairSource, ['rev-parse', printerRepair + '^']), baseRevision);
git('source-slice-lineage', root, ['merge-base', '--is-ancestor', '5dd0cfe6e1bd8ae3c7123cf8557344764015eb05', 'HEAD']);
report.pins = { baseRevision, printerRepair, charon: extracted.charon_version, sourceDeclarations: manifest.decl_count,
  externalAxioms: manifest.external_axioms };
if (llbcHandoff) {
  const handoff = json(llbcHandoff);
  const generated = handoff.generatedArtifacts['todo-dom.mjs'];
  assert.equal(handoff.fullAppLlbc.sha256, manifest.input);
  assert.equal(sha(generated.path), generated.sha256);
  const browser = json(handoff.browserResults);
  assert(browser.passed && browser.unchangedDuringRun);
  const approved = handoff.approvedBindings;
  assert.equal(sha(approved.path), approved.sha256);
  const bindings = json(approved.path);
  const readStorage = ['text'];
  const snapshot = '?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}';
  assert.deepEqual(bindings.host_signatures.dom_read_json, [readStorage, snapshot]);
  assert.deepEqual(bindings.imports.dom_read_json, ['./dom-checked.mjs', 'dom_read_json']);
  const hostModule = join(dirname(handoff.browserResults), 'web/dist/dom-checked.mjs');
  assert.equal(sha(hostModule), handoff.hostModule.sha256);
  report.llbcBrowserReceipt = { handoff: llbcHandoff, handoffSha256: sha(llbcHandoff),
    results: handoff.browserResults, resultsSha256: sha(handoff.browserResults), sharedJsSha256: generated.sha256,
    approvedBindings: approved, hostModule, hostModuleSha256: handoff.hostModule.sha256 };
}

const privateFlags = ['--source-target64', targetPath, llbc, source, '--borrowed-text', '--vector-append',
  '--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
  '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
function exportRoot(label, symbol, flags, refusal) {
  const driver = join(out, label + '-driver.lean');
  const document = label + '.json';
  const certificate = label + '-certificate.lean';
  const opts = ['TodoDom', 'TodoMvcModel.' + symbol, document, certificate, document, '--closed-calls', ...flags];
  write(label + '-driver.lean', [
    'import TodoDom', 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) [' + opts.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "export failed"', '',
  ].join('\n'));
  const result = invoke(label, lean, [...kernel, driver]);
  if (refusal) {
    assert.equal(result.stderr, '');
    assert.equal(requireLeanRejection(result, label).trimEnd(), driver + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, document)) && !existsSync(join(out, certificate)));
    return refusal;
  }
  requireProcessSuccess(result, label);
  const unit = json(join(out, document)).private_aeneas_result;
  assert(Array.isArray(unit.functions) && unit.functions.length > 0);
  const proofFile = join(out, certificate);
  const proof = invoke(label + '-proof', lean, [...kernel, proofFile]);
  if (unit.enums?.length) requireEnumCompletion(proof, read(proofFile), unit, label);
  else requireClosedCompletion(proof, read(proofFile), label, unit.functions.length);
  report.proofs[label] = { document: sha(join(out, document)), certificate: sha(join(out, certificate)) };
  return unit;
}
const publicRefusal = 'unsupported functional type: Option Aeneas.Std.U32';
for (const [name, reason] of [
  ['mount', 'private optional record requires a flat scalar nominal record'],
  ['on_event', 'source has no unfolding theorem: TodoMvcModel.alloc.string.String.as_str'],
  ['unmount', 'expected monomorphic direct functional call: TodoMvcModel.alloc.vec.Vec.remove'],
]) {
  report.roots[name] = {
    publicRefusal: exportRoot(name + '-public', name, [], publicRefusal),
    privateRefusal: exportRoot(name + '-private', name, privateFlags, reason),
  };
}
report.roots.mount.nestedPrivateRefusal = exportRoot('mount-nested-private', 'mount',
  [...privateFlags, '--private-nested-optional-record'],
  'source has no unfolding theorem: TodoMvcModel.dom_read_json');
const conversion = 'Action.Insts.CoreConvertTryFromU32Tuple.try_from';
const action = exportRoot('action-conversion', conversion, ['--private-product-results', '--private-enum-result']);
requireEnumResultConversion(action.functions[0], [0, 1, 2, 3, 4, 5, 6]);
const sentinel = exportRoot('element-sentinel', 'js_dom.optional_element',
  ['--private-product-results', '--private-optional-record']);
assert.deepEqual(sentinel.functions.map(fn => fn.name), ['TodoMvcModel.js_dom.optional_element']);
write('private-public-manifest.json', JSON.stringify({ roots: [sentinel.functions[0].name],
  exports: [{ name: 'optional_element', function: 0 }], boundary: 'checked_rust_scalars' }));
write('unwrapped.json', JSON.stringify(sentinel));
for (const [label, tool, extra] of [['emit', emitter, ['invalid.mjs']], ['check', checker, []]]) {
  for (const [input, error] of [['element-sentinel', 'unknown field `private_aeneas_result`'],
    ['unwrapped', 'data did not match any variant of untagged enum Scalar']]) {
    const result = invoke(input + '-public-' + label, tool, ['aeneas', input + '.json', 'private-public-manifest.json', ...extra]);
    requireLeanRejection(result, input + ' public ' + label, error);
    assert.equal(result.stdout, '');
  }
}
assert(!existsSync(join(out, 'invalid.mjs')) && !existsSync(join(out, 'invalid.d.mts')));

const mountRead = join(root, 'tools/fixtures/AeneasTodoMountRead.lean');
write('AeneasTodoMountRead.lean', read(mountRead));
requireLeanSuccess(invoke('mount-storage-prefix-proof', lean, [...kernel, '-o', 'AeneasTodoMountRead.olean',
  join(out, 'AeneasTodoMountRead.lean')]), 'mount storage prefix', 'Checked the original mount storage read and exact key bytes');
const fixture = join(root, 'tools/fixtures/AeneasTodoSnapshotCodec.lean');
write('AeneasTodoSnapshotCodec.lean', read(fixture));
const codec = invoke('snapshot-codec-proof', lean, [...kernel, join(out, 'AeneasTodoSnapshotCodec.lean')]);
requireLeanSuccess(codec, 'snapshot codec', 'Checked the snapshot codec against the retained mount storage result type');
for (const claim of ['roundtrip', 'sound', 'checked_host_roundtrip',
  'encoded_snapshot_matches_nested_fields', 'checked_host_some_matches_nested_fields']) {
  assert(codec.stdout.includes("'AeneasTodoSnapshotCodec." + claim + "' depends on axioms: [propext, Classical.choice, Quot.sound]"));
}
report.proofs.snapshotCodec = { fixture: sha(fixture), mountRead: sha(mountRead) };
report.complete = true;
save();
