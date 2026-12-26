// Check the private nested layouts on genuine Rust and the unchanged TodoMVC mount.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 9, 'usage: aeneas_private_nested_optional_record.mjs STAGE BUNDLE LEAN RUSTC EMITTER CHECKER CHECKED_TODODOM TODO_LLBC TODO_TARGET');
const [stage, bundle, lean, rustc, emitter, checker, checked, todoLlbc, todoTarget] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-nested-option-'));
console.log(out);
const write = (name, value) => writeFileSync(join(out, name), value);
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const env = { ...process.env, LEAN_PATH: [out, stage, checked, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const report = { complete: false, commands: [] };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8',
    timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  write(label + '.stdout', result.stdout ?? '');
  write(label + '.stderr', result.stderr ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, command, argv) {
  const result = invoke(label, command, argv);
  requireProcessSuccess(result, label);
  return result.stdout;
}
const checkLean = (label, file, extra = []) => invoke(label, lean, [...kernel, ...extra, join(out, file)]);
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();

const source = join(root, 'tools/fixtures/aeneas-private-nested-optional-record.rs');
const llbc = join(out, 'NestedOptional.llbc');
const generated = join(out, 'NestedOptional.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=nested_optional', '--crate-type=lib', '--edition=2024',
  '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'NestedOptionalSource']);
requireProcessSuccess(checkLean('checked-source', 'NestedOptional.lean', ['-o', join(out, 'NestedOptional.olean')]),
  'extracted Rust fixture');
run('native-compile', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', source, '-o', 'native']);
assert.match(run('native-tests', join(out, 'native'), []), /3 passed; 0 failed/);
const extracted = json(llbc);
assert.equal(extracted.charon_version, '0.1.343');
assert.equal(extracted.translated.preset, 'Aeneas');
assert.equal(extracted.has_errors, false);
assert.equal(extracted.translated.target_information.length, 1);
const [target] = extracted.translated.target_information;
assert.equal(target.value.target_pointer_size, 8);
const targetFile = join(out, 'target.json');
const header = {
  version: 1, module_name: 'NestedOptional', target_key: target.key, pointer_bytes: 8, lean_pointer_bits: 64,
  llbc_sha256: sha(llbc), llbc_bytes: readFileSync(llbc).length,
  lean_sha256: sha(generated), lean_bytes: readFileSync(generated).length,
};
write('target.json', JSON.stringify(header));

const todoSource = join(checked, 'TodoDom.lean');
const todoManifest = join(checked, 'input-manifest.json');
const todoReceipt = json(join(checked, 'accepted.json'));
assert(todoReceipt.complete && todoReceipt.checks.every(check => check.status === 0 && check.fresh_object));
assert.equal(todoReceipt.manifest, sha(todoManifest));
assert.equal(json(todoManifest).input, sha(todoLlbc));
assert.equal(todoReceipt.generated, sha(todoSource));
assert.equal(todoReceipt.objects.TodoDom, sha(join(checked, 'TodoDom.olean')));
assert.equal(json(todoTarget).llbc_sha256, sha(todoLlbc));
assert.equal(json(todoTarget).lean_sha256, sha(todoSource));
report.inputs = Object.fromEntries(Object.entries({ source, llbc, generated, targetFile, charon, aeneas, lean, rustc,
  emitter, checker, todoSource, todoLlbc, todoTarget, exporter: join(stage, 'ExportAeneasScalar.olean'),
  scalar: join(stage, 'AeneasScalar.olean'), todoManifest }).map(([key, file]) => [key, sha(file)]));

const modes = ['--private-product-results', '--private-vector-parameters',
  '--private-optional-record', '--private-vector-index'];
const optIn = '--private-nested-optional-record';
const sourceTarget = ['--source-target64', targetFile, llbc, generated];
const saveName = 'NestedOptionalSource.save';
const selectName = 'NestedOptionalSource.select';
function exportRoots(label, module, roots, flags, refusal) {
  const driver = label + '-driver.lean';
  const options = [module, roots.join(','), label + '.json', label + '.lean', label + '.json', '--closed-calls', ...flags];
  write(driver, [
    'import ' + module, 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let status ← liftIO (AeneasExport.fromEnvironment (← getEnv) [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless status == 0 do throwError "export failed"', '',
  ].join('\n'));
  const result = checkLean(label, driver);
  if (!refusal) requireProcessSuccess(result, label);
  else {
    assert.equal(result.stderr, '');
    assert.equal(requireLeanRejection(result, label).trimEnd(), join(out, driver) + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
  }
}
exportRoots('flat-only', 'NestedOptional', [saveName], [...sourceTarget, ...modes],
  'private optional record requires a flat scalar nominal record');
exportRoots('no-private-modes', 'NestedOptional', [saveName], [...sourceTarget, optIn],
  'private nested optional records require private optional records and vector parameters');
exportRoots('no-target', 'NestedOptional', [saveName], [...modes, optIn],
  'private nested optional records require 64-bit source target provenance');
write('invalid-width-header.json', JSON.stringify({ ...header, pointer_bytes: 4 }));
exportRoots('false-target', 'NestedOptional', [saveName],
  ['--source-target64', join(out, 'invalid-width-header.json'), llbc, generated, ...modes, optIn],
  'source target requires matching 64-bit Rust and Lean widths');

const stem = 'NestedEvidence';
exportRoots(stem, 'NestedOptional', [saveName, selectName], [...sourceTarget, ...modes, optIn]);
const documentFile = join(out, stem + '.json');
const certificateFile = join(out, stem + '.lean');
const bytes = read(documentFile);
const certificate = read(certificateFile);
const parsed = JSON.parse(bytes);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const { records, functions } = parsed.private_aeneas_result;
assert.deepEqual(records.map(record => record.name), ['SavedTask', 'Snapshot', 'Header'].map(name => 'NestedOptionalSource.' + name));
assert.deepEqual(functions.map(fn => fn.name), [saveName, selectName]);
const fields = [{ record: 2, fields: ['u32', 'u32'] },
  { vector: { record: 0 }, item: { record: 0, fields: ['u32', 'bool', 'string'] } }];
assert.deepEqual(functions[0].body[2][1], ['optional_record_some', 1, fields,
  ['record', 1, [['record', 2, [['param', 1], ['param', 2]]], ['param', 3]]]]);
assert.deepEqual(functions[1].body[3].slice(0, 3), ['match_optional_record', 1, fields]);
requireClosedCompletion(checkLean('certificate', stem + '.lean', ['-o', join(out, stem + '.olean')]),
  certificate, 'nested constructor and match', 2);

const values = 'AeneasPrivateNestedOptionalValues.lean';
write(values, read(join(root, 'tools/fixtures', values)));
const validation = checkLean('nested-values', values);
requireLeanSuccess(validation, 'nested values', "'forged_vector_schema_refused_even_for_an_empty_vector' ");
const claims = ['saved_payload_keeps_exact_fields_and_order', 'present_selects_the_original_first_row',
  'absent_skips_index_and_returns_fallback', 'present_empty_retains_index_failure', 'wrong_nested_record_refused',
  'wrong_vector_tag_refused', 'wrong_row_nominal_refused', 'malformed_later_row_refuses_before_first_selection',
  'wrong_row_field_order_refused', 'forged_vector_schema_refused_even_for_an_empty_vector'];
for (const claim of claims) assert(validation.stdout.includes("'" + claim + "' "), claim);

const reordered = structuredClone(parsed);
const changedHeader = reordered.private_aeneas_result.functions[0].body[2][1][3][2][0];
changedHeader[2].reverse();
const forged = mutateProgramCertificate(certificate, 0,
  '(.record 2 [(.param 1),(.param 2)])', '(.record 2 [(.param 2),(.param 1)])',
  JSON.stringify(functions[0].body[2][1][3][2][0]), JSON.stringify(changedHeader));
try {
  write(stem + '.json', JSON.stringify(reordered));
  const stale = requireKernelFalseClaim(checkLean('stale-reordered-bytes', stem + '.lean'), 'stale nested record bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*sorryAx/);
  const byteOnly = withoutSourceProofs(forged);
  write(stem + '.lean', byteOnly);
  requireClosedCompletion(checkLean('coherent-reordered-bytes', stem + '.lean'), byteOnly, 'coherent reordered layout',
    2, 'callee-only');
  write(stem + '.lean', forged);
  const wrong = requireKernelFalseClaim(checkLean('reordered-source', stem + '.lean'), 'reordered nested source fields');
  assert.match(wrong, /source_eq0' depends on axioms: \[[^\]]*sorryAx/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}

write('public-manifest.json', JSON.stringify({ roots: [selectName],
  exports: [{ name: 'select', function: 1 }], boundary: 'checked_rust_scalars' }));
write('unwrapped.json', JSON.stringify(parsed.private_aeneas_result));
for (const [mode, tool, extra] of [['emit', emitter, ['unwanted.mjs']], ['check', checker, []]]) {
  for (const [input, reason] of [[stem, 'unknown field `private_aeneas_result`'],
    ['unwrapped', 'data did not match any variant of untagged enum Scalar']]) {
    const result = invoke(input + '-public-' + mode, tool, ['aeneas', input + '.json', 'public-manifest.json', ...extra]);
    requireLeanRejection(result, 'public ' + mode, reason);
    assert.equal(result.stdout, '');
  }
}
assert(!existsSync(join(out, 'unwanted.mjs')) && !existsSync(join(out, 'unwanted.d.mts')));

const mount = 'TodoMvcModel.mount';
const mountPrivate = ['--source-target64', todoTarget, todoLlbc, todoSource, '--borrowed-text', '--vector-append',
  '--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
  '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
report.mountRefusals = {
  public: 'unsupported functional type: Option Aeneas.Std.U32',
  flat: 'private optional record requires a flat scalar nominal record',
  nested: 'source has no unfolding theorem: TodoMvcModel.dom_read_json',
};
exportRoots('mount-public', 'TodoDom', [mount], [], report.mountRefusals.public);
exportRoots('mount-flat', 'TodoDom', [mount], mountPrivate, report.mountRefusals.flat);
exportRoots('mount-nested', 'TodoDom', [mount], [...mountPrivate, optIn], report.mountRefusals.nested);

report.artifacts = { document: sha(documentFile), certificate: sha(certificateFile) };
report.complete = true;
save();
