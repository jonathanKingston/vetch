// Recheck the owned restore source and its private loop-result codec.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 9, 'usage: aeneas_todo_restore_result.mjs STAGE BUNDLE LEAN RUSTC EMITTER CHECKER LINKED_TODO_DIRECTORY TODO_LLBC TODO_PROVENANCE');
const [stage, bundle, lean, rustc, emitter, checker, linked, todoLlbc, provenance] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-restore-result-'));
console.log(out);
const write = (name, contents) => writeFileSync(join(out, name), contents);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const env = { ...process.env, LEAN_PATH: [out, linked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const report = { complete: false, commands: [] };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, bin, argv, input) {
  const result = spawnSync(bin, argv, { cwd: out, env, input, encoding: 'utf8',
    timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  write(label + '.stdout', result.stdout ?? '');
  write(label + '.stderr', result.stderr ?? '');
  report.commands.push({ label, bin, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, bin, argv, input) {
  const result = invoke(label, bin, argv, input);
  requireProcessSuccess(result, label);
  return result.stdout;
}
const checkLean = (label, file, extra = []) => invoke(label, lean, [...kernel, ...extra, join(out, file)]);
const claims = (proof, names) => {
  for (const name of names) assert(proof.stdout.includes("'" + name + "' "), name);
};
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();

const source = join(root, 'tools/fixtures/aeneas-private-loop-codec.rs');
const llbc = join(out, 'LoopCodec.llbc');
const generated = join(out, 'LoopCodec.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=loop_codec', '--crate-type=lib', '--edition=2024',
  '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'LoopCodecSource']);
const extracted = json(llbc);
assert.equal(extracted.charon_version, '0.1.343');
assert.equal(extracted.translated.preset, 'Aeneas');
assert.equal(extracted.has_errors, false);
assert.equal(extracted.translated.target_information.length, 1);
const [target] = extracted.translated.target_information;
assert.equal(target.value.target_pointer_size, 8);
const targetFile = join(out, 'loop-target.json');
write('loop-target.json', JSON.stringify({
  version: 1, module_name: 'LoopCodec', target_key: target.key, pointer_bytes: 8, lean_pointer_bits: 64,
  llbc_sha256: sha(llbc), llbc_bytes: readFileSync(llbc).length,
  lean_sha256: sha(generated), lean_bytes: readFileSync(generated).length,
}));
requireProcessSuccess(checkLean('fixture-source', 'LoopCodec.lean', ['-o', join(out, 'LoopCodec.olean')]), 'fixture source');
run('native-compile', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', source, '-o', 'native']);
assert.match(run('native-tests', join(out, 'native'), []), /4 passed; 0 failed/);

const todoLean = join(linked, 'TodoDomLinked.lean');
const todoObject = join(linked, 'TodoDomLinked.olean');
const todoHeader = join(linked, 'source-target.json');
const todoRust = join(root, 'src/todo.rs');
const linkedReceipt = json(join(root, 'tools/fixtures/aeneas-todo-owned-view-linkage.json')).linkedTodoDom;
assert.equal(sha(todoLean), linkedReceipt.leanSourceSha256);
assert.equal(sha(todoLlbc), linkedReceipt.llbcSha256);
assert.equal(sha(todoObject), linkedReceipt.leanObjectSha256);
assert.equal(json(todoHeader).llbc_sha256, sha(todoLlbc));
assert.equal(json(todoHeader).lean_sha256, sha(todoLean));
assert.equal(sha(todoRust), json(provenance).componentHashes['src/todo.rs']);
report.inputs = Object.fromEntries(Object.entries({ source, llbc, generated, targetFile, charon, aeneas, rustc,
  lean, todoLean, todoLlbc, todoObject, todoHeader, todoRust, provenance, emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean') }).map(([name, path]) => [name, sha(path)]));

function exportRoot(label, module, symbol, flags, refusal) {
  const driver = label + '-driver.lean';
  const options = [module, symbol, label + '.json', label + '-proof.lean', label + '.json', '--closed-calls', ...flags];
  write(driver, [
    'import ' + module, 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', '',
  ].join('\n'));
  const result = checkLean(label + '-export', driver);
  if (refusal) {
    assert.equal(requireLeanRejection(result, label).trimEnd(), join(out, driver) + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '-proof.lean')));
  } else requireProcessSuccess(result, label);
}

const fixture = 'LoopEvidence';
const vectorModes = ['--source-target64', targetFile, llbc, generated, '--private-product-results',
  '--private-vector-parameters'];
exportRoot('no-enum-decoder', 'LoopCodec', 'LoopCodecSource.advance', vectorModes,
  'functional enum parameters require a separate decoder');
exportRoot(fixture, 'LoopCodec', 'LoopCodecSource.advance', [...vectorModes, '--private-enum-parameters']);
const fixtureDoc = join(out, fixture + '.json');
const fixtureProof = join(out, fixture + '-proof.lean');
const original = read(fixtureDoc);
const certificate = read(fixtureProof);
const parsed = JSON.parse(original);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const unit = parsed.private_aeneas_result;
assert.deepEqual(unit.functions.map(fn => fn.name), ['LoopCodecSource.advance', 'LoopCodecSource.advance_loop']);
assert.deepEqual(unit.enums[0].discriminants, [7, 4294967295]);
assert.deepEqual(unit.records[0].fields, [{ name: 'rows', ty: { vector: { record: 1 } } },
  { name: 'next_id', ty: 'u32' }, { name: 'mode', ty: { enum: 0 } }]);
const fixtureCheck = checkLean('fixture-certificate', fixture + '-proof.lean', ['-o', join(out, fixture + '.olean')]);
requireClosedCompletion(fixtureCheck, certificate, 'private loop-result source and bytes', 2);
claims(fixtureCheck, ['AeneasCallsArtifact.loopDecode1_roundtrip', 'AeneasCallsArtifact.loopDecode1_sound']);

const values = 'AeneasPrivateLoopCodecValues.lean';
write(values, read(join(root, 'tools/fixtures', values)));
const valuesCheck = checkLean('fixture-values', values);
requireLeanSuccess(valuesCheck, 'loop-result values', "'arithmetic_failure_precedes_completion' ");
claims(valuesCheck, ['row_layout_roundtrip', 'wrong_result_record_layout_refuses', 'malformed_later_row_refuses',
  'unknown_enum_tag_refuses', 'wrong_enum_layout_refuses', 'completion_keeps_the_current_value',
  'arithmetic_failure_precedes_completion']);
const changed = structuredClone(parsed);
const wrong = changed.private_aeneas_result.functions[1].body[4][3][2];
assert.deepEqual(wrong, ['done', ['param', 0]]);
wrong[1][1] = 1;
const fromTerm = '(.done (.param 0))';
const toTerm = '(.done (.param 1))';
const forged = mutateProgramCertificate(certificate, 1, fromTerm, toTerm, '["done",["param",0]]', '["done",["param",1]]');
try {
  write(fixture + '.json', JSON.stringify(changed));
  const stale = requireKernelFalseClaim(checkLean('stale-result-bytes', fixture + '-proof.lean'), 'stale loop bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*sorryAx/);
  const byteOnly = withoutSourceProofs(forged);
  write(fixture + '-proof.lean', byteOnly);
  requireClosedCompletion(checkLean('coherent-wrong-result', fixture + '-proof.lean'), byteOnly, 'coherent wrong loop result', 2,
    'callee-only');
  const start = forged.indexOf('theorem loopStep_eq1 ');
  const end = forged.indexOf('theorem bytes_chunk0 ');
  assert(start > 0 && end > start);
  write(fixture + '-proof.lean', forged.slice(0, start) +
    forged.slice(start, end).replaceAll(fromTerm, toTerm) + forged.slice(end));
  const incompatible = requireKernelFalseClaim(checkLean('wrong-loop-source', fixture + '-proof.lean'), 'wrong loop source');
  assert.match(incompatible, /source_eq1' depends on axioms: \[[^\]]*sorryAx/);
  assert.match(incompatible, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(fixture + '.json', original);
  write(fixture + '-proof.lean', certificate);
}

write('private-manifest.json', JSON.stringify({ roots: ['LoopCodecSource.advance'],
  exports: [{ name: 'advance', function: 0 }], boundary: 'checked_rust_scalars' }));
for (const [label, command, extra] of [['emit', emitter, ['unexpected.mjs']], ['check', checker, []]]) {
  const result = invoke('private-public-' + label, command, ['aeneas', fixture + '.json', 'private-manifest.json', ...extra]);
  requireLeanRejection(result, label, 'unknown field `private_aeneas_result`');
}
assert(!existsSync(join(out, 'unexpected.mjs')));

const restore = 'TodoMvcModel.todo.restore';
const modes = ['--source-target64', todoHeader, todoLlbc, todoLean, '--borrowed-text', '--vector-append',
  '--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
  '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index', '--private-nested-optional-record'];
exportRoot('restore', 'TodoDomLinked', restore, modes);
const restoreDoc = join(out, 'restore.json');
const restoreProof = join(out, 'restore-proof.lean');
const restoreUnit = json(restoreDoc).private_aeneas_result;
const names = restoreUnit.functions.map(fn => fn.name);
const loopIndex = names.indexOf(restore + '_loop');
assert(loopIndex > 0 && names[0] === restore);
assert.equal(restoreUnit.functions[loopIndex].body[0], 'loop');

const proofText = read(restoreProof);
const sourceEnd = proofText.indexOf('theorem source_eq' + loopIndex + ' ');
const stepStart = proofText.indexOf('theorem loopStep_eq' + loopIndex + ' ');
assert(stepStart > 0 && sourceEnd > stepStart);
const proofCut = proofText.slice(0, sourceEnd) + '#print axioms loopStep_eq' + loopIndex + '\nend AeneasCallsArtifact\n';
write('RestoreStep.lean', proofCut);
const unbounded = requireKernelFalseClaim(checkLean('actual-unbounded-step', 'RestoreStep.lean'), 'restore dense-cap mismatch');
assert.match(unbounded, /\.length < 4294967295/);
assert.match(unbounded, /Result.fail Error.maximumSizeExceeded/);
assert.match(unbounded, /\.tasks.push/);
const bounded = proofCut.slice(stepStart).replace(' : ∀ current,\n',
  ' : ∀ current : TodoMvcModel.todo.Model × (U32 × U32),\n    current.1.tasks.val.length < U32.max →\n')
  .replace('  rintro ⟨s0,⟨s1,s2⟩⟩\n  scalar_finish [',
    '  rintro ⟨s0,⟨s1,s2⟩⟩ fits\n  have dense : s0.tasks.val.length < 4294967295 := by simpa only [U32.max_eq] using fits\n  scalar_finish [fits,dense,');
assert(bounded.includes('scalar_finish [fits,dense,'));
write('RestoreBounded.lean', proofCut.slice(0, stepStart) + bounded);
const boundedCheck = checkLean('actual-bounded-step', 'RestoreBounded.lean');
requireLeanSuccess(boundedCheck, 'bounded restore loop step', "'AeneasCallsArtifact.loopStep_eq" + loopIndex + "' ");
claims(boundedCheck, names.map((_, id) => 'AeneasCallsArtifact.callee_eq' + id));
claims(boundedCheck, ['AeneasCallsArtifact.loopDecode' + loopIndex + '_roundtrip',
  'AeneasCallsArtifact.loopDecode' + loopIndex + '_sound']);

const cap = 'AeneasTodoRestoreDenseLimit.lean';
write(cap, read(join(root, 'tools/fixtures', cap)));
requireLeanSuccess(checkLean('actual-source-append-limit', cap), 'distinct source and dense append limits',
  "'restore_append_requires_a_reachable_dense_bound' ");

const proofOptions = proofText.split('\n').filter(line => line.startsWith('set_option '));
const programs = [...proofText.matchAll(/^def program(\d+) : Tree := .*$/gm)];
const byteProofs = [...proofText.matchAll(
  /^theorem program_bytes(\d+) : encode program(\d+) = \(String\.ofList \[(.*)\]\) := by simpa only \[.*\] using bytes_chunk(\d+)$/gm)];
const chunks = [...proofText.matchAll(/^theorem bytes_chunk\d+ : /gm)];
assert.equal(programs.length, restoreUnit.functions.length);
assert.equal(byteProofs.length, programs.length);
const exactProgramBytes = names.map((name, index) => {
  const program = programs[index];
  const proof = byteProofs[index];
  assert.equal(Number(program[1]), index);
  assert.equal(Number(proof[1]), index);
  assert.equal(Number(proof[2]), index);
  const bytes = proof[3].split(',').map(char => {
    assert.match(char, /^Char\.ofNat \d+$/);
    return String.fromCodePoint(Number(char.slice('Char.ofNat '.length)));
  }).join('');
  assert.equal(bytes, JSON.stringify(restoreUnit.functions[index].body));
  const start = index === 0 ? 0 : Number(byteProofs[index - 1][4]) + 1;
  const end = Number(proof[4]) + 1;
  assert(end > start && end <= chunks.length);
  const file = 'RestoreProgramBytes' + index + '.lean';
  write(file, ['import AeneasCalls', 'import AeneasEncoding', ...proofOptions, 'namespace AeneasCallsArtifact',
    'open Aeneas Aeneas.Std AeneasScalar', program[0],
    proofText.slice(chunks[start].index, chunks[end]?.index ?? byteProofs[0].index), proof[0],
    '#print axioms program_bytes' + index, 'end AeneasCallsArtifact', ''].join('\n'));
  requireLeanSuccess(checkLean('actual-program-bytes-' + index, file), 'exact restore program bytes for ' + name,
    "'AeneasCallsArtifact.program_bytes" + index + "' ");
  return { name, proof: sha(join(out, file)) };
});

const leaf = 'TodoMvcModel.todo.snapshot_version';
exportRoot('snapshot-leaf', 'TodoDomLinked', leaf, []);
requireClosedCompletion(checkLean('snapshot-leaf-certificate', 'snapshot-leaf-proof.lean'),
  read(join(out, 'snapshot-leaf-proof.lean')), 'actual snapshot version', 1);
write('snapshot-leaf-manifest.json', JSON.stringify({
  roots: [leaf], exports: [{ name: 'snapshot_version', function: 0 }], boundary: 'checked_rust_scalars',
}));
write('snapshot-native.rs', 'include!(' + JSON.stringify(todoRust) + ');\nfn main() { println!("{}", snapshot_version()); }\n');
run('snapshot-native-compile', rustc, ['--edition=2024', '-C', 'overflow-checks=on', 'snapshot-native.rs', '-o', 'snapshot-native']);
const nativeVersion = run('snapshot-native', join(out, 'snapshot-native'), []).trim();
const coreVersion = run('snapshot-core', checker, ['aeneas', 'snapshot-leaf.json', 'snapshot-leaf-manifest.json'], '0\n').trim();
run('snapshot-oxc-emit', emitter, ['aeneas', 'snapshot-leaf.json', 'snapshot-leaf-manifest.json', 'snapshot-leaf.mjs']);
const { snapshot_version } = await import(pathToFileURL(join(out, 'snapshot-leaf.mjs')));
assert.equal(snapshot_version(), Number(nativeVersion));
assert.equal(coreVersion, nativeVersion);

report.fixture = { document: sha(fixtureDoc), certificate: sha(fixtureProof) };
report.actualRestore = { document: sha(restoreDoc), exactProgramBytes,
  boundedSourceProof: sha(join(out, 'RestoreBounded.lean')), layout: restoreUnit.records,
  enums: restoreUnit.enums, closedCalls: names, loopState: restoreUnit.functions[loopIndex].body[2],
  nextBlocker: 'unrestricted restore loop states can reach the shared dense-vector append limit' };
report.executableHelper = { native: Number(nativeVersion), core: Number(coreVersion), oxc: snapshot_version(),
  javascript: sha(join(out, 'snapshot-leaf.mjs')) };
report.complete = true;
save();
