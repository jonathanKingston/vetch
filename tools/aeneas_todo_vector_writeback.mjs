// Replay the source-side writeback check without adding a Core or JS operation.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 8, 'usage: aeneas_todo_vector_writeback.mjs STAGE BUNDLE LEAN RUSTC CHECKED LLBC TARGET LINKAGE_RECEIPT');
const [stage, bundle, lean, rustc, checked, llbc, target, linkageReceipt] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-vector-writeback-'));
console.log(out);

const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const write = (name, value) => writeFileSync(join(out, name), value);
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
const leanSource = join(checked, 'TodoDom.lean');
const checker = join(root, 'proof/AeneasVectorWriteback.lean');
const fixture = join(root, 'tools/fixtures/AeneasTodoVectorWriteback.lean');
const rust = join(root, 'tools/fixtures/aeneas-vector-writeback.rs');
const retained = { lean, llbc, target, leanSource, leanObject: join(checked, 'TodoDom.olean'),
  charon, aeneas, exporter: join(stage, 'ExportAeneasScalar.olean') };
const prior = json(linkageReceipt);
assert.equal(prior.complete, true);
assert.equal(prior.revision, '22bc454c6cd132b5cd1e7fcd41a6a049e38fad55');
for (const [label, path] of Object.entries(retained)) assert.equal(sha(path), prior.inputs[label], label);

const inputs = { ...retained, rustc, checker, fixture, rust, linkageReceipt };
const report = { complete: false, commands: [], inputs: Object.fromEntries(
  Object.entries(inputs).map(([label, path]) => [label, sha(path)])) };
const env = { ...process.env, LEAN_PATH: [out, checked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8',
    timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  write(label + '.stdout', result.stdout ?? '');
  write(label + '.stderr', result.stderr ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  write('report.json', JSON.stringify(report, null, 2) + '\n');
  return result;
}
function run(label, command, argv) {
  const result = invoke(label, command, argv);
  requireProcessSuccess(result, label);
  return result.stdout;
}
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();

run('native-compile', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', rust, '-o', 'native']);
assert.match(run('native-tests', join(out, 'native'), []), /3 passed; 0 failed/);
const freshArtifact = join(out, 'Writeback.llbc');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + freshArtifact, '--', '--crate-name=writeback', '--crate-type=lib', '--edition=2024',
  '-C', 'overflow-checks=on', rust]);
run('aeneas', aeneas, ['-backend', 'lean', freshArtifact, '-dest', out, '-namespace', 'Writeback']);
const extracted = json(freshArtifact);
const targets = extracted.translated.target_information;
assert.equal(extracted.charon_version, '0.1.343');
assert.equal(extracted.has_errors, false);
assert.equal(extracted.translated.preset, 'Aeneas');
assert.equal(targets.length, 1);
assert.equal(targets[0].value.target_pointer_size, 8);
report.freshSource = { target: targets[0].key, pointerBytes: 8, llbc: sha(freshArtifact),
  lean: sha(join(out, 'Writeback.lean')) };
run('compile-extracted-source', lean, [...kernel, '-o', 'Writeback.olean', 'Writeback.lean']);
write('AeneasVectorWriteback.lean', readFileSync(checker));
run('compile-writeback-checker', lean, [...kernel, '-o', 'AeneasVectorWriteback.olean', 'AeneasVectorWriteback.lean']);
write('AeneasTodoVectorWriteback.lean', readFileSync(fixture));
const evidence = invoke('source-proof-and-substitutions', lean, [...kernel, 'AeneasTodoVectorWriteback.lean']);
requireLeanSuccess(evidence, 'writeback source and closure refusals',
  'Checked actual and fresh writeback terms and eight rejected substitutions');
for (const lemma of ['update_at_index', 'out_of_bounds_precedes_overflow', 'inside_overflow_skips_writeback',
  'previous_row_stays_updated']) {
  assert(evidence.stdout.includes("'AeneasTodoVectorWriteback." + lemma +
    "' depends on axioms: [propext, Classical.choice, Quot.sound]"), lemma);
}

const privateFlags = ['--source-target64', target, llbc, leanSource, '--borrowed-text', '--vector-append',
  '--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
  '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
  '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
function refuse(label, flags, reason) {
  const driver = join(out, label + '-driver.lean');
  const exporterArgs = ['TodoDom', 'TodoMvcModel.todo.set_all', label + '.json', label + '.lean',
    label + '.json', '--closed-calls', ...flags];
  write(label + '-driver.lean', [
    'import TodoDom', 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + exporterArgs.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', '',
  ].join('\n'));
  const result = invoke(label, lean, [...kernel, driver]);
  assert.equal(requireLeanRejection(result, label).trimEnd(), driver + ':4:0: error: ' + reason);
  assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
}
refuse('private-export', privateFlags,
  'unsupported functional type: TodoMvcModel.todo.Task → Aeneas.Std.alloc.vec.Vec TodoMvcModel.todo.Task');
refuse('public-export', [],
  'unsupported or erased nominal functional type: Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize');

const falseWidth = join(out, 'false-width.json');
write('false-width.json', JSON.stringify({ ...json(target), pointer_bytes: 4 }));
const invalidFlags = [...privateFlags];
invalidFlags[1] = falseWidth;
refuse('false-target-width', invalidFlags, 'source target requires matching 64-bit Rust and Lean widths');
report.complete = true;
write('report.json', JSON.stringify(report, null, 2) + '\n');
