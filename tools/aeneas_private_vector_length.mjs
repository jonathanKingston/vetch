// Bounded source, callee, byte and provenance checks for private Vec::len.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 6, 'usage: aeneas_private_vector_length.mjs STAGE BUNDLE LEAN EMITTER CHECKER CORE_VECTOR_LENGTH_LEAN');
const [stage, bundle, lean, emitter, checker, core] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-vector-length-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const report = { complete: false, commands: [] };
const read = file => readFileSync(join(out, file), 'utf8');
const write = (file, data) => writeFileSync(join(out, file), data);
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}

report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const source = join(root, 'tools/fixtures/aeneas-private-vector-length.rs');
const llbc = join(out, 'Lengths.llbc');
const generated = join(out, 'Lengths.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=lengths', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'LengthSource']);
run('source', lean, [...kernel, '-o', join(out, 'Lengths.olean'), generated]);
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, generated, lean, charon, aeneas, emitter, checker, core,
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));

write('Width.lean', 'def main : IO Unit := IO.println System.Platform.numBits\n');
const leanWidth = Number(run('runtime-width', lean, [...kernel, '--run', join(out, 'Width.lean')]).trim());
const extraction = JSON.parse(read('Lengths.llbc'));
const targets = extraction.translated.target_information;
assert.equal(extraction.has_errors, false);
assert.equal(extraction.charon_version, '0.1.343');
assert.equal(extraction.translated.preset, 'Aeneas');
assert.equal(targets.length, 1);
assert.equal(targets[0].value.target_pointer_size, 8);
assert.equal(leanWidth, 64);
const header = {
  version: 1, module_name: 'Lengths', target_key: targets[0].key,
  pointer_bytes: targets[0].value.target_pointer_size, lean_pointer_bits: leanWidth,
  llbc_sha256: sha(llbc), llbc_bytes: statSync(llbc).size,
  lean_sha256: sha(generated), lean_bytes: statSync(generated).size,
};
report.header = header;
const headerFile = join(out, 'source-target.json');
function verifySourceBytes(candidate) {
  assert.equal(candidate.llbc_sha256, sha(llbc), 'LLBC bytes changed');
  assert.equal(candidate.lean_sha256, sha(generated), 'generated Lean bytes changed');
}
function differentDigest(digest) {
  return (digest[0] === '0' ? '1' : '0') + digest.slice(1);
}
assert.throws(() => verifySourceBytes({ ...header, llbc_sha256: differentDigest(header.llbc_sha256) }),
  /LLBC bytes changed/);
assert.throws(() => verifySourceBytes({ ...header, lean_sha256: differentDigest(header.lean_sha256) }),
  /generated Lean bytes changed/);
verifySourceBytes(header);
write('source-target.json', JSON.stringify(header));
const flags = ['--private-product-results', '--private-vector-parameters'];
const optIn = '--private-vector-length';
const target = ['--source-target64', headerFile, llbc, generated];
const roots = ['below', 'above', 'below_via_call'].map(name => 'LengthSource.' + name);
function exportFixture(label, names, modes, refused) {
  const driver = join(out, label + '-driver.lean');
  const argv = ['Lengths', names.join(','), label + '.json', label + '.lean', label + '.json', '--closed-calls', ...modes];
  writeFileSync(driver, [
    'import Lengths',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + argv.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Aeneas export completed"',
    '',
  ].join('\n'));
  const result = invoke(label + '-export', lean, [...kernel, driver]);
  if (refused) {
    const diagnostic = requireLeanRejection(result, label);
    assert.equal(result.stderr, '');
    if (typeof refused === 'string')
      assert.equal(diagnostic.trimEnd(), driver + ':4:0: error: ' + refused);
    else
      assert.match(diagnostic, refused);
    assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
  } else {
    requireLeanSuccess(result, label, 'Aeneas export completed');
  }
}

exportFixture('without-opt-in', [roots[0]], [...target, ...flags],
  /unsupported scalar expression: Lean.Expr.app[\s\S]*Aeneas.Std.alloc.vec.Vec.len/);
exportFixture('without-source-target', [roots[0]], [...flags, optIn],
  'private vector length requires 64-bit source target provenance');
exportFixture('without-private-envelope', [roots[0]], [...target, optIn],
  'private vector length requires --private-product-results');
exportFixture('public-usize', ['LengthSource.len_words'], [...target, ...flags, optIn],
  'public Aeneas usize/slice results are outside current admission');
exportFixture('nested-vector', ['LengthSource.unsupported_element'], [...target, ...flags, optIn],
  'unsupported functional vector element type');
for (const [label, patch, expected] of [
  ['false-rust-width', { pointer_bytes: 4 }, 'source target requires matching 64-bit Rust and Lean widths'],
  ['false-lean-width', { lean_pointer_bits: 32 }, 'source target requires matching 64-bit Rust and Lean widths'],
  ['false-target-key', { target_key: 'invalid-target' }, 'source target identity/width mismatch'],
  ['false-artifact-size', { llbc_bytes: header.llbc_bytes + 1 }, 'source target artifact byte count mismatch'],
]) {
  const file = label + '-target.json';
  write(file, JSON.stringify({ ...header, ...patch }));
  exportFixture(label, [roots[0]], ['--source-target64', join(out, file), llbc, generated, ...flags, optIn], expected);
}

const stem = 'LengthEvidence';
exportFixture(stem, roots, [...target, ...flags, optIn]);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const parsed = JSON.parse(bytes);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const unit = parsed.private_aeneas_result;
assert.deepEqual(unit.source_target, header);
const functions = unit.functions;
assert.deepEqual(functions.map(fn => fn.name), [...roots, 'LengthSource.len_words']);
assert.deepEqual(functions[0].body[2], ['ret', ['vector_length', 'u32', ['param', 0]]]);
assert.deepEqual(functions[1].body[2], ['ret', ['vector_length', { record: 1 }, ['field', 0, 0, ['param', 0]]]]);
assert.equal(functions[3].result, 'usize');
const proofArgs = [...kernel, join(out, stem + '.lean')];
requireClosedCompletion(
  invoke('lengths-whole', lean, [...kernel, '-o', join(out, stem + '.olean'), proofArgs.at(-1)]),
  certificate, stem, functions.length);
const combinedModes = [...target, '--borrowed-text', '--vector-append'];
exportFixture('combined-missing-envelope', [roots[0]], combinedModes,
  'combined source target and borrowed text require --private-product-results');
exportFixture('combined-false-width', [roots[0]], ['--source-target64', join(out, 'false-rust-width-target.json'),
  llbc, generated, '--borrowed-text', '--vector-append', ...flags, optIn],
  'source target requires matching 64-bit Rust and Lean widths');
exportFixture('combined-text-target', roots, [...combinedModes, ...flags, optIn]);
assert.equal(read('combined-text-target.json'), bytes);
requireClosedCompletion(invoke('combined-text-target-proof', lean, [...kernel, join(out, 'combined-text-target.lean')]),
  read('combined-text-target.lean'), 'combined source target evidence', functions.length);
write('CoreVectorLength.lean', readFileSync(core));
run('existing-core-model', lean, [...kernel, '-o', join(out, 'CoreVectorLength.olean'), join(out, 'CoreVectorLength.lean')]);
write('LengthValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateVectorLengthValues.lean')));
const values = invoke('values-and-malformed-witnesses', lean, [...kernel, join(out, 'LengthValues.lean')]);
requireLeanSuccess(values, 'Vector length controls', "'malformed_record_vector_refused' ");
for (const claim of ['length_observation_matches_core', 'length_can_exceed_u32', 'length_overwide_refused',
  'empty_length_is_zero', 'two_elements_are_counted', 'nonvector_witness_refused', 'wrong_element_tag_refused',
  'malformed_record_vector_refused'])
  assert.match(values.stdout, new RegExp("^'" + claim + "' ", 'm'));

const changed = structuredClone(parsed);
changed.private_aeneas_result.functions[0].body[2][1][1] = 'bool';
const forged = mutateProgramCertificate(certificate, 0, '(.vectorLength .u32 (.param 0))',
  '(.vectorLength .bool (.param 0))', '["vector_length","u32",["param",0]]', '["vector_length","bool",["param",0]]');
try {
  const stale = structuredClone(parsed);
  stale.private_aeneas_result.source_target.llbc_sha256 = differentDigest(header.llbc_sha256);
  write(stem + '.json', JSON.stringify(stale));
  const mismatch = requireKernelFalseClaim(invoke('stale-target-header-bytes', lean, proofArgs), 'stale vector header bytes');
  assert.match(mismatch, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  write(stem + '.json', JSON.stringify(changed));
  requireKernelFalseClaim(invoke('stale-length-expression-bytes', lean, proofArgs), 'stale vector length expression');
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(invoke('coherent-forgery-bytes', lean, proofArgs), calleeOnly, stem, functions.length, 'callee-only');
  write(stem + '.lean', forged);
  const rejection = requireKernelFalseClaim(invoke('wrong-element-source', lean, proofArgs), 'wrong length receiver type');
  assert.match(rejection, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(rejection, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('manifest.json', JSON.stringify({ roots: [roots[0]], exports: [{ name: 'below', function: 0 }],
  boundary: 'checked_rust_scalars' }));
for (const [kind, tool, outputs] of [['emit', emitter, ['escaped.mjs']], ['check', checker, []]]) {
  const result = invoke('public-' + kind, tool, ['aeneas', stem + '.json', 'manifest.json', ...outputs]);
  requireLeanRejection(result, 'public ' + kind, 'unknown field \x60private_aeneas_result\x60');
  assert.equal(result.stdout, '');
}
assert(!existsSync(join(out, 'escaped.mjs')) && !existsSync(join(out, 'escaped.d.mts')));
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Vec::len fixture, width, provenance, exact bytes and public refusals passed.');
