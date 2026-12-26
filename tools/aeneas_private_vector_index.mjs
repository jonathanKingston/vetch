// Bounded source, callee, byte and provenance checks for private Vec::index.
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
assert.equal(args.length, 6, 'usage: aeneas_private_vector_index.mjs STAGE BUNDLE LEAN EMITTER CHECKER RUSTC');
const [stage, bundle, lean, emitter, checker, rustc] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-vector-index-'));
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
const source = join(root, 'tools/fixtures/aeneas-private-vector-index.rs');
const llbc = join(out, 'IndexSource.llbc');
const generated = join(out, 'IndexSource.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=index_source', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'IndexSource']);
run('native-build', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', source, '-o', join(out, 'native-index')]);
const native = run('native-index', join(out, 'native-index'), []);
assert.match(native, /5 passed; 0 failed/);
run('source', lean, [...kernel, '-o', join(out, 'IndexSource.olean'), generated]);
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, generated, lean, charon, aeneas, emitter, checker, rustc,
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));

write('Width.lean', 'def main : IO Unit := IO.println System.Platform.numBits\n');
const leanWidth = Number(run('runtime-width', lean, [...kernel, '--run', join(out, 'Width.lean')]).trim());
const extraction = JSON.parse(read('IndexSource.llbc'));
const targets = extraction.translated.target_information;
assert.equal(extraction.has_errors, false);
assert.equal(extraction.charon_version, '0.1.343');
assert.equal(extraction.translated.preset, 'Aeneas');
assert.equal(targets.length, 1);
assert.equal(targets[0].value.target_pointer_size, 8);
assert.equal(leanWidth, 64);
const header = {
  version: 1, module_name: 'IndexSource', target_key: targets[0].key,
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
const optIn = '--private-vector-index';
const target = ['--source-target64', headerFile, llbc, generated];
const roots = ['checked_word', 'selected_ticket'].map(name => 'IndexSource.' + name);
function exportFixture(label, names, modes, refused) {
  const driver = join(out, label + '-driver.lean');
  const argv = ['IndexSource', names.join(','), label + '.json', label + '.lean', label + '.json', '--closed-calls', ...modes];
  writeFileSync(driver, [
    'import IndexSource',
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

const combined = [...target, '--borrowed-text', '--vector-append'];
exportFixture('without-opt-in', [roots[0]], [...combined, ...flags],
  'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.index');
exportFixture('without-source-target', [roots[0]], [...flags, optIn],
  'private vector index requires 64-bit source target provenance');
exportFixture('without-private-envelope', [roots[0]], [...target, optIn],
  'private vector index requires --private-product-results');
exportFixture('public-usize', ['IndexSource.read_word'], [...target, ...flags, optIn],
  'public Aeneas usize/slice results are outside current admission');
exportFixture('other-index-instance', ['IndexSource.range'], [...target, ...flags, optIn],
  'functional Vec::index requires the pinned usize slice index instance');
const falseWidth = join(out, 'false-width-target.json');
write('false-width-target.json', JSON.stringify({ ...header, pointer_bytes: 4 }));
exportFixture('false-width', [roots[0]], ['--source-target64', falseWidth, llbc, generated, ...flags, optIn],
  'source target requires matching 64-bit Rust and Lean widths');

const stem = 'IndexEvidence';
exportFixture(stem, roots, [...combined, ...flags, optIn]);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const parsed = JSON.parse(bytes);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const unit = parsed.private_aeneas_result;
assert.deepEqual(unit.source_target, header);
const functions = unit.functions;
assert.deepEqual(functions.map(fn => fn.name), [...roots, 'IndexSource.read_word', 'IndexSource.read_ticket']);
assert.deepEqual(functions[2].body, ['vector_index', 'u32', ['param', 0], ['param', 1]]);
assert.deepEqual(functions[3].body, ['vector_index', { record: 0 }, ['param', 0], ['param', 1]]);
assert.deepEqual(functions[2].parameters, [{ vector: 'u32' }, 'usize', 'usize']);
const proofArgs = [...kernel, join(out, stem + '.lean')];
requireClosedCompletion(invoke('index-source-callee-bytes', lean, [...kernel, '-o', join(out, stem + '.olean'), proofArgs.at(-1)]),
  certificate, stem, functions.length);
exportFixture('target-only', roots, [...target, ...flags, optIn]);
assert.equal(read('target-only.json'), bytes);
requireClosedCompletion(invoke('target-only-proof', lean, [...kernel, join(out, 'target-only.lean')]),
  read('target-only.lean'), 'target-only index certificate', functions.length);

write('VectorIndexValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateVectorIndexValues.lean')));
const values = invoke('values-and-malformed-witnesses', lean, [...kernel, join(out, 'VectorIndexValues.lean')]);
requireLeanSuccess(values, 'Vector index controls', "'malformed_nominal_vector_is_refused_before_lookup' ");
for (const claim of ['scalar_index_preserves_original_selection', 'nominal_index_returns_the_same_fields',
  'wide_index_rejects_before_conversion', 'arithmetic_failure_before_index_takes_precedence',
  'out_of_bounds_failure_skips_arithmetic_continuation', 'arithmetic_failure_after_successful_index_is_preserved',
  'wrong_index_width_is_refused', 'missing_index_is_refused', 'wrong_vector_layout_is_refused',
  'malformed_nominal_vector_is_refused_before_lookup'])
  assert.match(values.stdout, new RegExp("^'" + claim + "' ", 'm'));

const changed = structuredClone(parsed);
changed.private_aeneas_result.functions[2].body[3][1] = 2;
const forged = mutateProgramCertificate(certificate, 2, '(.vectorIndex .u32 (.param 0) (.param 1))',
  '(.vectorIndex .u32 (.param 0) (.param 2))', '["vector_index","u32",["param",0],["param",1]]',
  '["vector_index","u32",["param",0],["param",2]]');
try {
  const stale = structuredClone(parsed);
  stale.private_aeneas_result.source_target.llbc_sha256 = differentDigest(header.llbc_sha256);
  write(stem + '.json', JSON.stringify(stale));
  const mismatch = requireKernelFalseClaim(invoke('stale-target-header-bytes', lean, proofArgs), 'stale index header bytes');
  assert.match(mismatch, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  write(stem + '.json', JSON.stringify(changed));
  requireKernelFalseClaim(invoke('stale-index-operand-bytes', lean, proofArgs), 'stale vector index operand');
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(invoke('coherent-forgery-bytes', lean, proofArgs), calleeOnly, stem, functions.length, 'callee-only');
  write(stem + '.lean', forged);
  const rejection = requireKernelFalseClaim(invoke('wrong-index-source', lean, proofArgs), 'byte-coherent alternate source index');
  assert.match(rejection, /source_eq2' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(rejection, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('manifest.json', JSON.stringify({ roots: [roots[0]], exports: [{ name: 'checked_word', function: 0 }],
  boundary: 'checked_rust_scalars' }));
write('unwrapped.json', JSON.stringify(unit));
for (const [kind, tool, outputs] of [['emit', emitter, ['escaped.mjs']], ['check', checker, []]]) {
  const result = invoke('public-' + kind, tool, ['aeneas', stem + '.json', 'manifest.json', ...outputs]);
  requireLeanRejection(result, 'public ' + kind, 'unknown field `private_aeneas_result`');
  const unwrapped = invoke('unwrapped-public-' + kind, tool, ['aeneas', 'unwrapped.json', 'manifest.json', ...outputs]);
  requireLeanRejection(unwrapped, 'unwrapped public ' + kind, 'unsupported Aeneas result/effect node');
  assert.equal(result.stdout, '');
  assert.equal(unwrapped.stdout, '');
}
assert(!existsSync(join(out, 'escaped.mjs')) && !existsSync(join(out, 'escaped.d.mts')));
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Vec::index source, range refusal, exact bytes, width and failure-order checks passed.');
