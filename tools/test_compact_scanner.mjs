// Opt-in, standalone replay. Built compiler binaries and candidate pairs are
// explicit inputs. Everything from scanner extraction through parity is fresh.
import {typescriptInputs} from './typescript_inputs.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {randomBytes} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {parseArgs} from 'node:util';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {checkForgedSemantics, checkMutations, checkOrder} from './compact_scanner_controls.mjs';
import {requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';
import {bindInputs, hashFile, requireInputs} from './scanner_unit_freshness.mjs';

const options = ['bundle', 'emitter', 'checker', 'tsc', 'dist', 'candidates', 'out', 'compiler-revision'];
const {values} = parseArgs({options: Object.fromEntries(options.map(k => [k, {type: 'string'}]))});
for (const k of options) assert(values[k], 'missing --' + k);
const compilerRevision = values['compiler-revision'];
assert.match(compilerRevision, /^[0-9a-f]{40}$/);
const [bundle, emitter, checker, tsc, dist, candidates, out] =
  options.slice(0, -1).map(k => path.resolve(values[k]));
const root = fileURLToPath(new URL('../', import.meta.url));
const source = name => path.join(root, name);
const proof = name => source('proof/' + name + '.lean');
const local = name => path.join(out, name);
const candidate = name => path.join(candidates, name);
const charon = path.join(bundle, 'charon'), aeneas = path.join(bundle, 'aeneas');
const lake = path.join(bundle, 'backends/lean/.lake');
const lib = path.join(lake, 'build/lib/lean');
const packages = fs.readdirSync(path.join(lake, 'packages')).sort()
  .map(name => path.join(lake, 'packages', name, '.lake/build/lib/lean')).filter(dir => fs.existsSync(dir));
const legacy = path.join(dist, 'scanner.mjs'), runtime = path.join(dist, 'scalar-add.mjs');
const routes = ['llbc', 'aeneas'];
const harness = ['package-lock.json', 'src/scanner.rs', 'tools/scanner_native.rs', 'tools/scanner_unit.mjs',
  'tools/scanner_unit_cases.mjs', 'tools/scanner_unit_freshness.mjs', 'tools/lean_rejection.mjs', 'tools/typescript_inputs.mjs'];
const exporter = ['AeneasNominal', 'AeneasSourceTarget', 'AeneasBorrowedText', 'AeneasScalar',
  'AeneasScalarMatcher', 'AeneasCalls', 'AeneasScalarTactics', 'ExportAeneasScalar',
  // The emitted certificate also imports the encoding and loop proof libraries.
  'AeneasEncoding', 'AeneasLoopState', 'AeneasLoopResult', 'AeneasFunctionalLoops'];
const semantics = ['JsLoops', 'ScannerJs', 'ScannerSpec', 'JsCarriedLoop', 'CompactScanner', 'CompactScannerText'];
const modules = [...exporter, ...semantics, 'CompactScannerLoop', 'CompactScannerBytes',
  'CompactScannerArtifact', 'CompactScannerForgery', 'ScannerValidation', 'ScannerBounds',
  'RunAeneasScalar', 'ValidateCompactScannerMain'];
fs.mkdirSync(out);
const write = (name, data) => fs.writeFileSync(local(name), data, {flag: 'wx'});
const snapshot = file => ({bytes: fs.statSync(file).size, sha256: hashFile(file)});
const inputs = bindInputs([
  ...modules.map(proof), ...harness.map(source), ...['rust-toolchain.toml', 'lean-toolchain', 'package.json', 'scanner-scalar-unit.json',
    'tools/test_compact_scanner.mjs', 'tools/compact_scanner_controls.mjs', 'tools/aeneas_completion.mjs'].map(source),
  charon, path.join(bundle, 'charon-driver'), aeneas, path.join(lib, 'Aeneas.olean'), emitter, checker,
  ...typescriptInputs(tsc), process.execPath, legacy, runtime, path.join(dist, 'scalar.mjs'),
  ...routes.flatMap(r => ['.mjs', '.d.mts'].map(ext => candidate('scanner-' + r + ext))),
]);
const report = {complete: false, compilerRevision, inputs, commands: [], artifacts: {}, routes: {}};
const save = () => fs.writeFileSync(local('report.json'), JSON.stringify(report, null, 2) + '\n');
save();
// No other project objects, including a previous Scanner.olean, on the search path.
const env = {...process.env, LEAN_PATH: [out, lib, ...packages].join(path.delimiter)};
delete env.RUSTUP_TOOLCHAIN;
for (const key of ['DYLD_LIBRARY_PATH', 'DYLD_FALLBACK_LIBRARY_PATH', 'LD_LIBRARY_PATH']) delete env[key];
const flags = ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true'];
function invoke(label, executable, ...args) {
  console.log(label);
  const result = spawnSync(executable, args, {cwd: root, env, encoding: 'utf8',
    timeout: 600_000, maxBuffer: 64 * 1024 * 1024});
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({label, argv: [executable, ...args], status: result.status, signal: result.signal,
    error: result.error?.message, stdout: hashFile(local(label + '.stdout')), stderr: hashFile(local(label + '.stderr'))});
  save();
  return result;
}
function run(label, ...args) {
  const result = invoke(label, ...args);
  requireProcessSuccess(result, label);
  return result.stdout;
}
const lean = (label, ...args) => invoke(label, 'lean', ...flags, ...args);
function compile(name, ledgers = []) {
  const includes = ['CompactScannerBytes', 'CompactScannerForgery'].includes(name);
  if (includes) fs.copyFileSync(proof(name), local(name + '.lean'), fs.constants.COPYFILE_EXCL);
  const file = includes || name === 'Scanner' ? local(name + '.lean') : proof(name);
  const obj = local(name + '.olean');
  assert(!fs.existsSync(obj));
  const result = lean(name, ...(includes ? ['-s65536'] : []), '--root=' + path.dirname(file), '-o', obj, file);
  requireProcessSuccess(result, name);
  assert(fs.statSync(obj).size > 0);
  for (const claim of ledgers) {
    const prefix = "'" + claim + "' ";
    requireLeanSuccess(result, name, prefix);
    const lines = result.stdout.split('\n').filter(line => line.startsWith(prefix));
    assert.equal(lines.length, 1, claim);
    assert.match(lines[0].slice(prefix.length), /^(depends on axioms:|does not depend on any axioms)/);
  }
}
function freeze(...names) {
  for (const name of names) {
    assert(!Object.hasOwn(report.artifacts, name));
    report.artifacts[name] = snapshot(local(name));
  }
}
report.proofRevision = run('proof-revision', 'git', 'rev-parse', 'HEAD').trim();
report.lean = run('lean-version', 'lean', '--version').trim();
report.rustc = run('rust-version', 'rustc', '-vV').trim();
report.typescript = run('ts-version', process.execPath, tsc, '--version').trim();
assert.equal(report.typescript, 'Version ' + JSON.parse(fs.readFileSync(source('package.json'))).devDependencies.typescript);
report.node = process.version;
report.leanPath = env.LEAN_PATH;
assert.equal(inputs[source('src/scanner.rs')], '79ccca1eefe5eaa010bd687c1219b8e9028bcf3c4a43993cec337917536caf77');
report.runtime = snapshot(runtime);
assert.equal(report.runtime.bytes, 182);
assert.equal(report.runtime.sha256, '6b8e36bbff2cbf49a803625f525524e504e21fc57e386efe5b7302fd82d61fec');

for (const r of routes) {
  const base = 'scanner-' + r;
  for (const ext of ['.mjs', '.d.mts']) {
    write(base + ext, fs.readFileSync(candidate(base + ext)));
    assert.equal(hashFile(local(base + ext)), inputs[candidate(base + ext)]);
    freeze(base + ext);
  }
  const declaration = 'type $Record0 = { "phase": number; "headings": number };\n' +
    (r === 'aeneas' ? 'type $Record1 = { "fst": number; "snd": number };\n' : '') +
    'export function scan(p0: Uint8Array, p1: number, p2: number): $Record0;\n';
  assert.deepEqual(fs.readFileSync(local(base + '.d.mts')), Buffer.from(declaration));
  const bytes = report.artifacts[base + '.mjs'].bytes;
  const charged = bytes + report.runtime.bytes;
  assert(charged <= 2048, r + ' exceeds charged raw byte limit');
  report.routes[r] = {bytes, charged, limit: 2048};
}
for (const name of semantics) compile(name);
const preflight = (r, kind, paths) =>
  lean('preflight-' + r + '-' + kind, '--run', proof('ValidateCompactScannerMain'), r, ...paths);
for (const r of routes) {
  const file = local('scanner-' + r + '.mjs');
  requireLeanSuccess(preflight(r, 'positive', [file]), r, r + ' matched ' + file);
}
compile('CompactScannerLoop', ['CompactScanner.iteration', 'CompactScanner.finish', 'CompactScanner.implements_spec']);
const artifact = names => names.map(n => 'CompactScannerArtifact.' + n);
compile('CompactScannerBytes', artifact(['bytes_match', 'unrecognized', 'scan_implements_spec', 'scan_overflow_iff', 'scan_bounded_exact']));
for (const r of routes) {
  const bytes = fs.readFileSync(local('scanner-' + r + '.mjs'));
  report.routes[r].mutations = checkMutations(r, bytes, local, lean, preflight);
}
compile('CompactScannerForgery', ['CompactScannerForgery.coherent', 'CompactScannerForgery.counterexample']);
checkForgedSemantics(local, lean);


// A single fresh LLBC extraction feeds both emission paths and the model
// used by the proof. Check the exact source-target and Aeneas unit claims.
const llbc = local('scanner.llbc'), model = local('Scanner.lean');
run('extract', charon, 'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=scanner', '--crate-type=lib', '--edition=2024',
  '--out-dir', out, '-C', 'overflow-checks=on', 'src/scanner.rs');
run('model', aeneas, '-backend', 'lean', llbc, '-dest', out, '-namespace', 'MarkdownModel');
freeze('scanner.llbc', 'Scanner.lean');
const extraction = JSON.parse(fs.readFileSync(llbc, 'utf8'));
assert.equal(extraction.has_errors, false);
assert.equal(extraction.charon_version, '0.1.336');
assert.equal(extraction.translated.preset, 'Aeneas');
const targets = extraction.translated.target_information;
assert.equal(targets.length, 1);
assert.equal(targets[0].value.target_pointer_size, 8);
write('Width.lean', 'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits = run('width', 'lean', ...flags, '--run', local('Width.lean')).trim();
assert.equal(bits, '64');
for (const name of ['Scanner', 'ScannerBounds', 'ScannerValidation']) compile(name);
freeze('Scanner.olean');
compile('CompactScannerArtifact', artifact(['scan_rejects', 'scan_implements_model', 'scan_bounded',
  'stream_implements_spec', 'stream_counts_markers']));
for (const name of exporter) compile(name);
const header = {version: 1, module_name: 'Scanner', target_key: targets[0].key, pointer_bytes: 8,
  lean_pointer_bits: Number(bits), llbc_sha256: hashFile(llbc), llbc_bytes: fs.statSync(llbc).size,
  lean_sha256: hashFile(model), lean_bytes: fs.statSync(model).size};
write('source-target.json', JSON.stringify(header));
const doc = local('unit.json'), cert = local('Artifact.lean');
run('source-export', 'lean', ...flags, '--run', proof('RunAeneasScalar'), 'Scanner', 'MarkdownModel.scan',
  doc, cert, 'unit.json', '--closed-calls', '--source-target64', local('source-target.json'), llbc, model);
const unit = JSON.parse(fs.readFileSync(doc, 'utf8'));
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(f => f.name), ['MarkdownModel.scan', 'MarkdownModel.scan_loop']);
freeze('source-target.json', 'unit.json', 'Artifact.lean');
requireClosedCompletion(lean('source-kernel', cert), fs.readFileSync(cert, 'utf8'), 'Aeneas scanner', 2);
write('manifest.json', JSON.stringify({roots: ['MarkdownModel.scan'], exports: [{name: 'scan', function: 0}],
  boundary: 'checked_rust_scalars', source_artifacts: {module_name: 'Scanner',
    llbc: fs.readFileSync(llbc, 'utf8'), lean_module: fs.readFileSync(model, 'utf8')}}));
freeze('manifest.json');
const units = {llbc: [llbc, source('scanner-scalar-unit.json')], aeneas: [doc, local('manifest.json')]};
for (const r of routes) {
  run('emit-' + r, emitter, r, ...units[r], local('replay-' + r + '.mjs'));
  for (const ext of ['.mjs', '.d.mts']) {
    const replay = 'replay-' + r + ext;
    freeze(replay);
    assert.deepEqual(fs.readFileSync(local(replay)), fs.readFileSync(local('scanner-' + r + ext)),
      r + ' re-emission changed ' + ext);
  }
}

// scanner_unit binds a repository-relative emitter path. Mirror its unchanged
// harness under this attempt only and bind that path to the explicit binary.
for (const file of harness) {
  const copy = local('harness/' + file);
  fs.mkdirSync(path.dirname(copy), {recursive: true});
  fs.copyFileSync(source(file), copy, fs.constants.COPYFILE_EXCL);
  assert.equal(hashFile(copy), inputs[source(file)]);
}
const binding = local('harness/target/emitter/debug/scalar-unit-emit');
fs.mkdirSync(path.dirname(binding), {recursive: true});
fs.symlinkSync(emitter, binding);
assert.equal(hashFile(binding), inputs[emitter]);
const native = local('native');
run('native', 'rustc', '--edition=2024', '-C', 'overflow-checks=on', 'tools/scanner_native.rs', '-o', native);
freeze('native');
requireInputs(inputs);
checkOrder((await import(pathToFileURL(legacy))).scan);
for (const r of routes) {
  const file = local('scanner-' + r + '.mjs');
  assert.equal(hashFile(file), inputs[candidate(path.basename(file))]);
  checkOrder((await import(pathToFileURL(file))).scan);
  const id = randomBytes(16).toString('hex');
  const parity = local('parity-' + r);
  run('parity-' + r, process.execPath, local('harness/tools/scanner_unit.mjs'), native, file, legacy, checker,
    ...units[r], parity, tsc, id, r, dist);
  const receipt = JSON.parse(fs.readFileSync(path.join(parity, 'report.json'), 'utf8'));
  assert.equal(receipt.complete, true);
  assert.equal(receipt.requestId, id);
  assert.equal(receipt.frontend, r);
  assert.equal(receipt.histories, 4247);
  assert.equal(receipt.coreTransitions, 6526);
  assert.equal(receipt.changingLengthControls, 8);
  assert.equal(receipt.bindings[binding], inputs[emitter]);
  requireInputs(receipt.bindings);
  freeze('parity-' + r + '/report.json');
  report.routes[r].parity = receipt;
}
requireInputs(inputs);
for (const [name, identity] of Object.entries(report.artifacts)) assert.deepEqual(snapshot(local(name)), identity, name);
report.complete = true;
save();
console.log('Both compact scanner replays passed. Evidence in ' + local('report.json'));
