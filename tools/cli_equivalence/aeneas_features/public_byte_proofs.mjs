// Check the public worker receipts against direct lowering of the same
// checked document, then rerun the source and artifact mutation controls.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {checkClaims, checkRejections} from '../../aeneas_bounded_controls.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, matchPair, read, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected BUNDLE STAGE BUILD BYTE_COMMANDS NEW_DIRECTORY');
const [bundle, stage, build, inputs, dest] = process.argv.slice(2).map(p => resolve(p));
const report = load(join(inputs, 'report.json'));
assert.equal(report.complete, true);
mkdirSync(dest);
const results = {};
for (const [width, index, metadata] of [
  [32, true], [32, false], [64, true], [64, false], [64, false, true]
]) {
  const id = metadata ? 'guard-body-use' : (index ? 'index-' : 'scanner-') + (width === 32 ? 'wasm32' : 'host');
  const out = join(dest, id), evidence = join(inputs, 'evidence', id + '-first');
  const file = name => join(evidence, name);
  const receipt = load(file('report.json'));
  assert.equal(hash(file('report.json')), report.cases[id].evidence.proof);
  assert.equal(receipt.complete, true);
  assert.equal(receipt.policy, metadata ? 'byte-envelopes' : 'bytes' + width);
  assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
  assert.equal(hash(join(bundle, 'aeneas')), receipt.identity.translator);
  assert.equal(hash(file('Probe.llbc')), report.cases[id].input);
  for (const [k, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
    module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(file(name)), receipt.hashes[k]);
  mkdirSync(out);
  // Only the checked module from this exact invocation supplies Probe.
  process.env.LEAN_PATH = evidence;
  const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
  const name = index ? 'read_byte' : 'scan';
  assert.deepEqual(receipt.names, ['AuditSource.' + name]);
  const spec = save(join(out, 'selection.json'), {
    roots: receipt.names, exports: [{name, function: 0}], boundary: 'checked_rust_scalars',
    source_artifacts: {module_name: 'Probe', llbc: read(file('Probe.llbc')), lean_module: read(file('Probe.lean'))},
  });
  const unit = file('unit.json'), certificate = file('Claims.lean');
  const exe = join(build, metadata ? 'dispatch' : index ? 'strict' : 'control', 'scalar-unit-emit');
  const direct = join(out, 'direct.mjs');
  f.run('direct', exe, ['aeneas', unit, spec, direct, '--bounded-byte-slices' + width,
    ...(index || metadata ? [] : ['--reuse-byte-guards'])]);
  matchPair(direct, join(inputs, 'candidate', id + '.mjs'));
  const original = f.invoke('original', 'lean', [...f.kernel.filter(x => !x.startsWith('--root=')),
    '--root=' + evidence, certificate], undefined, evidence);
  requireClosedCompletion(original, read(certificate), id, index ? 1 : 2);
  const refusals = checkRejections(f, out, exe, unit, spec, width, index);
  checkClaims(f, out, index, unit, certificate);
  Object.assign(f.receipt, {complete: true, input: hash(file('report.json')), direct: hash(direct),
    compiler: hash(exe), refusals});
  f.save();
  results[id] = {receipt: hash(join(out, 'report.json')), refusals};
  console.log(id, refusals, 'target and admission controls, stale and coherent source challenges passed');
}
save(join(dest, 'checked.json'), {report: hash(join(inputs, 'report.json')), results});
