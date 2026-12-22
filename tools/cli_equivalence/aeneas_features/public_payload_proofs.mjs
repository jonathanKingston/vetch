// Reuse every original reader control on the exact public documents.
// Challenge each kernel's source binding with its own modified header.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {checkParts} from '../../aeneas_payload_module_controls.mjs';
import {falseClaim} from '../../aeneas_certificate.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {hash, load, matchPair, read, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const dir = join(inputs, 'evidence/payload_enum-first'), file = name => join(dir, name);
const receipt = load(file('report.json'));
assert(receipt.complete);
assert.equal(hash(file('report.json')), load(join(inputs, 'report.json')).cases.payload_enum.evidence.proof);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(file('Probe.olean')), receipt.hashes.module);
assert.equal(hash(file('unit.json')), receipt.hashes.document);
const parts = load(file('unit.json'));
const target = {roots: receipt.names,
  exports: receipt.names.map((n, i) => ({name: n.slice('AuditSource.'.length), function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: {module_name: 'Probe',
    llbc: read(file('Probe.llbc')), lean_module: read(file('Probe.lean'))}};
process.env.LEAN_PATH = dir;
const f = functionalFixture({root, bundle, stage, out, lean: 'lean'});
const emit = join(build, 'strict/scalar-unit-emit'), mode = '--payload-module';
const js = join(out, 'direct.mjs');
f.run('direct', emit, ['aeneas', file('unit.json'), save(join(out, 'selection.json'), target), js, mode]);
matchPair(js, join(inputs, 'candidate/payload_enum.mjs'));
const controls = checkParts(f, name => join(out, name), emit, mode, parts, target);
assert.equal(controls.length, 20);
assert.equal(parts.length, 8);
for (const [i, doc] of parts.entries()) {
  const key = 'part' + i, bad = join(out, key + '-stale');
  mkdirSync(bad);
  assert.equal(doc, read(file(key + '.json')));
  assert.equal(hash(file(key + '.lean')), receipt.section[key].certificate);
  const copy = doc.replace(receipt.identity.input, '0'.repeat(64));
  assert.notEqual(copy, doc);
  save(join(bad, key + '.json'), copy);
  const path = save(join(bad, 'Stale.lean'), read(file(key + '.lean')));
  falseClaim(f.invoke(key + '-stale', 'lean', [...f.kernel, path]), key, path, 'json_matches');
}
Object.assign(f.receipt, {complete: true, command: hash(file('report.json')), direct: hash(js),
  compiler: hash(emit), refused: controls, stale: parts.length});
f.save();
console.log('Eight checked payload roles, eight stale bindings and all 20 reader controls');
