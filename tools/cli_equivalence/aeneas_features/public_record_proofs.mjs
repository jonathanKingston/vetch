// Exact public receipt, coherent wrong nominal tag and stale bytes.
// Keep the original artifact read-only. Each challenge gets its own root.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE RECORD_COMMANDS NEW_DIRECTORY');
const [stage, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const dir = join(inputs, 'evidence/empty-records-first'), report = load(join(inputs, 'report.json'));
assert.equal(report.complete, true);
const path = key => join(dir, key);
const receipt = load(path('report.json'));
assert.equal(receipt.complete, true);
assert.equal(hash(path('report.json')), report.cases['empty-records'].evidence.proof);
assert.equal(receipt.policy, 'records');
assert.equal(receipt.translation, hash(path('translation.json')));
assert.equal(receipt.identity.exporter, hash(join(stage, 'ExportAeneasScalar.olean')));
assert.equal(receipt.identity.input, hash(path('Probe.llbc')));
for (const [k, file] of Object.entries({document: 'unit.json', certificate: 'Claims.lean',
  source: 'Probe.lean', module: 'Probe.olean'})) assert.equal(receipt.hashes[k], hash(path(file)));
const doc = load(path('unit.json')), cert = read(path('Claims.lean')), raw = read(path('unit.json'));
assert.equal(JSON.stringify(doc), raw);
const index = name => doc.functions.findIndex(f => f.name === 'AuditSource.' + name);
const output = name => doc.functions[index(name)].result;
const a = output('empty').record, b = output('other').record;
assert.notEqual(a, b);
assert.deepEqual(doc.records[a], {name: 'AuditSource.Empty', fields: []});
assert.deepEqual(doc.records[b], {name: 'AuditSource.OtherEmpty', fields: []});
assert.deepEqual(output('empty_alias'), {record: a});
assert.equal(output('unit'), 'unit');
assert.equal(output('unit_alias'), 'unit');
const n = index('empty'), entry = doc.functions[n];
assert.deepEqual(entry.body, ['ret', ['record', a, []]]);
entry.body[1][1] = b;
const forged = mutateProgramCertificate(cert, n, '(.record ' + a + ' [])', '(.record ' + b + ' [])',
  '["record",' + a + ',[]]', '["record",' + b + ',[]]');
mkdirSync(out);
const count = doc.functions.length;
for (const [label, data, proof, claim, mode] of [
  ['Original', raw, cert, null, 'whole'],
  ['Coherent', JSON.stringify(doc), withoutSourceProofs(forged), null, 'callee-only'],
  ['WrongTag', JSON.stringify(doc), forged, 'source_eq' + n],
  ['Stale', JSON.stringify(doc), cert, 'json_matches'],
]) {
  const folder = join(out, label);
  mkdirSync(folder);
  save(join(folder, 'unit.json'), data);
  const file = save(join(folder, 'Claims.lean'), proof);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + folder, file];
  const result = run('lean', args, {LEAN_PATH: [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter)});
  save(file + '.stdout', result.stdout ?? '');
  save(file + '.stderr', result.stderr ?? '');
  save(file + '.status', {status: result.status, signal: result.signal, error: result.error?.message});
  if (claim) falseClaim(result, label, file, claim);
  else requireClosedCompletion(result, proof, label, count, mode);
  console.log(label, claim ? 'refused at ' + claim : 'checked');
}
save(join(out, 'checked.json'), {receipt: hash(path('report.json')), count, a, b, claims: ['source_eq' + n, 'json_matches']});
