// Negative controls on the actual two-root public command. The intermediate
// record method must be certified, even though it has no public JS export.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {mutateProgramCertificate, falseClaim} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected PROOF_STAGE COUNTER_EVIDENCE NEW_DIRECTORY');
const [stage, dir, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const receipt = load(join(dir, 'report.json'));
assert.equal(receipt.complete, true);
assert.deepEqual(receipt.names, ['AuditSource.update_count', 'AuditSource.update_mut']);
assert.deepEqual(receipt.declarations, [...receipt.names, 'AuditSource.Counter.update']);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
for (const [key, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
  module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(join(dir, name)), receipt.hashes[key]);
const cert = read(join(dir, 'Claims.lean')), doc = read(join(dir, 'unit.json'));
const edited = load(join(dir, 'unit.json'));
assert.deepEqual(edited.functions[1].body[2],
  ['call', 'AuditSource.Counter.update', [['record', 0, [['param', 0]]], ['param', 1]]]);
edited.functions[1].body[2][2][1] = ['boolean', false];
const forged = mutateProgramCertificate(cert, 1, '(.param 1)', '(.boolean false)',
  '["param",1]', '["boolean",false]');
const omitted = forged.replace(/^theorem source_eq1\b[\s\S]*?^#print axioms source_eq1\n/m, '');
assert.notEqual(forged, omitted);
const wanted = 'calls "AuditSource.Counter.update" [encodeRecord0 p0,Value.boolean p1] = ' +
  '(do return encodeRecord0 (← _root_.AuditSource.Counter.update p0 p1))';
assert.equal(cert.split(wanted).length, 2);
const callee = cert.replace(wanted, wanted.replace('Counter.update p0 p1', 'Counter.update p0 false'));
const cases = [
  ['Original', doc, cert, null, 'whole'],
  ['Coherent', JSON.stringify(edited), omitted, null, {kind: 'source-excluded', index: 1}],
  ['Caller', JSON.stringify(edited), forged, 'source_eq1'],
  ['Helper', doc, callee, 'callee_eq2'],
  ['Stale', JSON.stringify(edited), cert, 'json_matches']
];
assert.equal(JSON.stringify(load(join(dir, 'unit.json'))), doc);
for (const [label, data, proof, claim, mode] of cases) {
  const folder = join(out, label);
  mkdirSync(folder);
  save(join(folder, 'unit.json'), data);
  const path = save(join(folder, 'Claims.lean'), proof);
  const LEAN_PATH = [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + folder, path];
  const result = run('lean', args, {LEAN_PATH});
  save(path + '.stdout', result.stdout ?? '');
  save(path + '.stderr', result.stderr ?? '');
  save(path + '.status', {status: result.status, signal: result.signal, error: result.error?.message});
  if (claim) falseClaim(result, label, path, claim);
  else requireClosedCompletion(result, proof, label, 3, mode);
  console.log(label, claim ? 'rejected at ' + claim : 'checked');
}
save(join(out, 'checked.json'), {proof: hash(join(dir, 'report.json')),
  rejected: ['source_eq1', 'callee_eq2', 'json_matches']});
