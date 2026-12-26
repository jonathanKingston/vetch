// Change a signed AND to OR or duplicate the right input of a generic
// product. Keep the program and its byte witnesses in agreement.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {mutateProgramCertificate, falseClaim} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

const generic = process.argv[2] === '--generic';
if (generic) process.argv.splice(2, 1);
assert.equal(process.argv.length, 5, 'expected [--generic] PROOF_STAGE WORD_EVIDENCE NEW_DIRECTORY');
const [stage, dir, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const receipt = load(join(dir, 'report.json'));
assert.equal(receipt.complete, true);
assert.equal(receipt.policy, generic ? 'generic-module' : 'word-bits');
assert.equal(receipt.names.length, generic ? 14 : 19);
assert.equal(receipt.declarations.length, generic ? 22 : 19);
assert.deepEqual(receipt.names, receipt.declarations.slice(0, receipt.names.length));
const index = receipt.names.indexOf(generic ? 'AuditSource.make_pair' : 'AuditSource.and_i32');
assert(index >= 0);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
for (const [key, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
  module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(join(dir, name)), receipt.hashes[key]);
const cert = read(join(dir, 'Claims.lean')), doc = read(join(dir, 'unit.json'));
const edited = load(join(dir, 'unit.json'));
const selected = edited.functions[index];
assert.equal(selected.name, receipt.names[index]);
let forged;
if (generic) {
  assert.deepEqual(selected.body, ['ret', ['record', 2, [['param', 0], ['param', 1]]]]);
  selected.body[1][2][0][1] = 1;
  forged = mutateProgramCertificate(cert, index, '.param 0)', '.param 1)', '["param",0]', '["param",1]');
} else {
  assert.deepEqual(selected.body, ['ret', ['bit_and', ['param', 0], ['param', 1]]]);
  selected.body[1][0] = 'bit_or';
  forged = mutateProgramCertificate(cert, index, '.word .and ', '.word .or ', '"bit_and"', '"bit_or"');
}
const obligation = 'source_eq' + index;
const omitted = forged.replace(new RegExp('^theorem ' + obligation + '\\b[\\s\\S]*?^#print axioms ' +
  obligation + '\\n', 'm'), '');
assert.notEqual(forged, omitted);
const cases = [
  ['Original', doc, cert, null, 'whole'],
  ['Coherent', JSON.stringify(edited), omitted, null, {kind: 'source-excluded', index}],
  ['Signed', JSON.stringify(edited), forged, obligation],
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
  else requireClosedCompletion(result, proof, label, receipt.declarations.length, mode);
  console.log(label, claim ? 'rejected at ' + claim : 'checked');
}
save(join(out, 'checked.json'), {proof: hash(join(dir, 'report.json')),
  rejected: [obligation, 'json_matches']});
