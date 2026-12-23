// Check the generated document and challenge the call order in both
// the exact source theorem and the resolver. A process failure cannot
// satisfy falseClaim.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate} from '../../aeneas_certificate.mjs';
import {replaceUnique} from '../../record_rejection_checks.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE HOST_COMMANDS NEW_DIRECTORY');
const [stage, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const report = load(join(inputs, 'report.json'));
assert.equal(report.complete, true);
const dir = join(inputs, 'evidence/typed_host-false-first');
const path = name => join(dir, name);
const receipt = load(path('report.json'));
assert.equal(receipt.complete, true);
assert.equal(hash(path('report.json')), report.cases['typed_host-false'].evidence.proof);
assert.equal(receipt.policy, 'hosted-values');
assert.equal(receipt.identity.exporter, hash(join(stage, 'ExportAeneasScalar.olean')));
assert.equal(receipt.identity.input, hash(path('Probe.llbc')));
for (const [k, file] of Object.entries({document: 'unit.json', certificate: 'Claims.lean',
  source: 'Probe.lean', module: 'Probe.olean'})) assert.equal(receipt.hashes[k], hash(path(file)));
const doc = load(path('unit.json')), cert = read(path('Claims.lean')), raw = read(path('unit.json'));
assert.equal(JSON.stringify(doc), raw);
assert.equal(doc.functions[2].name, 'AuditSource.evaluation_order');
const operand = doc.functions[2].body[3][2][2][0];
assert.deepEqual(operand, ['literal', 8]);
operand[1] = 10;
const forged = mutateProgramCertificate(cert, 2, '.literal ⟨8,', '.literal ⟨10,', '["literal",8]', '["literal",10]');
const coherent = forged.replace(/^theorem source_eq2\b[\s\S]*?^#print axioms source_eq2\n/m, '');
assert.notEqual(coherent, forged);
const wrong = replaceUnique(cert, '← _root_.AuditSource.mark h0)', '← _root_.AuditSource.mark 0#u32)', 'mark');
mkdirSync(out);
const checked = {};
for (const [label, data, proof, claim, mode] of [
  ['Original', raw, cert, null, 'whole'],
  ['Coherent', JSON.stringify(doc), coherent, null, {kind:'source-excluded', index:2}],
  ['WrongTag', JSON.stringify(doc), forged, 'source_eq2'],
  ['Stale', JSON.stringify(doc), cert, 'json_matches'],
  ['WrongMark', raw, wrong, 'source_eq2'],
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
  else requireClosedCompletion(result, proof, label, 4, mode);
  checked[label] = {claim, proof: hash(file), document: hash(join(folder, 'unit.json'))};
  console.log(label, claim ? 'refused at ' + claim : 'checked');
}
save(join(out, 'report.json'), {receipt: hash(path('report.json')), checked});
