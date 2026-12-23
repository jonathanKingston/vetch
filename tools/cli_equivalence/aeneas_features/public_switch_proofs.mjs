// Challenge the private loop link in the same document that supplied
// the public JavaScript. Only the exact designated theorem may fail.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {mutateProgramCertificate, falseClaim} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';
import {names} from '../../llbc_u8_switch_assertions.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE PROOF_DIRECTORY NEW_DIRECTORY');
const [stage, dir, out] = process.argv.slice(2).map(p => resolve(p));
const file = name => join(dir, name);
const receipt = load(file('report.json'));
assert.equal(receipt.complete, true);
assert(['byte-controls32', 'byte-controls64'].includes(receipt.policy));
assert.deepEqual(receipt.names, names.map(n => 'AuditSource.' + n));
assert.deepEqual(receipt.declarations, [...receipt.names, 'AuditSource.looping_loop', 'AuditSource.byte_state_loop']);
assert.equal(receipt.identity.exporter, hash(join(stage, 'ExportAeneasScalar.olean')));
for (const [key, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
  module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(file(name)), receipt.hashes[key]);
const cert = read(file('Claims.lean')), doc = read(file('unit.json'));
const changed = JSON.parse(doc);
assert.equal(doc, JSON.stringify(changed));
assert.deepEqual(changed.functions[4].body, ['call', 'AuditSource.looping_loop',
  [['param', 0], ['param', 1], ['literal', 0]]]);
changed.functions[4].body[2][2][1] = 1;
const edited = JSON.stringify(changed);
const forged = mutateProgramCertificate(cert, 4, '(.literal ⟨0, by decide⟩)', '(.literal ⟨1, by decide⟩)',
  '["literal",0]', '["literal",1]');
const omitted = forged.replace(/^theorem source_eq4\b[\s\S]*?^#print axioms source_eq4\n/m, '');
assert.notEqual(forged, omitted);
const key = 'calls "AuditSource.looping_loop" [Value.byte p0,Value.uint p1,Value.uint p2] = ' +
  '(do return Value.uint (← _root_.AuditSource.looping_loop p0 p1 p2))';
assert.equal(cert.split(key).length, 2);
const callee = cert.replace(key, key.replace('p0 p1 p2', 'p0 p1 p1'));
mkdirSync(out);
const claims = {};
for (const [label, data, proof, claim, mode] of [
  ['Original', doc, cert, null, 'whole'],
  ['Coherent', edited, omitted, null, {kind: 'source-excluded', index: 4}],
  ['Caller', edited, forged, 'source_eq4'],
  ['Callee', doc, callee, 'callee_eq6'],
  ['Stale', edited, cert, 'json_matches'],
]) {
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
  else requireClosedCompletion(result, proof, label, 8, mode);
  claims[label] = {certificate: hash(path), rejected: claim};
  console.log(receipt.policy, label, claim ?? 'checked');
}
save(join(out, 'checked.json'), {proof: hash(file('report.json')), claims});
