// Repeat the closed proof checks using the exact public CLI artifacts.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {falseBranch, falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireEnumCompletion} from '../../aeneas_enum_checks.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE OBSERVER_COMMANDS NEW_DIRECTORY');
const [stage, inputs, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const report = load(join(inputs, 'report.json')), checked = {};
assert(report.complete);
for (const [id, index] of [['numeric_enum', 0], ['try_from_enum', 2]]) {
  const dir = join(inputs, 'evidence/' + id + '-first');
  const receipt = load(join(dir, 'report.json'));
  assert.equal(hash(join(dir, 'report.json')), report.cases[id].evidence.proof);
  assert(receipt.complete);
  assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
  for (const [key, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
    module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(join(dir, name)), receipt.hashes[key]);
  const cert = read(join(dir, 'Claims.lean')), doc = read(join(dir, 'unit.json'));
  const before = '["enum_literal",0,4294967295]', after = '["enum_literal",0,8]';
  assert.equal(doc.split(before).length, 2);
  const forged = mutateProgramCertificate(cert, index,
    '.enumLiteral 0 ⟨4294967295,', '.enumLiteral 0 ⟨8,', before, after);
  const folder = join(out, id);
  mkdirSync(folder);
  const edited = save(join(folder, 'unit.json'), doc.replace(before, after));
  const unit = index ? load(edited).aeneas_enum_results : load(edited);
  const kernel = (name, code) => {
    const path = save(join(folder, name + '.lean'), code);
    const LEAN_PATH = [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter);
    const result = run('lean', ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true',
      '--root=' + folder, path], {LEAN_PATH});
    save(path + '.stdout', result.stdout ?? '');
    save(path + '.stderr', result.stderr ?? '');
    save(path + '.status', {status: result.status, signal: result.signal, error: result.error?.message});
    return [result, path];
  };
  const stripped = withoutSourceProofs(forged);
  requireEnumCompletion(kernel('Coherent', stripped)[0], stripped, unit, id, 'callee-only');
  const [bad, path] = kernel('Forged', forged);
  if (index === 0) falseBranch(bad, path, 'changed private constructor',
    /⊢ p0 = true →\s+\(Std\.bind AuditSource\.Mode\.Start\.code [^\n]+ =\s+Std\.bind AuditSource\.Mode\.Stop\.code /);
  else falseClaim(bad, id, path, 'source_eq2');
  const [stale, unchanged] = kernel('Stale', cert);
  falseClaim(stale, id, unchanged, 'json_matches');
  checked[id] = {before: receipt.hashes.document, after: hash(edited), forged: hash(path), source: index};
}
save(join(out, 'checked.json'), checked);
console.log('Two coherent controls, two source refusals and two stale enum documents');
