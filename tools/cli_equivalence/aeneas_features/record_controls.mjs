// A different in-range field is a coherent document. Changing the byte
// chunks with the operation must not authenticate it against the Rust root.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE RECORD_RUN NEW_DIRECTORY');
const [stage, work, out] = process.argv.slice(2).map(p => resolve(p));
const report = load(join(work, 'records.json'));
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
const row = report.cases['isolated/records_0/a.owned'];
const source = join(work, 'isolated-records_0');
const receipt = join(source, 'evidence.json');
assert.equal(hash(receipt), report.receipts['isolated/records_0']);
const evidence = load(receipt);
const dir = join(source, 'proof');
const json = join(dir, 'unit.json'), proof = join(dir, 'Artifact.lean');
assert.equal(hash(json), evidence.document);
assert.equal(hash(proof), evidence.proof);
assert.equal(hash(join(dir, 'Probe.llbc')), row.input);
const doc = load(json);
assert.deepEqual(doc.functions.map(f => f.name), ['AuditSource.a']);
assert.deepEqual(doc.records[0].fields.map(f => f.name), ['x', 'y']);
assert.deepEqual(doc.functions[0].body, ['ret', ['field', 0, 0, ['param', 0]]]);
const LEAN_PATH = [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter);
mkdirSync(out);
function check(label, text, claim) {
  const path = save(join(out, label + '.lean'), text);
  const result = run('lean', ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true',
    '--root=' + out, path], {LEAN_PATH});
  save(path + '.stdout', result.stdout ?? '');
  save(path + '.stderr', result.stderr ?? '');
  save(path + '.status', {status: result.status, signal: result.signal, error: result.error?.message});
  if (claim) falseClaim(result, label, path, claim);
  else requireClosedCompletion(result, text, label, 1, 'callee-only');
  console.log(label, claim ? 'rejected at ' + claim : 'checked');
}
const forged = mutateProgramCertificate(read(proof), 0,
  '(.field 0 0 (.param 0))', '(.field 0 1 (.param 0))',
  '["field",0,0,["param",0]]', '["field",0,1,["param",0]]');
doc.functions[0].body[1][2] = 1;
save(join(out, 'unit.json'), JSON.stringify(doc));
check('Coherent', withoutSourceProofs(forged));
check('WrongField', forged, 'source_eq0');
check('Stale', read(proof), 'json_matches');
save(join(out, 'checked.json'), {report: hash(join(work, 'records.json')), rejected: ['source_eq0', 'json_matches']});
