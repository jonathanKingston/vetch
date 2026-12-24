// Run only after run.mjs. Exercise each kind of claim on freshly regenerated inputs.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {delimiter, join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected STAGE FINISHED_RUN NEW_DIRECTORY');
const [stage, work, out] = process.argv.slice(2).map(p => resolve(p));
const report = load(join(work, 'report.json'));
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
mkdirSync(out);

function input(name, roots) {
  const item = report.cases['features/' + name + '/owned'];
  const source = join(work, 'features-' + name);
  const receipt = join(source, 'evidence.json');
  assert.equal(hash(receipt), item.receipt);
  const evidence = load(receipt);
  const dir = join(source, 'proof');
  const json = join(dir, 'unit.json');
  const proof = join(dir, 'Artifact.lean');
  assert.equal(hash(json), evidence.document);
  assert.equal(hash(proof), evidence.proof);
  assert.equal(hash(join(dir, 'Probe.llbc')), item.input);
  assert.deepEqual(load(json).functions.map(f => f.name), roots);
  const LEAN_PATH = [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter);
  function check(label, text, claim, mode) {
    const path = save(join(out, label + '.lean'), text);
    const r = run('lean', ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, path], {LEAN_PATH});
    save(path + '.stdout', r.stdout ?? '');
    save(path + '.stderr', r.stderr ?? '');
    save(path + '.status', {status: r.status, signal: r.signal, error: r.error?.message});
    if (claim) falseClaim(r, label, path, claim);
    else {
      success(r, label);
      requireClosedCompletion(r, text, label, roots.length, mode);
    }
    console.log(label, claim ? 'rejected at ' + claim : 'checked');
  }
  return {check, document: read(json), proof: read(proof)};
}

function replaceOnce(text, before, after) {
  assert.equal(text.split(before).length, 2, before);
  return text.replace(before, after);
}

// The changed branch must have a valid encoding before testing source equality.
const flags = input('bool_and', ['AuditSource.both']);
const before = '["boolean",false]';
const after = '["boolean",true]';
const changed = replaceOnce(flags.document, before, after);
const forged = mutateProgramCertificate(flags.proof, 0, '.boolean false', '.boolean true', before, after);
save(join(out, 'unit.json'), changed);
flags.check('Coherent', withoutSourceProofs(forged), null, 'callee-only');
flags.check('Source', forged, 'source_eq0');
flags.check('Stale', flags.proof, 'json_matches');

// Change only the expected callee result. The caller and helper programs,
// their source equations and all encoding chunks remain unchanged.
const helper = input('singleimport', ['AuditSource.see', 'AuditSource.helper']);
save(join(out, 'helper.json'), helper.document);
const cert = replaceOnce(helper.proof, 'include_str "unit.json"', 'include_str "helper.json"');
helper.check('Original', cert);
const wrong = replaceOnce(cert,
  'calls "AuditSource.helper" [Value.str p0] = (do return Value.boolean (← _root_.AuditSource.helper p0))',
  'calls "AuditSource.helper" [Value.str p0] = (do return Value.boolean false)');
helper.check('Callee', wrong, 'callee_eq1');
save(join(out, 'checked.json'), {report: hash(join(work, 'report.json')),
  rejected: ['source_eq0', 'json_matches', 'callee_eq1']});
