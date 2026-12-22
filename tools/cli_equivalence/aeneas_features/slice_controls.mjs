import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';
import {hash, load, moduleAt, read, root, save} from '../../cli_parity/checks.mjs';
import {liveSlices} from './slice_histories.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE CLEAN_BUILD SLICE_RUN NEW_DIRECTORY');
const [bundle, build, work, out] = process.argv.slice(2).map(p => resolve(p));
const stage = join(build, 'stage');
const path = join(work, 'slices.json');
const report = load(path);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
assert.equal(hash(join(bundle, 'aeneas')), report.identities.translator);
const live = await liveSlices(report, work);
assert.deepEqual(live, {histories: 56, cuts: 172});

// A changed getter value can survive all the way to the Option match.
function exercise(fn, cut) {
  const trace = [], fault = {};
  const arg = new Proxy({value: 0}, {
    get(target, key) {
      trace.push('get ' + String(key));
      if (trace.length === cut) throw fault;
      return 100 + trace.length;
    },
    getOwnPropertyDescriptor(target, key) {
      trace.push('own ' + String(key));
      if (trace.length === cut) throw fault;
      return Reflect.getOwnPropertyDescriptor(target, key);
    }
  });
  try { return {trace, result: fn(arg)}; }
  catch (e) { assert.equal(e, fault); return {trace, stopped: true}; }
}
let options = 0;
for (const [id, row] of Object.entries(report.cases)) {
  if (row.name !== 'optional_in') continue;
  const mode = id.split('/')[2];
  const base = join(work, 'audit-optional_in', mode + '-');
  const before = (await moduleAt(base + 'oracle.mjs')).optional_in;
  const after = (await moduleAt(base + 'candidate.mjs')).optional_in;
  const expected = exercise(before);
  assert(expected.trace.length > 2);
  assert.equal(expected.result, 100 + expected.trace.length);
  assert.deepEqual(exercise(after), expected);
  for (let i = 1; i <= expected.trace.length; i++) {
    const prefix = exercise(before, i);
    assert.equal(prefix.stopped, true);
    assert.deepEqual(exercise(after, i), prefix);
  }
  // A late malformed getter is an explicit compatibility difference.
  // Never rely on a value that escaped the three earlier reads.
  let reads = 0;
  const invalid = {get value() { return ++reads === 4 ? 'invalid' : 42; }};
  assert.equal(before(invalid), 'invalid');
  assert.equal(reads, 4);
  reads = 0;
  assert.throws(() => after(invalid), {name: 'TypeError', message: 'Invalid Rust value'});
  assert.equal(reads, 4);
  options++;
}
assert.equal(options, 2);

const dir = join(work, 'audit-byte_sum');
const receipt = join(dir, 'evidence.json');
assert.equal(hash(receipt), report.receipts['audit/byte_sum']);
const entry = load(receipt);
assert.equal(entry.checked, 2);
const src = join(dir, 'proof');
for (const [name, key] of [['Artifact.lean', 'proof'], ['unit.json', 'document'], ['selection.json', 'selection'],
  ['Probe.llbc', 'input'], ['Probe.lean', 'source']]) assert.equal(hash(join(src, name)), entry[key]);
assert.deepEqual(load(join(src, 'selection.json')).exports, [{name: 'byte_sum', function: 0}]);
mkdirSync(out);
const file = name => join(out, name);
for (const name of readdirSync(src).filter(n => /^Probe\.(olean|ir)(\.|$)/.test(n)))
  copyFileSync(join(src, name), file(name));
copyFileSync(join(src, 'Artifact.lean'), file('unit.lean'));
copyFileSync(join(src, 'unit.json'), file('unit.json'));
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
// The helper uses a loop invariant. Its certificate checks the source
// expression with 'change', before applying the loop correspondence lemma.
function wrongStep(outcome, path, proof) {
  requireLeanRejection(outcome, 'byte sum step');
  assert.equal(outcome.stderr, '');
  const lines = proof.split('\n');
  const start = lines.findIndex(s => s.startsWith('theorem source_eq1 '));
  const end = lines.indexOf('#print axioms source_eq1');
  assert(start >= 0 && end > start);
  const changes = lines.flatMap((s, i) => i > start && i < end &&
    s.startsWith('  change evalCalls ') ? [i + 1] : []);
  assert.equal(changes.length, 1);
  const errors = outcome.stdout.split('\n').filter(s => s.includes('error:') || s.includes('error('));
  assert.deepEqual(errors, [path + ':' + changes[0] + ":2: error: 'change' tactic failed, pattern"]);
  assert.match(outcome.stdout, /\nis not definitionally equal to target\n/);
  assert.deepEqual(outcome.stdout.split('\n').filter(s => s.includes('sorryAx')).map(s => s.split("'")[1]),
    ['AeneasCallsArtifact.source_eq1']);
  assert.match(outcome.stdout, /^'AeneasCallsArtifact\.json_matches' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]$/m);
}
const proof = read(file('unit.lean'));
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', file('unit.lean')), proof, 'byte sum', 2);
const changed = load(file('unit.json'));
const fn = changed.functions[1];
assert.equal(fn.name, 'AuditSource.byte_sum_loop');
assert.equal(fn.body[0], 'loop');
const step = fn.body[4][3][3][2][3][3][3][3];
assert.deepEqual(step[2], ['add', ['local', 1], ['literal', 1]]);
step[2][2][1] = 2;
const forged = mutateProgramCertificate(proof, 1, '.literal ⟨1,', '.literal ⟨2,', '["literal",1]', '["literal",2]');
const wrong = name => file('changed/' + name);
mkdirSync(file('changed'));
save(wrong('unit.json'), JSON.stringify(changed));
const coherent = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(wrong('Coherent.lean'), coherent)),
  coherent, 'edited step bytes', 2, 'callee-only');
const forgedPath = save(wrong('Forged.lean'), forged);
const outcome = kernel('Forged', forgedPath);
wrongStep(outcome, forgedPath, forged);
for (const edit of [
  {status: 0}, {status: 2}, {signal: 'SIGTERM'}, {error: Error('spawn')},
  {stdout: outcome.stdout + '\nmaximum number of heartbeats reached'},
  {stdout: outcome.stdout.replace(':2: error:', ':9: error:')},
  {stdout: outcome.stdout.replace("'change' tactic failed", 'unexpected tactic failure')},
  {stdout: outcome.stdout.replace('is not definitionally equal', 'is unrelated')},
  {stdout: outcome.stdout.replace("Artifact.json_matches'", "Artifact.other'")}
]) assert.throws(() => wrongStep({...outcome, ...edit}, forgedPath, forged), assert.AssertionError);
const stale = save(wrong('Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale loop document', stale, 'json_matches');
Object.assign(f.receipt, {comparison: hash(path), live, options, stricterLateRefusals: options,
  rejected: ['source_eq1', 'json_matches'], complete: true});
f.save();
