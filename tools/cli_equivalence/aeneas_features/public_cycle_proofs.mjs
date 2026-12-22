// Check a coherent early exit against the same claims that authorized the
// real command. Resource loss and unrelated errors cannot satisfy falseClaim.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {withoutLoopSourceProofs} from '../../loop_certificate.mjs';
import {hash, load, read, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6);
const [bundle, stage, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const dir = join(inputs, 'evidence/loops-first'), original = name => join(dir, name);
const report = load(join(inputs, 'report.json')), receipt = load(original('report.json'));
assert.equal(report.cases.loops.evidence.proof, hash(original('report.json')));
assert.equal(receipt.complete, true);
const index = load(original('selection.json')).index;
assert.equal(index, 7);
const cert = read(original('Claims.lean')), doc = load(original('unit.json'));
assert.equal(receipt.hashes.certificate, hash(original('Claims.lean')));
assert.equal(receipt.hashes.document, hash(original('unit.json')));
assert.equal(doc.functions.length, 18);
assert.equal(doc.functions[index].name, 'AuditSource.endless');
assert.deepEqual(doc.functions[index].body[2][2], [['literal', 0]]);
doc.functions[index].body[2][2][0][1] = 2;
const changed = mutateProgramCertificate(cert, index, '⟨0, by decide⟩', '⟨2, by decide⟩',
  '["literal",0]', '["literal",2]');
mkdirSync(out);
// Keep the complete source module and all of its Lean sidecars together.
process.env.LEAN_PATH = dir;
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
const file = name => join(out, name);
for (const ext of ['lean', 'olean']) {
  const name = 'Cycle.' + ext;
  assert.equal(hash(original(name)), receipt.hashes[ext === 'lean' ? 'source' : 'module']);
}
save(file('unit.json'), JSON.stringify(doc));
const coherent = withoutLoopSourceProofs(changed);
for (const [name, proof, claim] of [['Coherent', coherent], ['Forged', changed, 'source_eq7'], ['Stale', cert, 'json_matches']]) {
  const path = save(file(name + '.lean'), proof);
  const result = f.invoke(name, 'lean', [...f.kernel, path], undefined, out, 240000);
  if (claim) falseClaim(result, name, path, claim);
  else requireClosedCompletion(result, proof, name, doc.functions.length, 'callee-only');
}
Object.assign(f.receipt, {document: receipt.hashes.document, original: receipt.hashes.certificate,
  changed: hash(file('unit.json')), complete: true});
f.save();
console.log('Checked coherent early exit, rejected forged cycle and stale bytes');
