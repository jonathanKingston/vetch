import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent, Contracts, hash, load, matchPair, moduleAt, pair, read, run, save, success} from './cli_parity/checks.mjs';
import * as moves from './aeneas_text_moves_cases.mjs';
import * as replacement from './aeneas_literal_replacement_cases.mjs';
import * as projections from './aeneas_text_projections_cases.mjs';

const [, , directory, packagePath, oracle, profile = 'moves'] = process.argv;
assert.ok(process.argv.length === 5 || process.argv.length === 6);
assert.ok(['moves','projections','replacement'].includes(profile));
const [out, pkg, reference] = [directory, packagePath, oracle].map(p => resolve(p));
const {check, names} = {moves, projections, replacement}[profile];
const source = profile === 'moves' ? 'Moves.llbc' : 'Views.llbc';
const llbc = join(pkg, 'llbc-emit-js-standalone');
assert.equal(hash(llbc), load(join(pkg, 'package.json')).standalone);

const file = p => join(out, p);
const proof = load(file('report.json'));
assert.equal(proof.complete, true);
if (profile === 'replacement')
  assert.equal(proof.source, hash('tools/cli_equivalence/returned_views.rs'));
for (const [name, expected] of Object.entries(proof.hashes)) assert.equal(hash(file(name)), expected);
const dir = file('comparison');
mkdirSync(dir);
const types = new Contracts(dir);
const map = Object.fromEntries(names.map(name => [name, name]));
const results = read(file('rows.stdout'));
const artifacts = {};
for (const [key, binary] of [['reference', reference], ['llbc', llbc]]) {
  const js = file(key + '.mjs');
  absent(pair(js));
  success(run(binary, [file(source), js, file('bindings.json')], {PATH: ''}), key);
  if (key === 'reference') matchPair(js, file('legacy.mjs'));
}
const original = await types.surface(file('reference.mjs'), names);
for (const key of ['reference', 'llbc', 'aeneas']) {
  const js = file(key + '.mjs');
  artifacts[key] = pair(js).map(hash);
  if (key !== 'reference') types.compare(original, await types.surface(js, names), map);
  assert.deepEqual(check(await moduleAt(js), results), proof.result);
}
const companions = {};
if (profile === 'projections') {
  assert.deepEqual(Object.keys(proof.companions), projections.names);
  for (const name of projections.names) {
    const d = join(out, name);
    const receipt = join(d, 'report.json');
    assert.equal(hash(receipt), proof.companions[name]);
    const capture = load(receipt);
    assert.equal(capture.complete, true);
    for (const [file, expected] of Object.entries(capture.hashes)) assert.equal(hash(join(d, file)), expected);
    for (const [label, binary] of [['reference', reference], ['llbc', llbc]]) {
      const js = join(d, label + '.mjs');
      absent(pair(js));
      success(run(binary, [join(d, 'Companion.llbc'), js, join(d, 'bindings.json')], {PATH: ''}), label);
      if (label === 'reference') matchPair(js, join(d, 'legacy.mjs'));
    }
    const members = [name, 'plus'];
    const contract = await types.surface(join(d, 'reference.mjs'), members);
    companions[name] = {};
    for (const label of ['reference', 'llbc', 'aeneas']) {
      const js = join(d, label + '.mjs');
      if (label !== 'reference') types.compare(contract, await types.surface(js, members), {[name]: name, plus: 'plus'});
      projections.checkOffset(await moduleAt(js), name, results);
      companions[name][label] = pair(js).map(hash);
    }
  }
}
types.check();
save(file('comparison.json'), {complete: true, reference: hash(reference), llbc: hash(llbc),
  proofReceipt: hash(file('report.json')), artifacts, ...(profile === 'projections' ? {companions} : {}), result: proof.result});
console.log(profile, 'against native Rust, frozen reference, LLBC and Aeneas', proof.result);
