// Distinguish the original CLI selection from the larger private corpus.
// Require a single executable and a disjoint report for every selected row.
import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {artifacts, hash, load, matchPair, save} from '../../cli_parity/checks.mjs';

const early = process.argv[3] === '--before-dispatch';
assert.equal(process.argv.length, early ? 4 : 3, 'expected COMPLETE_POSITIONAL_RUN [--before-dispatch]');
const out = resolve(process.argv[2]);
const command = hash(join(out, 'package/aeneas-emit-js'));
assert.equal(command, load(join(out, 'package/package.json')).sha256);
const refusals = join(out, 'refusals/report.json'), negative = load(refusals);
assert.equal(negative.command, command);
assert.equal(Object.keys(negative.cases).length, 45);
assert.deepEqual(Object.keys(negative.controls).sort(), ['compact', 'lang_item', 'name', 'ordinary', 'readable']);
assert.equal(negative.native, hash(join(out, 'refusals/native-drop')));
const reports = {}, rows = {};
let common, declarations = 0;
const groups = ['application', 'bytes', 'callbacks', 'codecs', 'cycles', 'generics', 'hosts', 'models', 'observers', 'payloads', 'records', 'results', 'scalars', 'words'];
if (!early) groups.push('dispatch');
for (const group of groups) {
  const dir = join(out, group), path = join(dir, 'report.json');
  const r = load(path), ids = Object.keys(r.cases);
  assert.equal(r.complete, true);
  assert.equal(r.command, command);
  const inventory = [...ids, ...r.pending].sort();
  assert.equal(inventory.length, 101);
  assert.equal(new Set(inventory).size, 101);
  const identity = {inventory, reference: r.reference, fingerprint: r.fingerprint, runtime: r.runtime};
  common ??= identity;
  assert.deepEqual(identity, common);
  for (const [id, row] of Object.entries(r.cases)) {
    assert.match(id, /^[a-zA-Z0-9_-]+$/);
    assert(!Object.hasOwn(rows, id));
    const js = join(dir, 'candidate', id + '.mjs');
    assert.deepEqual(artifacts(js), row.output);
    assert.deepEqual(artifacts(join(dir, 'reference', id + '.mjs')), row.reference);
    matchPair(js, join(dir, 'repeat', id + '.mjs'));
    for (const [phase, key] of [['first', 'evidence'], ['second', 'again']]) {
      const proof = join(dir, 'evidence', id + '-' + phase, 'report.json');
      assert.equal(hash(proof), row[key].proof);
      const receipt = load(proof);
      assert.equal(receipt.complete, true);
      assert.equal(receipt.identity.input, row.input);
      assert.equal(receipt.hashes.document, row[key].document);
      assert.deepEqual(receipt.declarations, row[key].declarations);
      declarations += receipt.declarations.length;
    }
    rows[id] = {group, input: row.input, bindings: row.bindings, output: row.output,
      first: row.evidence.proof, second: row.again.proof};
  }
  reports[group] = hash(path);
}
const extraFile = join(out, 'supplement/report.json'), extra = load(extraFile);
assert.equal(extra.command, command);
assert.equal(extra.complete, true);
assert.equal(extra.reference, negative.reference);
const supplemental = Object.keys(extra.cases);
assert.deepEqual(supplemental, ['keywords', 'switch-host', 'switch-wasm32']);
assert.equal(load(join(out, 'switch-browser/receipt.json')).command, command);
assert.equal(load(join(out, 'switch-policy/checked.json')).command, command);
for (const id of supplemental) {
  const item = extra.cases[id];
  const js = join(out, 'supplement/candidate', id + '.mjs');
  assert.deepEqual(artifacts(js), item.output);
  matchPair(js, join(out, 'supplement/repeat', id + '.mjs'));
  for (const [index, mode] of ['candidate', 'repeat'].entries()) {
    const file = join(out, 'supplement/evidence', id + '-' + mode, 'report.json');
    assert.equal(hash(file), item.proofs[index]);
    assert.equal(load(file).identity.input, item.input);
  }
  if (id !== 'keywords') {
    const p = load(join(out, id + '-proofs/checked.json')), r = load(join(out, id + '-controls/checked.json'));
    assert.equal(p.proof, item.proofs[0]);
    assert.equal(r.proof, item.proofs[0]);
    assert.equal(r.module, hash(js));
  }
}
assert.equal(negative.legacy, common.reference);
assert.equal(new Set([...supplemental, ...Object.keys(negative.cases), ...common.inventory]).size, 149);
const pending = common.inventory.filter(n => !Object.hasOwn(rows, n));
const count = Object.keys(rows).length;
assert.equal(count, early ? 99 : 100);
assert.deepEqual(pending, early ? ['original', 'signed_float'] : ['signed_float']);
save(join(out, early ? 'commands-before-dispatch.json' : 'commands.json'), {...common, command, reports, rows, pending, declarations, refusals: hash(refusals), supplement: hash(extraFile)});
console.log('Positional command coverage', Object.keys(rows).length, 'of 101, two independent builds per row');
console.log('Unchecked commands in this comparison', pending);
