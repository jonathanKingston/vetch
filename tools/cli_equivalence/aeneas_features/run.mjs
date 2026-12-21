// Focused local gate. Rebuild from the Rust corpus before loading any output.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {artifacts, hash, load, pair, read, refusal, run, save, success} from '../../cli_parity/checks.mjs';
import {observeInventory} from '../inventory/observe_inventory.mjs';
import {emit} from './emit.mjs';
import {profiles, needsBinary64, refusedByReference} from './profiles.mjs';

assert.equal(process.argv.length, 8, 'expected BUNDLE STAGE SCALAR_UNIT_EMIT REFERENCE SCALAR_RUNTIME NEW_DIRECTORY');
const [bundle, stage, emitter, oracle, scalar, out] = process.argv.slice(2).map(p => resolve(p));
const charon = join(bundle, 'charon');
const translator = join(bundle, 'aeneas');
const corpus = join(import.meta.dirname, '../inventory/features.jsonl');
const exceptions = load(join(import.meta.dirname, '../inventory/exceptions.json'));
const rows = read(corpus).trimEnd().split('\n').map(s => JSON.parse(s));
const inventory = Object.keys(profiles);
assert.equal(inventory.length, 36);
assert.equal(rows.length, 46);
assert.deepEqual(rows.map(row => row.name).sort(),
  [...inventory, ...needsBinary64, ...refusedByReference].sort());
assert.equal(hash(corpus), '9b54b332f3041b45d6bbf5b0dd0a93ec74a1aabcf139d6e5348cdffc5bf7cddc');
const tools = () => ({
  charon: hash(charon), translator: hash(translator), compiler: hash(emitter),
  exporter: hash(join(stage, 'ExportAeneasScalar.olean')), oracle: hash(oracle), scalar: hash(scalar)
});
const identities = tools();
mkdirSync(out);
const history = [];
const cases = {};
const selected = {};
for (const {name, rust, cases: modes} of rows) {
  assert.deepEqual(modes, [['owned']]);
  const id = 'features/' + name + '/owned';
  const dir = join(out, 'features-' + name);
  mkdirSync(dir);
  const src = save(join(dir, 'input.rs'), rust);
  const input = join(dir, 'input.llbc');
  success(run(charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file=' + input, '--', '--crate-name', 'feature_fixture', '--crate-type=lib',
    '--out-dir', dir, '--edition=2024', '-C', 'overflow-checks=on', src]), name);
  const bindings = save(join(dir, 'owned.json'), '{"owned_collections":true}');
  const js = join(dir, 'owned-oracle.mjs');
  const inputHash = hash(input);
  const result = run(oracle, [input, js, bindings], {PATH: ''});
  assert.equal(hash(input), inputHash);
  const reason = exceptions[id]?.[0];
  let reference;
  if (refusedByReference.includes(name)) {
    assert(reason);
    refusal(result, id, 'LLBC emission failed: ' + reason, pair(js));
    reference = {reason};
  } else {
    assert(!reason);
    assert.equal(success(result, id), '');
    assert.equal(result.stderr, '');
    const [code, types] = artifacts(js);
    reference = {js: code.sha256, ts: types.sha256};
  }
  history.push([id, hash(bindings), reference]);
  cases[id] = {source: hash(src), input: inputHash, bindings: hash(bindings), reference};
}
// Use exactly the same ordered oracle fingerprint as inventory/check.mjs.
// This fixes names, modes, JavaScript, declarations and refusal diagnostics.
const fingerprint = createHash('sha256').update(JSON.stringify(history)).digest('hex');
assert.equal(fingerprint, 'dbbed8a42756d30788291040aca97caacf84f5ed828f0a57179ebc884ad1f93a');
save(join(out, 'reference.json'), {identities, fingerprint, cases});

for (const name of inventory) {
  const id = 'features/' + name + '/owned';
  const row = cases[id];
  const dir = join(out, 'features-' + name);
  const input = join(dir, 'input.llbc');
  assert.equal(hash(input), row.input);
  const evidence = emit({profile: profiles[name], input, dir: join(dir, 'proof'), translator, emitter, stage});
  assert.equal(evidence.input, row.input);
  assert.equal(hash(input), row.input);
  save(join(dir, 'evidence.json'), evidence);
  selected[id] = {...row, checked: evidence.checked, receipt: hash(join(dir, 'evidence.json')),
    candidate: {js: evidence.js, ts: evidence.ts}};
  console.log(name, evidence.checked, evidence.js);
}
assert.equal(Object.values(selected).reduce((n, c) => n + c.checked, 0), 37);
assert.deepEqual(tools(), identities);
const {summary, types} = await observeInventory(out, scalar, {cases: selected});
assert.deepEqual(summary, {features: {additionalCalls: 216, histories: 132, cuts: 1080}});
types.check();
const report = {identities, fingerprint, cases: selected, summary, needsBinary64, refusedByReference};
save(join(out, 'report.json'), report);
console.log('Stock Aeneas', inventory.length, summary);
