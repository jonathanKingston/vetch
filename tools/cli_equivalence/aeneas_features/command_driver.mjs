// Use the independent frozen command inputs. The prior LLBC candidate
// outputs and the reference JS never enter Aeneas extraction or emission.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {constants, copyFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {artifacts, hash, load, moduleAt, pair, read, run, save, success} from '../../cli_parity/checks.mjs';
import {observeInventory} from '../inventory/observe_inventory.mjs';
import {isolated} from '../inventory/isolated_calls.mjs';
import {calls, observe} from '../module_link/vectors.mjs';

export async function compareCommands({suite, profiles, bundle, build, inventory, out, expected, compile, experiment, inputs = {}}) {
  const stage = join(build, 'stage');
  const oracle = join(build, 'target-reference/debug/llbc-emit-js');
  const emitter = join(build, 'target/debug/scalar-unit-emit');
  const translator = join(bundle, 'aeneas');
  const scalar = join(stage, 'scalar.mjs');
  const snapshot = load(join(inventory, 'report.json'));
  const identities = () => ({
    oracle: hash(oracle), compiler: hash(emitter), translator: hash(translator), scalar: hash(scalar),
    charon: hash(join(bundle, 'charon')), exporter: hash(join(stage, 'ExportAeneasScalar.olean'))
  });
  const initial = identities();
  const stock = load(join(build, 'replay/report.json'));
  const controls = load(join(build, 'controls/checked.json'));
  assert.deepEqual(controls.rejected, ['source_eq0', 'json_matches', 'callee_eq1']);
  assert.equal(controls.report, hash(join(build, 'replay/report.json')));
  assert.deepEqual(initial, stock.identities);
  assert.equal(snapshot.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
  assert.equal(snapshot.charon, initial.charon);
  const pins = {
    audit: ['412ff9abcca53dc9326d3f1f89fb8502cc2993bb9e25e44c066883ce822786ff',
      '9dff05e37f0140ea27026f017ef61f5350b5c75176e7084a078011b31a4765c2'],
    modules: ['0773789f252a3e2e4fb8c02f6e4ff7f9adb5fec0d76182292cb503be3d78042b',
      '22b30a9e9ee5d2d41fbcba914b794006515911246dfc5d65d91442c4123cf60d'],
    isolated: ['580f8ee754b09e03b2c0089a511f5b239770b0e1555078442381d889e2304bb8',
      '159b6a7b7c53fcbaa88e15648da440040f5ff4d8d1d9f68defca44b70535ffb9'],
    extra: ['16b8655b24a789f9e89a79535dfdf0a8f5dfe9c6e5eba887da0a4125b1ed9b7e',
      '76f722acadf960d4883c5a35e7943416cb314c642f3766643371d865163a298c']
  };
  const copy = (a, b) => copyFileSync(a, b, constants.COPYFILE_EXCL);
  const cases = {}, receipts = {};
  mkdirSync(out);
  for (const [group, selection] of Object.entries(profiles)) {
    const corpus = join(import.meta.dirname, '../inventory', group + '.jsonl');
    const [sourceHash, ordered] = pins[group];
    assert.equal(hash(corpus), sourceHash);
    const sources = read(corpus).trimEnd().split('\n').map(row => JSON.parse(row));
    const history = load(join(inventory, group + '.json'));
    assert.equal(createHash('sha256').update(JSON.stringify(history)).digest('hex'), ordered);
    for (const [slug, profile] of Object.entries(selection)) {
      const key = group + '/' + slug;
      const name = group + '-' + slug;
      const dir = join(out, name);
      const input = join(dir, 'input.llbc');
      const previous = join(inventory, name);
      const rows = history.filter(([id,, ref]) => id.startsWith(key + '/') && ref.js);
      assert(rows.length, key);
      const source = sources.find(row => row.name === slug);
      assert.equal(read(join(previous, 'input.rs')), source.rust);
      mkdirSync(dir);
      copy(scalar, join(dir, 'scalar.mjs'));
      const rust = save(join(dir, 'input.rs'), source.rust);
      const crate = ['isolated', 'audit'].includes(group) ? slug : 'example';
      success(run(join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
        '--no-dedup-serialized-ast', '--dest-file=' + input, '--', '--crate-name', crate,
        '--crate-type=lib', '--out-dir', dir, '--edition=2024', '-C', 'overflow-checks=on', rust]), key);
      const original = hash(input);
      const module = group === 'modules';
      // A one-root scalar ABI has no ownership setting. Prove the one
      // selection, then compare all original flags and output pairs.
      if (group === 'audit') {
        assert.equal(profile.name, slug);
        assert.deepEqual(rows.map(([id]) => id), source.cases.map(([mode]) => key + '/' + mode));
        assert(rows.every(([, , ref]) => ref.js === rows[0][2].js && ref.ts === rows[0][2].ts));
      }
      const requests = module ? profile : {owned: profile};
      if (module) assert.deepEqual(Object.keys(requests), rows.map(([id]) => id.split('/')[2]));
      const results = {};
      for (const [stem, selected] of Object.entries(requests)) {
        const proof = join(dir, module ? 'proof-' + stem : 'proof');
        const evidence = compile({profile: selected, input, dir: proof, translator, emitter, stage, stem});
        assert.equal(hash(input), original);
        assert.equal(evidence.input, original);
        results[stem] = evidence;
      }
      receipts[key] = hash(save(join(dir, 'evidence.json'), module ? results : results.owned));
      for (const [id, bindings, reference] of rows) {
        const mode = id.split('/')[2];
        const stem = module ? mode : 'owned';
        const selected = requests[stem];
        const names = selected.names ?? [selected.name];
        const candidate = {js: results[stem].js, ts: results[stem].ts};
        const config = mode + '.json';
        copy(join(previous, config), join(dir, config));
        const flags = join(dir, config);
        assert.equal(hash(flags), bindings);
        const result = join(dir, mode + '-oracle.mjs');
        const check = run(oracle, [input, result, flags], {PATH: ''});
        assert.equal(success(check, id), '');
        assert.equal(check.stderr, '');
        assert.equal(hash(input), original);
        assert.equal(hash(flags), bindings);
        assert.deepEqual(artifacts(result).map(x => x.sha256), [reference.js, reference.ts]);
        if (group === 'audit') {
          const [root, policy] = mode.split('.');
          assert(['owned', 'bare'].includes(policy));
          assert(['module', selected.name].includes(root));
          assert.deepEqual(load(flags), {owned_collections: policy === 'owned',
            ...(root === 'module' ? {} : {export_only: names})});
        }
        if (module) {
          const flags = load(join(dir, config));
          assert.deepEqual(flags, {owned_collections: true, ...(mode === 'all' ? {} : {export_only: names})});
        } else if (mode !== 'owned') {
          for (const [i, path] of pair(join(dir, mode + '-candidate.mjs')).entries())
            copy(pair(join(dir, 'owned-candidate.mjs'))[i], path);
        }
        cases[id] = {source: hash(rust), input: original, bindings, reference, candidate,
          ...(module ? {names} : {name: profile.name})};
      }
      console.log(key, rows.length, receipts[key]);
    }
  }
  assert.deepEqual(identities(), initial);
  const {summary, types} = await observeInventory(out, scalar, {cases});
  const comparisons = Object.fromEntries(Object.keys(profiles).map(key => [key, 0]));
  for (const [id, row] of Object.entries(cases)) {
    const [group, slug, mode] = id.split('/');
    const fn = side => join(out, group + '-' + slug, mode + '-' + side + '.mjs');
    const before = fn('oracle'), after = fn('candidate');
    const names = row.names ?? [row.name];
    const rename = Object.fromEntries(names.map(name => [name, name]));
    types.compare(await types.surface(before, names), await types.surface(after, names), rename);
    const a = await moduleAt(before), b = await moduleAt(after);
    assert.deepEqual(Object.keys(a), [...names].sort());
    assert.deepEqual(Object.keys(b), Object.keys(a));
    for (const name of names) {
      const vectors = inputs[group] ?? (group === 'isolated' ? isolated : calls);
      assert(Object.hasOwn(vectors, name), name);
      const args = vectors[name];
      assert(args?.length, name);
      for (const values of args) {
        const expected = observe(a[name], values);
        if (expected.failure) assert.deepEqual(expected.failure, ['Error', 'Rust panic']);
        assert.deepEqual(observe(b[name], values), expected, id);
        comparisons[group]++;
      }
    }
  }
  types.check();
  const totals = {sources: Object.keys(receipts).length, commands: Object.keys(cases).length, comparisons, summary};
  assert.deepEqual(totals, expected);
  console.log('Aeneas ' + suite, totals);
  save(join(out, suite + '.json'), {identities: initial, experiment, totals, receipts, cases});
}
