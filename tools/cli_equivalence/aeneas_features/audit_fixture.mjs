// Replay the fixed selections against a separately built original emitter.
// Keep the unchanged input, the source proof directory and the emitted pair
// linked even when the original binding requests just one public root.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {Contracts, artifacts, hash, load, moduleAt, read, root, run, success}
  from '../../cli_parity/checks.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {legacyReference} from '../../aeneas_legacy_reference.mjs';

export function fixture(id, bundle, build, work, out) {
  const stage = join(build, 'stage');
  const scalar = join(stage, 'scalar.mjs');
  const file = name => join(out, name);
  const oracle = join(build, 'target-reference/debug/llbc-emit-js');
  const emitter = join(build, 'target/debug/scalar-unit-emit');
  const identity = () => ({
    oracle: hash(oracle), compiler: hash(emitter), translator: hash(join(bundle, 'aeneas')),
    scalar: hash(scalar), charon: hash(join(bundle, 'charon')), exporter: hash(join(stage, 'ExportAeneasScalar.olean'))
  });
  const identities = identity();
  const stock = join(build, 'replay/report.json');
  assert.deepEqual(load(stock).identities, identities);
  assert.deepEqual(load(join(build, 'controls/checked.json')),
    {report: hash(stock), rejected: ['source_eq0', 'json_matches', 'callee_eq1']});
  const corpus = join(import.meta.dirname, '../inventory/audit.jsonl');
  assert.equal(hash(corpus), '412ff9abcca53dc9326d3f1f89fb8502cc2993bb9e25e44c066883ce822786ff');
  const [{original, cases: commands}] = read(corpus).trimEnd().split('\n').map(JSON.parse).filter(r => r.name === id);
  const rust = join(root, 'tools', id + '.rs');
  assert.equal(hash(rust), original);
  assert.equal(hash(join(work, 'reference/tools', id + '.rs')), original);
  const history = load(join(work, 'inventory/audit.json'));
  assert.equal(createHash('sha256').update(JSON.stringify(history)).digest('hex'),
    '9dff05e37f0140ea27026f017ef61f5350b5c75176e7084a078011b31a4765c2');
  const prefix = 'audit/' + id + '/';
  const rows = history.filter(([key]) => key.startsWith(prefix));
  assert.deepEqual(rows.map(([key]) => [key.slice(prefix.length)]), commands);
  const cases = {}, proofs = {};
  mkdirSync(out);
  const bin = file('bin');
  mkdirSync(bin);
  const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
  const pins = new Map();
  function install(path, dest) {
    copyFileSync(path, dest);
    pins.set(dest, hash(path));
    assert.equal(hash(dest), pins.get(dest));
  }
  install(scalar, file('scalar.mjs'));
  // Only the differential calls can resolve the archived compiler.
  install(oracle, legacyReference(bin));
  install(emitter, join(bin, 'scalar-unit-emit'));

  const types = new Contracts(out);
  function replay(script, name, ...extras) {
    const dir = file(name);
    f.run(name, process.execPath, [join(root, 'tools', script + '.mjs'), stage, bundle, bin, dir, scalar, ...extras],
      undefined, root, 900000);
    return dir;
  }
  function retain(dir) {
    const path = join(dir, 'report.json');
    const report = load(path);
    assert.equal(report.complete, true);
    for (const [name, digest] of Object.entries(report.hashes)) {
      const artifact = join(dir, name);
      assert.equal(hash(artifact), digest);
      pins.set(artifact, digest);
    }
    pins.set(path, hash(path));
    return report;
  }
  async function compare(llbc, names, targets, check) {
    const source = hash(llbc);
    const singles = new Map(), originals = new Map();
    for (const [key, bindings, reference] of rows) {
      const mode = key.slice(prefix.length);
      const [stem, policy] = mode.split('.');
      const selected = stem === 'module' ? names : [stem];
      const config = file(mode + '.json');
      install(join(work, 'inventory/audit-' + id, mode + '.json'), config);
      assert.equal(hash(config), bindings);
      assert.deepEqual(load(config), {owned_collections: policy === 'owned',
        ...(stem === 'module' ? {} : {export_only: selected})});
      const legacy = file(mode + '.mjs');
      const result = run(oracle, [llbc, legacy, config], {PATH: ''});
      assert.equal(success(result, key), '');
      assert.equal(result.stderr, '');
      assert.equal(hash(llbc), source);
      assert.deepEqual(artifacts(legacy).map(v => v.sha256), [reference.js, reference.ts]);
      const js = targets.get(stem);
      assert(js, key);
      types.compare(await types.surface(legacy, selected), await types.surface(js, selected),
        Object.fromEntries(selected.map(n => [n, n])));
      const candidate = await moduleAt(js), old = await moduleAt(legacy);
      if (stem === 'module') {
        check(old, true);
        check(candidate, false);
      } else {
        if (!singles.has(policy)) {
          singles.set(policy, {});
          originals.set(policy, {});
        }
        singles.get(policy)[stem] = candidate[stem];
        originals.get(policy)[stem] = old[stem];
      }
      cases[key] = {bindings, reference, candidate: artifacts(js), stem};
    }
    // Reuse the unchanged whole-interface checks with one function from
    // each single-export module. The actual module surfaces were checked above.
    for (const [policy, api] of singles) {
      check(originals.get(policy), true);
      check(api, false);
    }
    assert.equal(Object.keys(cases).length, commands.length);
    assert.deepEqual(new Set(targets.keys()), new Set(commands.map(([m]) => m.split('.')[0])));
    types.check();
    for (const [path, digest] of pins) assert.equal(hash(path), digest);
    assert.equal(hash(rust), original);
    assert.equal(hash(llbc), source);
    assert.deepEqual(identity(), identities);
    Object.assign(f.receipt, {identities, original, source, proofs, cases, complete: true});
    f.save();
    console.log(id, rows.length, 'reference commands,', new Set(targets.values()).size, 'distinct Aeneas modules');
  }
  return {f, file, bin, emitter, rust, proofs, stage, replay, retain, compare, install};
}
