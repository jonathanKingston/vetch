// These three requests are outside the 101 valid historical commands.
// Keep the older failures visible while checking current positive behavior.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, mkdirSync, readFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {artifacts, Contracts, hash, load, matchPair, moduleAt, pair, read, refusal, root, run,
  save, success} from '../../cli_parity/checks.mjs';
import {cases, checkBoundary, checkRows, names} from '../../llbc_u8_switch_assertions.mjs';
import {checkMutations} from '../../llbc_u8_switch_mutations.mjs';

assert.equal(process.argv.length, 6, 'expected PACKAGE CLI_WORK AUDIT_BUILD NEW_DIRECTORY');
const [pkg, work, build, out] = process.argv.slice(2).map(p => resolve(p));
const exe = join(pkg, 'aeneas-emit-js'), pins = load(join(pkg, 'package.json'));
const legacy = join(work, 'target-reference/debug/llbc-emit-js');
const current = join(work, 'bin/llbc-emit-js');
const prior = load(join(work, 'equivalence/report.json')), reviewed = load(join(work, 'reviewed/report.json'));
assert.equal(prior.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
assert.equal(hash(legacy), prior.legacy);
assert.equal(hash(exe), pins.sha256);
assert.deepEqual(prior.invalidLegacy.map(r => r.id), ['keywords', 'partial']);
const report = {command: pins.sha256, reference: prior.reference, current: hash(current), cases: {}};
mkdirSync(out);
for (const group of ['reference', 'candidate', 'repeat', 'evidence', 'controls']) mkdirSync(join(out, group));
const scalar = join(work, 'inputs/scalar.mjs');
copyFileSync(scalar, join(out, 'reference/scalar.mjs'));
report.scalar = hash(scalar);
const types = new Contracts(out), rows = cases();
assert.equal(rows.length, 2560);
const native = join(out, 'switch-native');
success(run('rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/llbc_u8_switch_native.rs'), '-o', native]), 'native switch');
const answers = success(spawnSync(native, [], {encoding: 'utf8', timeout: 30000,
  input: rows.map(({name, args}) => [name, ...args].join(' ')).join('\n') + '\n'}), 'native oracle');
assert.equal(answers, rows.map(r => r.expected).join('\n') + '\n');
report.native = hash(native);
const wasm = join(work, 'public/control.wasm');
const control = (await WebAssembly.instantiate(readFileSync(wasm), {})).instance.exports;
report.wasm = hash(wasm);
for (const id of ['keywords', 'switch-host', 'switch-wasm32']) {
  const keyword = id === 'keywords', wasm32 = id === 'switch-wasm32';
  const row = prior.cases[id], [a,, b, ...extra] = row.reference.argv;
  assert.deepEqual(extra, []);
  for (const p of [a, b]) assert(p.startsWith('run/'));
  const src = join(work, a.slice(4)), cfg = join(work, b.slice(4));
  const expected = [row.input, row.bindings];
  assert.deepEqual([hash(src), hash(cfg)], expected);
  const dir = join(out, 'controls', id);
  mkdirSync(dir);
  const path = mode => join(out, mode, id + '.mjs');
  const reference = path('reference'), candidate = path('candidate');
  const before = run(legacy, [src, reference, cfg], {PATH: ''});
  const ports = keyword ? ['default', 'class'] : names;
  if (keyword) {
    assert.equal(success(before, id), '');
    assert.deepEqual(artifacts(reference), row.reference.artifacts);
    assert.deepEqual(load(cfg).exports, {update_count: 'default', update_mut: 'class'});
  } else {
    assert.equal(row.reference.refused, 'boundary: unsupported owned value');
    refusal(before, id, 'LLBC emission failed: ' + row.reference.refused, pair(reference));
    const base = reviewed.currentBytes[id];
    assert.deepEqual(expected, base.inputs);
    assert.equal(report.current, base.compiler);
    assert.equal(success(run(current, [src, reference, cfg], {PATH: ''}), id), '');
    assert.deepEqual(artifacts(reference), base.current);
    assert.deepEqual(load(cfg), {owned_collections: true, readable_locals: true, export_only: names});
    assert.equal(load(src).translated.files[0].contents, read(join(root, 'tools/llbc_u8_switch_fixture.rs')));
    const direct = join(build, 'dispatch/scalar-unit-emit');
    const spec = save(join(dir, 'selection.json'), {roots: names, boundary: 'checked_rust_scalars',
      exports: names.map((name, i) => ({name, function: i}))});
    let valid = 0;
    const total = checkMutations(load(src), (label, data, reason) => {
      const input = save(join(dir, label + '.llbc'), data);
      const dest = join(dir, label + '.mjs'), proof = join(dir, label + '-proof');
      if (!reason) {
        // The second synthetic LLBC control inserts an unannotated loop.
        // It is a graph validator input, never a new Rust extraction.
        assert.equal(success(run(direct, ['llbc', input, spec, dest]), label), '');
        artifacts(dest);
        valid++;
        return;
      }
      refusal(run(exe, [input, dest, cfg], {VETCH_AENEAS_EVIDENCE: proof, PATH: ''}),
        label, 'Aeneas emission failed: ' + reason, [...pair(dest), proof]);
    });
    assert.equal(total, 28);
    assert.equal(valid, 2);
  }
  const proofs = [];
  for (const mode of ['candidate', 'repeat']) {
    const dir = join(out, 'evidence', id + '-' + mode);
    const result = run(exe, [src, path(mode), cfg], {VETCH_AENEAS_EVIDENCE: dir, PATH: ''});
    assert.equal(success(result, id), '');
    assert.equal(result.stderr, '');
    const receipt = load(join(dir, 'report.json'));
    assert.equal(receipt.complete, true);
    assert.equal(receipt.identity.input, row.input);
    assert.equal(receipt.policy, keyword ? 'scalar' : wasm32 ? 'byte-controls32' : 'byte-controls64');
    for (const key of ['exporter', 'lean', 'translator', 'worker', 'driver']) assert.equal(receipt.identity[key], pins[key]);
    assert.deepEqual(receipt.declarations, (keyword ? ['update_count', 'update_mut', 'Counter.update'] :
      [...names, 'looping_loop', 'byte_state_loop']).map(name => 'AuditSource.' + name));
    for (const [key, file] of Object.entries({source: 'Probe.lean', document: 'unit.json', certificate: 'Claims.lean'}))
      assert.equal(hash(join(dir, file)), receipt.hashes[key]);
    proofs.push(hash(join(dir, 'report.json')));
  }
  matchPair(candidate, path('repeat'));
  const oracle = keyword ? join(work, 'reviewed/dist/keywords.mjs') : reference;
  if (keyword) assert.deepEqual(artifacts(oracle), reviewed.paired.keywords);
  types.compare(await types.surface(oracle, ports), await types.surface(candidate, ports),
    Object.fromEntries(ports.map(n => [n, n])));
  const old = await moduleAt(reference), actual = await moduleAt(candidate);
  if (keyword) {
    for (const name of ports) for (const n of [0, 1, 9, 10, 11, 0xffffffff]) for (const b of [true, false])
      assert.equal(actual[name](n, b), old[name](n, b));
  } else {
    for (const api of [old, actual]) {
      checkRows(api, rows, wasm32 ? control : null);
      checkBoundary(api);
    }
  }
  assert.deepEqual([hash(src), hash(cfg)], expected);
  report.cases[id] = {input: row.input, bindings: row.bindings, reference: artifacts(reference),
    output: artifacts(candidate), proofs, comparisons: keyword ? 24 : rows.length, rejected: keyword ? 0 : 28};
  console.log('Checked', id, report.cases[id].comparisons, 'comparisons');
}
types.check();
save(join(out, 'report.json'), {...report, complete: true});
