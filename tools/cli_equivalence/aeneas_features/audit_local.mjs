// Original scalar-result fixtures. Mutable borrows here are internal to
// the Rust call graph. No public copyback or mutation authority is inferred.
import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import * as promoted from '../../aeneas_promoted_choices_cases.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {hash, load, matchPair, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';
import {fixture} from './audit_fixture.mjs';
import {nativeRows} from './native_scalars.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const profiles = {
  llbc_vector_new_fixture: {empty_words: [], empty_tasks: [], status: []},
  llbc_vec_ctor_owned_fixture: {make_output: ['make_owned']},
  llbc_moved_vector_fixture: {new_model: []},
  llbc_promoted_str_fixture: {run: []},
  llbc_known_none_fixture: {absent: ['add_one']},
  llbc_u8_switch_bridge: {bridge: []},
  llbc_optional_scalar_fixture: {read: ['load'], wrap: ['load'], either: []},
  llbc_moved_slots_fixture: {select: ['open', 'increment', 'with_count', 'fresh']},
  llbc_disjoint_loans_fixture: {run: ['prepare', 'consume']},
  llbc_private_reborrow_fixture: {run: ['forward', 'App.add']},
  llbc_nested_loans_fixture: {run: ['via_parent', 'route'], run_owned: ['route']}
};
assert(Object.hasOwn(profiles, id));
const names = Object.keys(profiles[id]);
const {f, file, emitter, rust, proofs, replay, retain, compare} = fixture(id, bundle, build, work, out);
const targets = new Map();
if (id === 'llbc_promoted_str_fixture') {
  const dir = replay('aeneas_promoted_choices', 'promoted');
  const report = retain(dir);
  assert.equal(report.extraction.rust, hash(rust));
  assert.equal(report.extraction.llbc, hash(join(dir, 'Promoted.llbc')));
  assert.deepEqual(report.result, {valid: 2, malformed: 9});
  proofs.run = {report: hash(join(dir, 'report.json')), document: report.hashes['unit.json'],
    certificate: report.hashes['unit.lean']};
  for (const stem of ['module', 'run']) targets.set(stem, join(dir, 'aeneas.mjs'));
  const native = read(join(dir, 'rows.stdout'));
  await compare(join(dir, 'Promoted.llbc'), names, targets,
    api => assert.deepEqual(promoted.check(api, native), report.result));
} else {
  const source = save(file('input.rs'), read(rust));
  const samples = nativeRows(f, file, read(source), names, id);
  f.receipt.native = hash(file('answers.stdout'));
  f.receipt.extraction = f.extract('Probe', 'AuditSource', source, false, id);
  assert.doesNotMatch(read(file('Probe.lean')), /\b(?:sorry|sorryAx|admit)\b|^\s*(?:axiom|opaque)\s/m);
  const target = id === 'llbc_moved_slots_fixture' ? target64(f, file, 'Probe') : null;
  const flags = target ? ['--fresh-records'] : [];
  const options = target ? [...target.flags, ...flags] : [];
  const selections = names.length === 1 ? names : ['module', ...names];
  const qualify = n => 'AuditSource.' + n;
  const select = stem => stem === 'module' ? names : [stem];
  const requests = selections.map((stem, i) =>
    f.exportArgs('Probe', select(stem).map(qualify), 'Part' + i, options).slice(3));
  f.run('export', 'lean', ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean'),
    '--batch', 'Probe', save(file('requests.json'), requests), file('outcomes.json')], undefined, out, 240000);
  assert.deepEqual(load(file('outcomes.json')), requests.map(() => ({exit_code: 0, error: ''})));
  for (const [i, stem] of selections.entries()) {
    const selected = select(stem), roots = selected.map(qualify);
    const base = 'Part' + i, doc = file(base + '.json'), cert = file(base + '.lean');
    const raw = load(doc), unit = target ? raw.fresh_aeneas_record : raw;
    if (target) {
      assert.deepEqual(Object.keys(raw), ['fresh_aeneas_record']);
      assert.deepEqual(unit.source_target, target.header);
    }
    const helpers = [...new Set(selected.flatMap(n => profiles[id][n]))].map(qualify);
    const declarations = unit.functions.map(fn => fn.name);
    assert.deepEqual(declarations, [...roots, ...helpers]);
    const kernel = f.invoke('kernel-' + i, 'lean', [...f.kernel, cert], undefined, out, 240000);
    const ledger = requireClosedCompletion(kernel, read(cert), stem, declarations.length);
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
    const manifest = save(file(base + '-selection.json'), {roots, boundary: 'checked_rust_scalars',
      exports: selected.map((name, index) => ({name, function: index})),
      ...(target ? {source_artifacts: target.artifacts} : {})});
    const js = file(base + '.mjs'), repeat = file(base + '-repeat.mjs');
    for (const dest of [js, repeat]) success(run(emitter, ['aeneas', doc, manifest, dest, ...flags], {PATH: ''}), base);
    matchPair(js, repeat);
    proofs[stem] = {document: hash(doc), certificate: hash(cert), manifest: hash(manifest), declarations};
    targets.set(stem, js);
    if (names.length === 1) targets.set('module', js);
  }
  f.receipt.rows = [...samples.values()].reduce((n, rows) => n + rows.length, 0);
  await compare(file('Probe.llbc'), names, targets, api => {
    for (const [name, rows] of samples) for (const {args, expected} of rows)
      assert.deepEqual(observe(api[name], args), expected, name);
    // Distinct allocations must remain independent across returns and
    // between fields, including after writes from the JavaScript caller.
    if (api.make_output) {
      const a = api.make_output(7), b = api.make_output(7);
      const vectors = [a.numbers, a.owned.values, b.numbers, b.owned.values];
      assert.equal(new Set(vectors).size, 4);
      a.numbers.push(3);
      a.owned.values.push(5);
      assert.deepEqual(a, {numbers: [3], owned: {tag: 7, values: [5]}});
      assert.deepEqual(b, {numbers: [], owned: {tag: 7, values: []}});
    }
    if (api.new_model) {
      const a = api.new_model(), b = api.new_model();
      a.tasks.push({id: 17});
      assert.deepEqual(b, {tasks: []});
    }
    if (api.empty_words) {
      const words = api.empty_words(), tasks = api.empty_tasks();
      words.push(5);
      tasks.push({title: 'a'});
      assert.deepEqual(words, [5]);
      assert.deepEqual(api.empty_words(), []);
      assert.deepEqual(api.empty_tasks(), []);
    }
    if (target) {
      const left = api.select(true, 2), right = api.select(true, 2);
      assert.notEqual(left, right);
      left.items.push(42);
      assert.deepEqual(right.items, []);
    }
  });
}
