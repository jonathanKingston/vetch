// Keep the two genuinely different source routes visible. The product
// fixture uses the stock translator directly. Outer transfers and silent
// self-edges use the separately checked Charon projections in the full gate.
import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {fixture} from './audit_fixture.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {checkAeneasLoops, loopNames, loopRequests, normalizeLoopRow, loopArguments} from '../../aeneas_loop_checks.mjs';
import {names as simple} from '../../aeneas_selected_loops_cases.mjs';
import * as combined from '../../aeneas_loop_module_cases.mjs';
import {hash, load, matchPair, read, root, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
assert(['loop_fixture', 'aeneas_loop_fixture'].includes(id));
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const {f, file, emitter, rust, proofs, bin, replay, retain, compare, install} = fixture(id, bundle, build, work, out);
const interpreter = join(bin, 'scalar-unit-check');
install(join(build, 'target/debug/scalar-unit-check'), interpreter);
f.receipt.interpreter = hash(interpreter);
const targets = new Map();
const qualify = name => 'AuditSource.' + name;
const direct = id === 'aeneas_loop_fixture';
const helpers = direct ? {
  calls: ['calls_loop', 'bump'], nested: ['nested_loop0', 'nested_loop0_loop0'],
  snapshot: ['record', 'record_loop'], complex: ['complex_loop', 'build_state']
} : {calls: ['calls_loop', 'advance']};
const extra = n => helpers[n] ?? [n + '_loop'];

function selections(moduleName, selectors, samples) {
  const names = stem => stem === 'module' ? loopNames : [stem];
  const requests = selectors.map((stem, i) =>
    f.exportArgs(moduleName, names(stem).map(qualify), 'Part' + i, []).slice(3));
  f.run('export', 'lean', ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean'),
    '--batch', moduleName, save(file('requests.json'), requests), file('outcomes.json')], undefined, out, 240000);
  assert.deepEqual(load(file('outcomes.json')), selectors.map(() => ({exit_code: 0, error: ''})));
  for (const [i, stem] of selectors.entries()) {
    const base = 'Part' + i, selected = names(stem);
    const doc = file(base + '.json'), cert = file(base + '.lean');
    const roots = selected.map(qualify);
    const declarations = load(doc).functions.map(fn => fn.name);
    const expected = [...new Set(selected.flatMap(n => [n, ...extra(n)]).map(qualify))];
    assert.deepEqual(declarations.slice(0, selected.length), roots);
    assert.deepEqual([...declarations].sort(), expected.sort());
    const kernel = f.invoke('kernel-' + i, 'lean', [...f.kernel, cert], undefined, out, 240000);
    const ledger = requireClosedCompletion(kernel, read(cert), stem, declarations.length);
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
    const manifest = save(file(base + '-selection.json'), {
      roots, exports: selected.map((name, index) => ({name, function: index})), boundary: 'checked_rust_scalars'
    });
    const js = file(base + '.mjs'), repeat = file(base + '-repeat.mjs');
    for (const dest of [js, repeat]) success(run(emitter, ['aeneas', doc, manifest, dest], {PATH: ''}), base);
    matchPair(js, repeat);
    if (samples) {
      const inputs = [], outputs = [];
      for (const [j, row] of samples.rows.entries()) {
        const position = selected.indexOf(loopNames[row[0]]);
        if (position < 0) continue;
        inputs.push([position, ...loopArguments(row)].join(' '));
        outputs.push(samples.answers[j]);
      }
      assert(inputs.length > 0);
      const values = f.run('core-' + i, interpreter, ['aeneas', doc, manifest], inputs.join('\n') + '\n');
      assert.deepEqual(values.trimEnd().split('\n').map(normalizeLoopRow), outputs);
    }
    proofs[stem] = {declarations, document: hash(doc), certificate: hash(cert), manifest: hash(manifest)};
    targets.set(stem, js);
  }
}

if (direct) {
  f.receipt.extraction = f.extract('Probe', 'AuditSource', rust, false, id);
  assert.doesNotMatch(read(file('Probe.lean')), /\b(?:sorry|sorryAx|admit)\b|^\s*(?:axiom|opaque)\s/m);
  const native = file('native'), driver = join(root, 'tools/aeneas_loop_native.rs');
  f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on', driver, '-o', native]);
  const rows = loopRequests();
  const nativeRows = f.run('rows', native, [], rows.map(r => r.join(' ')).join('\n') + '\n');
  const answers = nativeRows.trimEnd().split('\n').map(normalizeLoopRow);
  assert.equal(rows.length, 400);
  assert.equal(answers.length, rows.length);
  f.receipt.native = {driver: hash(driver), answers: hash(file('rows.stdout')), count: rows.length};
  selections('Probe', ['module', ...loopNames], {rows, answers});
  await compare(file('Probe.llbc'), loopNames, targets, api => checkAeneasLoops(api, rows, answers));
} else {
  const group = replay('aeneas_selected_loops', 'simple');
  const full = join(group, 'Full.llbc');
  const outer = replay('verify_aeneas_outer_break', 'outer', full);
  const whole = replay('verify_aeneas_loop_module', 'whole', full);
  const cycle = join(whole, 'single');
  for (const [role, dir] of [['simple', group], ['nested', outer], ['endless', cycle], ['module', whole]]) {
    const receipt = retain(dir);
    assert.equal(receipt.hashes['Full.llbc'], hash(full));
    if (role === 'endless' || role === 'module') assert.deepEqual(receipt.prefix, {dispatches: 1281, rounds: 256});
    if (role !== 'simple') targets.set(role, join(dir, 'aeneas.mjs'));
    proofs[role] = {report: hash(join(dir, 'report.json')), document: receipt.hashes['unit.json'],
      certificate: receipt.hashes['unit.lean']};
  }
  install(join(group, 'Selected.lean'), file('Selected.lean'));
  assert.equal(hash(file('Selected.lean')), hash(join(group, 'Independent.lean')));
  f.run('source', 'lean', [...f.kernel, '-o', file('Selected.olean'), file('Selected.lean')]);
  selections('Selected', simple);
  const native = read(join(whole, 'rows.stdout'));
  assert.equal(native.trimEnd().split('\n').length, 275);
  await compare(full, combined.names, targets, api => assert.deepEqual(combined.check(api, native), combined.expected));
}
