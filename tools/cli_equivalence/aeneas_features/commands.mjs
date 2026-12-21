// Run the two standalone corpora and the independent module selections.
// Their reference order, bindings and outputs are pinned by compareCommands.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, load, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const [bundle, build, work, out] = process.argv.slice(2).map(p => resolve(p));
const stage = join(build, 'stage');
const inventory = join(work, 'inventory');
const {identities} = load(join(build, 'replay/report.json'));
mkdirSync(out);
const reports = {}, cases = {};
function run(script, ...args) {
  const result = spawnSync(process.execPath, [join(import.meta.dirname, script + '.mjs'), ...args],
    {encoding: 'utf8', maxBuffer: 16 * 1024 * 1024});
  if (result.stdout) process.stdout.write(result.stdout);
  if (result.stderr) process.stderr.write(result.stderr);
  requireProcessSuccess(result, script);
}
for (const kind of ['records', 'sequences', 'sums', 'words', 'texts',
  'companions', 'joined', 'replace_module', 'pairs', 'views', 'sections']) {
  const dir = join(out, kind), check = join(out, kind + '-controls');
  run('compare_commands', kind, bundle, build, inventory, dir);
  const path = join(dir, kind + '.json');
  const report = load(path);
  assert.equal(report.experiment, undefined);
  assert.deepEqual(report.identities, identities);
  assert.equal(Object.keys(report.cases).length, report.totals.commands);
  const digest = hash(path);
  let controls;
  if (kind === 'records') {
    run('record_controls', stage, dir, check);
    const receipt = join(check, 'checked.json');
    assert.deepEqual(load(receipt), {report: digest, rejected: ['source_eq0', 'json_matches']});
    controls = hash(receipt);
  } else if (Object.keys(report.cases).every(id => id.startsWith('modules/'))) {
    if (kind === 'sections') run('section_controls', build, dir, check);
    else run('companion_controls', bundle, stage, dir, check);
    const receipt = join(check, 'report.json');
    assert(load(receipt).complete && load(receipt).comparison === digest);
    controls = hash(receipt);
  }
  reports[kind] = {digest, controls};
  for (const [id, row] of Object.entries(report.cases)) {
    assert(!Object.hasOwn(cases, id));
    cases[id] = {kind, bindings: row.bindings, reference: row.reference};
  }
}
const missing = {};
for (const [group, total] of [['isolated', 45], ['extra', 42], ['modules', 153]]) {
  const history = load(join(inventory, group + '.json'));
  const accepted = history.filter(([, , row]) => row.js);
  assert.equal(accepted.length, total);
  missing[group] = [];
  for (const [id, bindings, reference] of accepted) {
    if (Object.hasOwn(cases, id)) {
      assert.equal(cases[id].bindings, bindings);
      assert.deepEqual(cases[id].reference, reference);
    } else missing[group].push(id);
  }
}
assert.equal(Object.keys(cases).length, 216);
const omitted = {
  isolated: ['numbers_0/mixed', 'numbers_1/max', 'numbers_2/truncate'].flatMap(input =>
    ['bare', 'owned'].map(mode => 'isolated/' + input + '.' + mode)),
  extra: ['extra/signed_rem/owned', 'extra/signed_rem/bare', 'extra/signed_of/owned'],
  modules: ['with_signed_of', 'with_signed_rem', 'mix_signed_of_signed_x', 'mix_complex_opt_signed_of',
    'all_signed'].flatMap(source => ['all', 'first', 'last'].map(mode => 'modules/' + source + '/' + mode))
};
for (const group of Object.keys(missing)) assert.deepEqual([...missing[group]].sort(), omitted[group].sort());
save(join(out, 'coverage.json'), {identities, reports, cases, missing});
console.log('Stock commands checked across the standalone and module inventories', Object.keys(cases).length);
