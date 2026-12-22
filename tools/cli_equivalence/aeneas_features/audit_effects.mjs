// Use each existing checked source role, including its negative controls.
// The original compiler runs only as a differential oracle.
import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {fixture} from './audit_fixture.mjs';
import {hash, read} from '../../cli_parity/checks.mjs';
import {checkedSuite} from './audit_checked.mjs';
import * as copy from '../../aeneas_live_copy_cases.mjs';
import * as selection from '../../aeneas_live_selection_cases.mjs';
import * as dispatch from '../../aeneas_scalar_dispatch_cases.mjs';
import * as map from '../../aeneas_boolean_map_cases.mjs';
import * as edits from '../../aeneas_indexed_edits_cases.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const roles = new Map([
  ['llbc_bounded_vec_traversal_fixture', ['live_copy', copy, 'Pristine']],
  ['llbc_conditional_vector_traversal_fixture', ['live_copy', selection, 'Pristine', '--filtered']],
  ['llbc_live_view_fixture', ['live_copy', selection, 'Pristine', '--second-source']],
  ['llbc_dispatch_prefix_fixture', ['scalar_dispatch', dispatch, 'Dispatch']],
  ['llbc_set_all_source_fixture', ['boolean_map', map, 'MapSource']],
  ['llbc_indexed_removal_source_fixture', ['indexed_edits', edits, 'Pristine']]
]);
assert(roles.has(id));
const [script, suite, source, ...options] = roles.get(id);
const ctx = fixture(id, bundle, build, work, out);
const {rust, proofs, compare} = ctx;
const negatives = suite === edits ? edits.names.map(n => 'target-' + n)
  : ['ordinary', suite === dispatch ? 'observer' : 'target'];
const {path: artifact, report} = checkedSuite(ctx, bundle, script, negatives, {options});
assert.equal(report.extraction.rust, hash(rust));
assert.equal(report.extraction.llbc, hash(artifact(source + '.llbc')));
assert.deepEqual(report.result, suite.expected);
assert.equal(report.refusals.export, negatives.length);
proofs[script] = {report: hash(artifact('report.json')), result: report.result, refusals: report.refusals,
  stricterLateRefusals: report.stricterLateRefusals ?? 0};
const targets = new Map();
const main = artifact('aeneas.mjs');
if (suite !== map) targets.set('module', main);
for (const name of suite.names) targets.set(name, suite === edits ? artifact(name + '.mjs') : main);
const native = read(artifact('rows.stdout'));
await compare(artifact(source + '.llbc'), suite.names, targets, (api, legacy) => {
  assert.deepEqual(suite.check(api, native), suite.expected);
  suite.lateInvalid?.(api, legacy);
});
