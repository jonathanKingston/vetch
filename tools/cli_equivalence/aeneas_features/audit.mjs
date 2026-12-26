// Focused stock audit. Keep the original configuration and output
// fingerprints as the denominator. A failed child never contributes a row.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, load, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const [bundle, build, work, out] = process.argv.slice(2).map(p => resolve(p));
const original = join(work, 'inventory');
const inventory = load(join(original, 'audit.json'));
assert.equal(createHash('sha256').update(JSON.stringify(inventory)).digest('hex'),
  '9dff05e37f0140ea27026f017ef61f5350b5c75176e7084a078011b31a4765c2');
const reference = new Map(inventory.map(([id, bindings, expected]) => [id, {bindings, expected}]));
assert.equal(reference.size, 512);
const {identities} = load(join(build, 'replay/report.json'));
const cases = {}, reports = {};
mkdirSync(out);
function run(script, ...args) {
  const bin = join(import.meta.dirname, script + '.mjs');
  const result = spawnSync(process.execPath, [bin, ...args], {encoding: 'utf8', maxBuffer: 16 * 1024 * 1024});
  if (result.stdout) process.stdout.write(result.stdout);
  if (result.stderr) process.stderr.write(result.stderr);
  requireProcessSuccess(result, script);
}
function include(name, reportPath, controlsPath) {
  const report = load(reportPath);
  assert.deepEqual(report.identities, identities);
  assert(!Object.hasOwn(reports, name), name);
  if (['tables', 'flow', 'slices'].includes(name)) {
    assert.equal(report.experiment, undefined);
    assert.equal(Object.keys(report.cases).length, report.totals.commands);
  } else {
    assert.equal(report.complete, true);
    assert(Object.keys(report.proofs).length);
  }
  const digest = hash(reportPath);
  if (controlsPath) {
    const controls = load(controlsPath);
    assert(controls.complete && controls.comparison === digest);
  }
  reports[name] = {digest, controls: controlsPath && hash(controlsPath)};
  for (const [key, row] of Object.entries(report.cases)) {
    assert(!Object.hasOwn(cases, key), key);
    assert.deepEqual({bindings: row.bindings, expected: row.reference}, reference.get(key), key);
    cases[key] = name;
  }
}

for (const [suite, control] of [['tables', 'table'], ['flow', 'flow'], ['slices', 'slice']]) {
  const dir = join(out, suite), check = join(out, control + '-controls');
  run('compare_commands', suite, bundle, build, original, dir);
  run(control + '_controls', bundle, build, dir, check);
  include(suite, join(dir, suite + '.json'), join(check, 'report.json'));
}
for (const name of [
  'checked_add', 'unit_fixture', 'bit_ops', 'generated_scalars', 'scalar_conformance', 'wrapping_checked',
  'byte_index', 'guard_order', 'call_frontend_fixture', 'branching',
  'generics', 'record_value_fixture', 'empty_record_fixture', 'aeneas_slice_type_guards', 'signed_float',
  'numeric_enum', 'try_from_enum'
]) {
  const dir = join(out, name);
  run('audit_scalars', name, bundle, build, work, dir);
  const methods = name === 'wrapping_checked';
  const check = join(out, 'method-controls');
  if (methods) run('method_controls', build, dir, check);
  include(name, join(dir, 'report.json'), methods ? join(check, 'report.json') : undefined);
}
for (const [script, inputs] of [
  ['audit_loops', ['aeneas_loop_fixture', 'loop_fixture']],
  ['audit_sums', ['payload_enum', 'result_try']],
  ['audit_local', [
    'llbc_known_none_fixture',
    'llbc_u8_switch_bridge',
    'llbc_optional_scalar_fixture',
    'llbc_moved_slots_fixture',
    'llbc_promoted_str_fixture',
    'llbc_disjoint_loans_fixture',
    'llbc_private_reborrow_fixture',
    'llbc_nested_loans_fixture',
    'llbc_vector_new_fixture',
    'llbc_vec_ctor_owned_fixture',
    'llbc_moved_vector_fixture'
  ]],
  ['audit_effects', [
    'llbc_bounded_vec_traversal_fixture',
    'llbc_conditional_vector_traversal_fixture',
    'llbc_live_view_fixture',
    'llbc_dispatch_prefix_fixture',
    'llbc_set_all_source_fixture',
    'llbc_indexed_removal_source_fixture'
  ]],
  ['audit_terminal', [
    'llbc_private_vector_observation_fixture',
    'llbc_owned_text_fixture',
    'llbc_app_drop_witness_fixture'
  ]]
]) {
  for (const name of inputs) {
    const dir = join(out, name);
    run(script, name, bundle, build, work, dir);
    include(name, join(dir, 'report.json'));
  }
}
const remaining = [...reference.keys()].filter(id => !Object.hasOwn(cases, id));
assert.equal(Object.keys(cases).length, 476);
assert.equal(remaining.length, 36);
const floats = ['module', 'add_f64', 'sub_f64', 'mul_f64', 'div_f64', 'rem_f64', 'neg_f64',
  'less_f64', 'at_least_f64', 'equal_f64', 'different_f64', 'scale',
  'i32_to_f64', 'u32_to_f64', 'f64_to_i32', 'f64_to_u32', 'midpoint', 'make_point'];
assert.deepEqual(remaining, floats.flatMap(name =>
  ['bare', 'owned'].map(mode => 'audit/signed_float/' + name + '.' + mode)));
save(join(out, 'coverage.json'), {identities, reports, cases, remaining});
console.log(Object.keys(cases).length, 'explicit comparisons,', remaining.length, 'outside this replay');
