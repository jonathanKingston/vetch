// Use the original generic workload, its independent native driver and
// the same calls across both whole-module and individual selections.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {check, expected, input, names} from '../../aeneas_generic_module_cases.mjs';
import {hash, root} from '../../cli_parity/checks.mjs';

const methods = (types, trait, name) => types.map(t => t + '.Insts.Generics' + trait + '.' + name);
const sides = methods(['Square', 'Rect'], 'Shape', 'sides');
const area = methods(['Square', 'Rect'], 'Shape', 'area');
const size = methods(['U32', 'Bool'], 'Size', 'size');
const instances = ['_closedInstance0', '_closedInstance1'];

export function genericProfile(stem) {
  const profile = (mode, emit = mode, helpers = []) => ({export: [mode], emit: emit ? [emit] : [], helpers});
  switch (stem) {
    case 'module': return profile('--generic-module', '--generic-module', [...sides, ...instances, ...size, ...area]);
    case 'repeated': return profile('--closed-instances', '--generic-module', [...instances, ...area]);
    case 'pick_bool': case 'pick_i32': case 'pick_u32': return profile('--word-bits');
    case 'swapped_left': case 'swapped_flag': return profile('--copy-projections', null);
    case 'make_pair': return profile('--signed-copy-records');
    case 'sides_total': return profile('--inline-record-calls', null, sides);
    case 'tiles': return profile('--inline-record-calls', null, size);
    default: return profile('--inline-record-calls', null);
  }
}

export function genericRows(f, file, selected, source) {
  assert.deepEqual(selected, names);
  assert.equal(hash(source), hash(join(root, 'tools/generics.rs')));
  const native = file('native');
  f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
    join(root, 'tools/generics_native.rs'), '-o', native]);
  const answers = f.run('answers', native, [], input);
  const lines = input.trimEnd().split('\n');
  const results = answers.trimEnd().split('\n');
  assert.equal(results.length, lines.length);
  assert.equal(lines.length, expected.valid + expected.panics);
  const rows = new Map(names.map(n => [n, []]));
  for (const [i, text] of lines.entries()) {
    const [name, ...params] = text.split(' ');
    const args = params.map(JSON.parse);
    const result = results[i];
    const value = () => {
      if (name !== 'make_pair') return JSON.parse(result);
      const [left, right] = result.split(',').map(Number);
      assert.equal(result, left + ',' + right);
      return {left, right};
    };
    rows.get(name).push({args, expected: result === 'panic' ? {args, failure: ['Error', 'Rust panic']} :
      {args, result: value(), alias: -1}});
  }
  for (const cases of rows.values()) assert(cases.length);
  return {rows, verify(api) { assert.deepEqual(check(api, answers), expected); }};
}

// Pair is the third record in the complete module, but the first and
// only record in its own document. Check the indices before comparing.
export function checkGenericSelection(stem, unit, all, expectedFunctions) {
  if (stem === 'make_pair') {
    const pair = {name: 'AuditSource.Pair', fields: [{name: 'left', ty: 'i32'}, {name: 'right', ty: 'i32'}]};
    assert.deepEqual(unit.records, [pair]);
    assert.deepEqual(all.records[2], pair);
    const at = record => [{name: 'AuditSource.make_pair', parameters: ['i32', 'i32'], result: {record},
      body: ['ret', ['record', record, [['param', 0], ['param', 1]]]]}];
    assert.deepEqual(unit.functions, at(0));
    assert.deepEqual(expectedFunctions, at(2));
    return;
  }
  assert.deepEqual(unit.records ?? [], stem === 'repeated' ? all.records.slice(0, 2) : []);
  assert.deepEqual(unit.functions, expectedFunctions);
}
