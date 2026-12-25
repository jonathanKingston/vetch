// Fieldless enums stay private. Whole-module and independent selections
// must agree on the helper and on each constructor, including remapped tags.
import assert from 'node:assert/strict';
import {requireEnumCompletion} from '../../aeneas_enum_checks.mjs';

export function enumProfile(id, stem) {
  if (id === 'numeric_enum') {
    if (stem === 'module' || stem === 'register')
      return {export: ['--enum-helpers'], emit: [], helpers: ['Mode.code']};
    return {export: [], emit: [], helpers: []};
  }
  assert.equal(id, 'try_from_enum');
  const flag = '--enum-results';
  const types = stem === 'module' ? ['Mode', 'Remapped'] : [stem === 'classify' ? 'Mode' : 'Remapped'];
  const helpers = types.map(t => t + '.Insts.CoreConvertTryFromU32Tuple.try_from');
  if (types.includes('Remapped')) helpers.push('check_rejection');
  return {export: [flag], emit: [flag], helpers, field: 'aeneas_enum_results'};
}

export function checkEnumKernel(result, certificate, unit, id, stem) {
  if (id === 'numeric_enum' && !['module', 'register'].includes(stem)) {
    assert.deepEqual(unit.enums ?? [], []);
    return;
  }
  const ledger = requireEnumCompletion(result, certificate, unit, stem);
  if (id === 'numeric_enum') {
    assert.deepEqual(unit.enums, [{name: 'AuditSource.Mode', discriminants: [8, 2, 4294967295]}]);
    const decoders = [...ledger.matchAll(/^'AeneasCallsArtifact\.decodePrivateEnum(\d+_\w+)' /gm)];
    assert.deepEqual(decoders.map(m => m[1]), ['0_roundtrip', '0_sound']);
    return;
  }
  const full = [{name: 'AuditSource.Mode', discriminants: [8, 0, 4294967295]},
    {name: 'AuditSource.Remapped', discriminants: [8, 0]}];
  assert.deepEqual(unit.enums, stem === 'module' ? full : [full[Number(stem === 'remapped')]]);
  const facts = [...ledger.matchAll(/^'AeneasCallsArtifact\.(enum_(?:result_)?match\d+)' /gm)];
  assert.deepEqual(facts.map(m => m[1]).sort(),
    unit.enums.flatMap((_, i) => ['enum_match' + i, 'enum_result_match' + i]).sort());
}

// Remapped is enum 1 in the full module and enum 0 in isolation. Only
// rewrite enum references. Input literals, parameter indices, result
// codes and match discriminants must agree without any renumbering.
export function checkEnumSelection(stem, unit, all, expected) {
  if (stem !== 'remapped') {
    assert.deepEqual(unit.functions, expected);
    return;
  }
  assert.deepEqual(unit.enums, [all.enums[1]]);
  const old = value => {
    assert.equal(value, 0);
    return 1;
  };
  const tags = ['enum_literal', 'enum_result_ok', 'enum_result_err', 'match_enum_result', 'match_enum'];
  function map(v) {
    if (Array.isArray(v)) {
      const out = v.map(map);
      if (tags.includes(v[0])) out[1] = old(v[1]);
      return out;
    }
    if (v === null || typeof v !== 'object') return v;
    if (Object.hasOwn(v, 'enum_result')) {
      assert.deepEqual(Object.keys(v), ['enum_result']);
      return {enum_result: old(v.enum_result)};
    }
    return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, map(x)]));
  }
  const body = unit.functions[1].body;
  assert.deepEqual(body[2], ['ret', ['enum_result_ok', 0, ['enum_literal', 0, 0]]]);
  assert.deepEqual(body[3][2], ['ret', ['enum_result_ok', 0, ['enum_literal', 0, 8]]]);
  assert.deepEqual(body[3][3], ['bind', 'unit', ['call', 'AuditSource.check_rejection', [['param', 0]]],
    ['ret', ['enum_result_err', 0]]]);
  assert.deepEqual(map(unit.functions), expected);
}
