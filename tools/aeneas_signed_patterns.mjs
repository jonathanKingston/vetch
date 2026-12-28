// Lean's matcher gets stuck on IScalar.mk (-n). A canonical unsigned
// residue denotes the same BitVec 32. Restrict this repair to the literal
// tokens, retaining the raw module and the equality for every changed tag.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';

export function signedPatterns(source, input) {
  assert.equal(input.charon_version, '0.1.343');
  assert.equal(input.translated.preset, 'Aeneas');
  assert.equal(input.has_errors, false);
  const switches = llbcDecls(input.translated.fun_decls).flatMap(d => d?.body?.Structured?.body?.statements ?? [])
    .map(s => s.kind.Switch).filter(Boolean);
  assert.equal(switches.length, 1);
  const [{data, branches}] = switches;
  const i32 = {Untagged: {Scalar: {Integer: {Signed: 'I32'}}}};
  const [place] = data.scrutinee.Value.Copy;
  assert.deepEqual(place.kind, {Local: 1});
  assert.deepEqual(place.ty, i32);
  assert.equal(data.fallback, data.branches.length);
  assert.equal(branches.length, data.branches.length + 1);
  const lines = source.split('\n');
  const slots = lines.flatMap((line, i) => line.includes('#iscalar') ? [i] : []);
  assert.equal(slots.length, data.branches.length);
  const tags = [], equations = [];
  for (const [i, [raw, arm]] of data.branches.entries()) {
    assert.equal(i, arm);
    const {kind, ty} = raw.Untagged;
    assert.deepEqual(ty, i32);
    const [name, value] = kind.Integer.Signed;
    assert.equal(name, 'I32');
    const n = Number(value);
    assert(Number.isInteger(n) && n >= -2147483648 && n <= 2147483647 && String(n) === value, 'i32 range');
    assert(!tags.includes(n), 'duplicate tag');
    tags.push(n);
    const pattern = n < 0 ? '(' + value + ')' : value;
    const prefix = '  | ' + pattern + '#iscalar =>';
    const line = lines[slots[i]];
    assert(line.startsWith(prefix), 'signed pattern spelling or order');
    if (n < 0) {
      const bits = String(4294967296 + n);
      const id = 'signedPattern' + i;
      equations.push({id, proof: 'theorem ' + id + ' : (' + pattern + '#iscalar : I32) = (' +
        bits + '#iscalar : I32) := by decide +kernel\n#print axioms ' + id});
      lines[slots[i]] = '  | ' + bits + '#iscalar =>' + line.slice(prefix.length);
    }
  }
  assert(equations.length > 0, 'expected a negative pattern');
  return {source: lines.join('\n'), tags, equations};
}
