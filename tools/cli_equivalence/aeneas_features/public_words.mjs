import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, moduleAt, read, run, save, success} from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';
import {nativeRows} from './native_scalars.mjs';

export async function checkWords(work, out, files) {
  return {bits: await exercise(work, out, files.bit_ops, 'bit_ops'),
    methods: await exercise(work, out, files.wrapping_checked, 'wrapping_checked')};
}

async function exercise(work, out, paths, id) {
  const source = read(join(work, 'reference/tools/' + id + '.rs'));
  const input = load(join(work, 'inputs/' + id + '.llbc')).translated;
  assert.equal(input.files[0].contents, source);
  const dir = join(out, 'native-' + id);
  mkdirSync(dir);
  const file = name => join(dir, name);
  save(file('input.rs'), source);
  const names = [...source.matchAll(/^pub fn (\w+)\(/gm)].map(m => m[1]);
  const runner = {run(label, bin, args) {
    const text = success(run(bin, args), label);
    save(file(label + '.stdout'), text);
    return text;
  }};
  const rows = nativeRows(runner, file, source, names, id);
  const a = await moduleAt(paths.legacy), b = await moduleAt(paths.candidate);
  assert.deepEqual(Object.keys(a), [...names].sort());
  assert.deepEqual(Object.keys(b), Object.keys(a));
  let cases = 0, panics = 0, invalid = 0;
  for (const [name, values] of rows) {
    for (const {args, expected} of values) {
      assert.deepEqual(observe(a[name], args), expected, name);
      assert.deepEqual(observe(b[name], args), expected, name);
      if (expected.failure) panics++;
      cases++;
    }
    const decl = llbcDecls(input.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident[0] === name);
    const params = decl.signature.inputs;
    for (const [i, p] of params.entries()) {
      const signed = p.Untagged.Scalar.Integer.Signed === 'I32';
      const invalidWords = signed ? [-0x80000001, 0x80000000] : [-1, 0x100000000];
      for (const x of [NaN, Infinity, 1.25, true, '0', 1n, undefined, null, ...invalidWords]) {
        const args = params.map((_, j) => i === j ? x : 1);
        const expected = observe(a[name], args);
        assert(expected.failure, name);
        assert.deepEqual(observe(b[name], args), expected, name);
        invalid++;
      }
      const zero = params.map((_, j) => i === j ? -0 : 1);
      assert.deepEqual(observe(b[name], zero), observe(a[name], zero), name);
    }
  }
  assert.equal(cases, id === 'bit_ops' ? 2472 : 3191);
  assert.equal(panics, id === 'bit_ops' ? 537 : 0);
  assert(invalid > 0);
  return {cases, panics, invalid, answers: hash(file('answers.stdout'))};
}
