import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';
import {nativeRows} from './native_scalars.mjs';

export async function checkValues(work, out, files) {
  const reference = join(work, 'reference');
  const tool = (name, ...args) => success(run(process.execPath,
    [join(reference, 'tools', name + '.mjs'), ...args]), name).trim();
  const report = {};
  for (const id of ['counter', 'core']) {
    const {legacy, candidate} = files[id];
    const args = [legacy, candidate, join(work, 'inputs/counter-native')];
    report[id] = success(run(process.execPath, [join(root, 'tools/scalar_core_parity.mjs'), ...args]), id).trim();
  }
  const generated = load(join(work, 'public/generated-scalars.json'));
  assert.equal(generated.profiles.length, 24);
  for (const side of ['legacy', 'candidate']) {
    const profiles = generated.profiles.map(p => ({...p, file: files['generated-' + p.name][side]}));
    tool('generated_scalars', save(join(out, side + '.json'), {...generated, profiles}));
    const branching = tool('branching', join(work, 'fixtures/branching'), files.branching[side]);
    if (side === 'legacy') report.branching = branching;
    else assert.equal(branching, report.branching);
  }
  report.generated = generated.inputs.length * generated.profiles.reduce((n, p) => n + p.exports.length, 0);

  // Compile original Rust fixtures with checked arithmetic. Neither emitter
  // supplies the expected result or panic.
  for (const [id, source, fixture] of [
    ['adjust', 'emitter/tests/scalar_core_fixture.rs', 'scalar_core_fixture'],
    ['calls', 'tools/call_frontend_fixture.rs', 'call_frontend_fixture'],
    ['sequence', 'tools/scalar_conformance.rs', 'scalar_conformance'],
    ['checked_add', 'tools/checked_add.rs', 'checked_add'],
  ]) {
    const dir = join(out, 'native-' + id);
    mkdirSync(dir);
    const file = name => join(dir, name);
    const original = read(join(reference, source));
    save(file('input.rs'), original);
    const names = [...original.matchAll(/^pub fn (\w+)\(/gm)].map(m => m[1]).filter(n => n !== 'unit_argument');
    const runner = {run(label, cmd, args) {
      const stdout = success(run(cmd, args), id + ' ' + label);
      save(file(label + '.stdout'), stdout);
      return stdout;
    }};
    const rows = nativeRows(runner, file, original, names, fixture);
    const requests = id === 'checked_add' ? [id, ...Array.from({length: 8}, (_, i) => 'add-' + i)] : [id];
    for (const key of requests) {
      report[key] = {rows: 0, panics: 0};
      for (const inputs of rows.values()) for (const {expected} of inputs) {
        if (expected.failure) report[key].panics++;
        report[key].rows++;
      }
      for (const path of Object.values(files[key])) {
        const api = await moduleAt(path);
        assert.deepEqual(Object.keys(api).sort(), names.toSorted());
        if (id === 'calls') {
          assert.equal(api.triangular(3072), 4720128);
          assert.equal(api.even(3073), false);
          assert.equal(api.odd(3073), true);
        }
        for (const [name, inputs] of rows) {
          for (const {args, expected} of inputs) assert.deepEqual(observe(api[name], args), expected, key + '/' + name);
        }
        if (id === 'checked_add') tool('checked_add', path);
      }
    }
  }
  return report;
}
