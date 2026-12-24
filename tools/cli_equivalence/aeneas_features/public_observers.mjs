import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {check as helpers} from '../../aeneas_enum_helpers_cases.mjs';
import {check as results} from '../../aeneas_enum_results_cases.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {nativeRows} from './native_scalars.mjs';

export async function checkObservers(work, out, files) {
  const report = {};
  for (const [id, role, keys, check] of [
    ['numeric_enum', 'helpers', ['numeric_enum', 'numeric_enum-compact'], helpers],
    ['try_from_enum', 'results', ['try_from_enum', 'try_from_enum_compact'], results],
  ]) {
    const source = read(join(work, 'reference/tools/' + id + '.rs'));
    assert.equal(load(join(work, 'inputs/' + id + '.llbc')).translated.files[0].contents, source);
    const dir = join(out, 'native-' + id);
    mkdirSync(dir);
    save(join(dir, id + '.rs'), source);
    const driver = save(join(dir, 'driver.rs'), read(join(root, 'tools/aeneas_enum_' + role + '_native.rs')));
    const native = join(dir, 'native');
    success(run('rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on', driver, '-o', native]), id);
    const rows = success(run(native, []), id);
    const answers = hash(save(join(dir, 'answers.stdout'), rows));
    for (const key of keys) {
      const {legacy, candidate} = files[key];
      const observed = check(await moduleAt(candidate), rows);
      assert.deepEqual(observed, check(await moduleAt(legacy), rows));
      report[key] = {...observed, answers};
    }
  }

  // A private byte switch returns a public word. The wasm32 request
  // has its own checked input header and a fixed-width decision tree.
  const id = 'llbc_u8_switch_bridge';
  const source = read(join(work, 'reference/tools/' + id + '.rs'));
  const dir = join(out, 'native-' + id);
  mkdirSync(dir);
  const file = name => join(dir, name);
  save(file('input.rs'), source);
  const runner = {run(label, bin, args) {
    const text = success(run(bin, args), label);
    save(file(label + '.stdout'), text);
    return text;
  }};
  const rows = nativeRows(runner, file, source, ['bridge'], id).get('bridge');
  for (const key of ['bridge-host', 'bridge-wasm32']) {
    assert.equal(load(join(work, 'public/' + key + '.llbc')).translated.files[0].contents, source);
    for (const path of Object.values(files[key])) {
      const {bridge} = await moduleAt(path);
      for (const {args, expected} of rows) assert.equal(bridge(...args), expected.result);
      for (const code of [0, 255, 256, 0xffffffff]) assert.equal(bridge(code), code === 0 ? 255 : code === 255 ? 0 : code);
      for (const bad of [-1, 2 ** 32, NaN, true, '0', 0n]) assert.throws(() => bridge(bad), RangeError);
    }
    report[key] = {rows: rows.length, answers: hash(file('answers.stdout'))};
  }
  return report;
}
