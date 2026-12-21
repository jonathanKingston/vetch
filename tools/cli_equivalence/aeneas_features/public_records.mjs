import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {checkEmpty} from '../../empty_record_checks.mjs';
import {loopRequests, checkAeneasLoops, normalizeLoopRow} from '../../aeneas_loop_checks.mjs';
import {hash, load, moduleAt, read, run, save, success} from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';
import {detached} from './audit_nominal.mjs';
import {nativeRows} from './native_scalars.mjs';

export async function checkRecords(work, out, files) {
  const report = {};
  const requests = loopRequests();
  assert.equal(requests.length, 400);
  const results = success(spawnSync(join(work, 'public/native-loops'), [], {
    input: requests.map(row => row.join(' ')).join('\n') + '\n', encoding: 'utf8', timeout: 30000,
  }), 'native loops').trim().split('\n').map(normalizeLoopRow);
  assert.equal(results.length, requests.length);
  for (const file of Object.values(files['loop-proof']))
    checkAeneasLoops(await moduleAt(file), requests, results);
  report['loop-proof'] = {rows: requests.length, native: hash(save(join(out, 'loop-results.json'), results))};

  for (const [id, input, source, selections] of [
    ['record_value_fixture', 'inputs/record_value_fixture.llbc', 'reference/tools/record_value_fixture.rs',
      ['snapshot', 'rewrite', 'record-pair']],
    ['empty_record_fixture', 'public/empty.llbc', 'reference/tools/empty_record_fixture.rs', ['empty-records']],
    ['record_keyword', 'extra/record_keyword.llbc', 'extra/record-keyword.rs', ['record_keyword']],
  ]) {
    const dir = join(out, 'native-' + id);
    mkdirSync(dir);
    const file = name => join(dir, name);
    const original = read(join(work, source)), llbc = load(join(work, input)).translated;
    assert.equal(original, llbc.files[0].contents);
    save(file('input.rs'), original);
    const names = llbcDecls(llbc.fun_decls).filter(d => d?.src === 'Normal' && d.item_meta.is_local && d.item_meta.attr_info.public)
      .map(d => d.item_meta.name.Untagged.elem.Ident[0]);
    const runner = {run(label, bin, args) {
      const text = success(run(bin, args), id + '/' + label);
      save(file(label + '.stdout'), text);
      return text;
    }};
    const rows = nativeRows(runner, file, original, names, id);
    for (const key of selections) {
      const modules = await Promise.all(Object.values(files[key]).map(moduleAt));
      const exports = Object.keys(modules[0]);
      assert.deepEqual(Object.keys(modules[1]), exports);
      const result = {rows: 0, panics: 0, source: hash(file('input.rs')), native: hash(file('answers.stdout'))};
      for (const api of modules) detached(api, exports);
      if (key === 'empty-records') checkEmpty(modules[1], modules[0]);
      for (const name of exports) for (const {args, expected} of rows.get(name)) {
        for (const api of modules) assert.deepEqual(observe(api[name], args), expected, key + '/' + name);
        result.rows++;
        if (expected.failure) result.panics++;
      }
      report[key] = result;
    }
  }
  return report;
}
