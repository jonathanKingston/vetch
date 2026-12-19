import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
import {check, expected, input, names} from '../../aeneas_generic_module_cases.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';

export async function checkGenerics(work, out, {generics: {legacy, candidate}}) {
  const source = read(join(root, 'tools/generics.rs'));
  assert.equal(read(join(work, 'reference/tools/generics.rs')), source);
  assert.equal(load(join(work, 'inputs/generics.llbc')).translated.files[0].contents, source);
  const bin = join(out, 'generics-native');
  success(run('rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
    join(root, 'tools/generics_native.rs'), '-o', bin]), 'generic native oracle');
  const answers = success(spawnSync(bin, [], {input, encoding: 'utf8'}), 'native generic cases');
  const path = save(join(out, 'answers.txt'), answers);
  for (const js of [legacy, candidate]) {
    const api = await moduleAt(js);
    assert.deepEqual(Object.keys(api).sort(), [...names].sort());
    assert.deepEqual(check(api, answers), expected);
  }
  return {...expected, answers: hash(path)};
}
