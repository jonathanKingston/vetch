import assert from 'node:assert/strict';
import test from 'node:test';
import {supplementPaths} from './cli_equivalence/aeneas_features/supplement_paths.mjs';

const rows = [
  ['keywords', 'inputs/counter.llbc', 'audit/manifests/keywords.json'],
  ['switch-host', 'public/switch-host.llbc', 'equivalence/requests/switch-host.json'],
  ['switch-wasm32', 'public/switch-wasm32.llbc', 'equivalence/requests/switch-wasm32.json'],
];
const root = '/work/vetch/';
for (const [work, prefix] of [
  ['/work/vetch/target/retirement-A/cli', 'repo/target/retirement-A/cli/'],
  ['/work/vetch-builds/cli', 'run/'],
]) {
  test('supplement resolves all three exact requests under ' + prefix, () => {
    for (const [id, input, config] of rows) {
      const argv = [input, 'equivalence/legacy/dist/' + id + '.mjs', config].map(p => prefix + p);
      const replay = args => supplementPaths(root, work, id, args);
      assert.deepEqual(replay(argv), {src:work + '/' + input, cfg:work + '/' + config});
      for (const args of [
        ['unknown/' + input, ...argv.slice(1)], [work + '/' + input, ...argv.slice(1)],
        [prefix + '../cli/' + input, ...argv.slice(1)], [prefix + 'other.llbc', ...argv.slice(1)],
        [argv[0], prefix + 'other.mjs', argv[2]], [...argv.slice(0, 2), prefix + 'other.json'],
        argv.slice(0, 2), [...argv, '--extra'],
      ]) assert.throws(() => replay(args), /unexpected supplemental request/);
    }
  });
}
test('a repository path cannot select a different run or switch width', () => {
  const files = ['public/switch-host.llbc', 'equivalence/legacy/dist/switch-host.mjs',
    'equivalence/requests/switch-host.json'].map(p => 'repo/target/one/' + p);
  for (const [dir, id] of [['two', 'switch-host'], ['one', 'switch-wasm32']]) {
    assert.throws(() => supplementPaths(root, root + 'target/' + dir, id, files),
      /unexpected supplemental request/);
  }
});
