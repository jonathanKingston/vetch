// Keep storage and payload requests out of the pure scalar validator.
// The separate positional replay checks real worker and publication results.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {absent, hash, load, pair, read, root, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected PACKAGE BUILD CLI_WORK NEW_DIRECTORY');
const [pkg, build, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const probe = join(out, 'source_routes');
const info = load(join(pkg, 'package.json'));
const deps = new Set();
for (const mode of ['baseline', 'dispatch', 'control']) {
  for (const line of read(join(build, mode + '.jsonl')).trim().split('\n')) {
    for (const file of JSON.parse(line).filenames ?? []) deps.add(dirname(file));
  }
}
const args = ['--edition=2024', '-Dwarnings', join(import.meta.dirname, 'source_routes.rs'), '-o', probe];
for (const dir of deps) args.push('-Ldependency=' + dir);
for (const mode of ['ordinary', 'control', 'dispatch']) {
  const lib = join(pkg, 'lib' + mode + '.rlib');
  assert.equal(hash(lib), info.build[mode].adapter);
  args.push('--extern', mode + '=' + lib);
}
success(run('rustc', args), 'source admission test build');
const oracle = load(join(work, 'equivalence/report.json'));
assert.equal(oracle.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
function expand(file) {
  assert.match(file, /^(repo|run)\//);
  return resolve(file.startsWith('repo/') ? root : work, file.slice(file.indexOf('/') + 1));
}
const checked = {};
function check(id, expected) {
  const row = oracle.cases[id];
  assert(row.reference.artifacts);
  const [src,, config] = row.reference.argv;
  const input = expand(src), bindings = expand(config), dest = join(out, id + '.mjs');
  assert.equal(hash(input), row.input);
  assert.equal(hash(bindings), row.bindings);
  assert.equal(success(run(probe, [input, bindings, dest]), id), expected + '\n');
  absent(pair(dest));
  checked[id] = {input:row.input, bindings:row.bindings, expected};
}
for (const suffix of ['', '-0', '-1', '-2', '-3']) {
  check('todo' + suffix, 'collection-actions 8');
  check('todo_json_fixture' + suffix, 'collection-codec 10');
}
check('payload_enum', 'payload-module:payload-outputs,nested-payload-outputs,payload-reads,' +
  'payload-pairs,nested-payload-reads,payload-records,payload-records,payload-maps 8');
check('result_try', 'result-module:1,3,5 8');
for (const id of ['try_from_enum', 'try_from_enum_compact']) check(id, 'enum-results 2');
save(join(out, 'report.json'), {build:info.build, checked});
console.log('Checked 14 pre-extraction storage and value routes');
