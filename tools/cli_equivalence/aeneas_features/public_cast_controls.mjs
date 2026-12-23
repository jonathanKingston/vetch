// These inputs previously reached the exporter and returned a worker error.
// Check the original source refusal before producing a Lean work directory.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
const inventory = join(work, 'inventory');
const report = load(join(inventory, 'report.json'));
const expected = load(join(import.meta.dirname, '../inventory/exceptions.json'));
const reference = join(work, 'target-reference/debug/llbc-emit-js');
assert.equal(report.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
assert.equal(report.oracle, hash(reference));
mkdirSync(out);
const checked = {};
for (const id of [
  'features/boolword/owned',
  'isolated/numbers_3/masked.bare',
  'isolated/numbers_3/masked.owned',
  'isolated/numbers_4/ceil_ratio.bare',
  'isolated/numbers_4/ceil_ratio.owned',
]) {
  const [group, name, mode] = id.split('/');
  const folder = join(inventory, group + '-' + name);
  const input = join(folder, 'input.llbc'), config = join(folder, mode + '.json');
  const row = report.cases[id];
  assert.equal(hash(join(folder, 'input.rs')), row.source);
  assert.equal(hash(input), row.input);
  assert.equal(hash(config), row.bindings);
  const [before, reason] = expected[id];
  assert(before && reason);
  assert.deepEqual(row.reference, {reason:before});
  assert.deepEqual(row.candidate, {reason});
  const prefix = join(out, id.replaceAll('/', '-'));
  const original = prefix + '-original.mjs';
  refusal(run(reference, [input, original, config]), id, 'LLBC emission failed: ' + before, pair(original));
  const target = prefix + '.mjs', evidence = prefix + '-proof';
  const result = run(exe, [input, target, config], {VETCH_AENEAS_EVIDENCE:evidence, PATH:''});
  refusal(result, id, 'Aeneas emission failed: ' + reason, [...pair(target), evidence]);
  checked[id] = {input:row.input, bindings:row.bindings, before, reason};
}
save(join(out, 'checked.json'), {command:hash(exe), reference:report.oracle, checked});
console.log('Checked five unsupported scalar requests before extraction');
