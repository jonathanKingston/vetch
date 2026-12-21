// Only the reviewed, explicitly selected byte-control profile is new.
// Every refusal must precede the proof worker, including a forged target.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';
import {names} from '../../llbc_u8_switch_assertions.mjs';

assert.equal(process.argv.length, 6, 'expected COMMAND PLAIN_COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, plain, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const rejected = {};
for (const arch of ['host', 'wasm32']) {
  const id = 'switch-' + arch;
  const input = join(work, 'public', id + '.llbc');
  const table = load(join(work, 'equivalence/requests', id + '.json'));
  assert.deepEqual(table, {owned_collections: true, readable_locals: true, export_only: names});
  function check(label, config, bin = exe, src = input, why = 'expected a scalar public signature') {
    const name = id + '-' + label;
    const dest = join(out, name + '.mjs'), proof = join(out, name + '-proof');
    const args = [src, dest, save(join(out, name + '.json'), config)];
    refusal(run(bin, args, {VETCH_AENEAS_EVIDENCE: proof, PATH: ''}), name,
      'Aeneas emission failed: ' + why, [...pair(dest), proof]);
    rejected[name] = why;
  }
  check('plain', table, plain);
  check('ordinary', {...table, readable_locals: false});
  check('compact', {...table, compact_locals: true});
  check('borrowed', {...table, owned_collections: false});
  check('whole', {owned_collections: true, readable_locals: true});
  if (arch === 'wasm32') {
    const source = load(input);
    source.translated.target_information[0].value.arch = 'AArch64';
    check('arch', table, exe, save(join(out, 'arch.llbc'), source), 'expected unhosted byte and word controls');
  }
}
assert.equal(Object.keys(rejected).length, 11);
save(join(out, 'checked.json'), {command: hash(exe), plain: hash(plain), rejected});
console.log('11 public byte-control policy refusals');
