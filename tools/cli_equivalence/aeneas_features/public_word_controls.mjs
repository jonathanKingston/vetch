import { llbcDecls } from '../../llbc.mjs';
// Reject invalid public word signatures before invoking the proof worker.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const config = save(file('ordinary.json'), {});
const report = {command: hash(exe), rejected: {}};
const wrong = 'expected a scalar public signature';
for (const [id, reason, edit] of [
  ['i64', wrong, d => { d.signature.inputs[0].Untagged.Scalar.Integer.Signed = 'I64'; }],
  ['invalid', wrong, d => { d.signature.output.Untagged.Scalar.Integer.Signed = 'U32'; }],
  ['u16', wrong, d => { d.signature.inputs[1].Untagged.Scalar.Integer = {Unsigned: 'U16'}; }],
  ['abi', 'expected one safe public Rust definition for and_i32', d => { d.signature.abi = 'C'; }],
  ['unknown-target', 'shared LLBC requires exactly one explicit target', (_, t) => { t.target_information = []; }],
  ['narrow', 'expected a 64-bit source target', (_, t) => { t.target_information[0].value.target_pointer_size = 4; }],
]) {
  const doc = load(join(work, 'inputs/bit_ops.llbc'));
  const t = doc.translated;
  const decl = llbcDecls(t.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident[0] === 'and_i32');
  assert.equal(decl.signature.output.Untagged.Scalar.Integer.Signed, 'I32');
  edit(decl, t);
  const dest = file(id + '.mjs'), evidence = file(id + '-proof');
  const result = run(exe, [save(file(id + '.llbc'), doc), dest, config],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, id, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[id] = reason;
}
save(file('checked.json'), report);
console.log(Object.keys(report.rejected).length, 'public word signature refusals');
