import { llbcDecls, llbcPath } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const report = {command: hash(exe), rejected: {}};
const original = load(join(work, 'inputs/record_value_fixture.llbc'));
const wrong = 'expected an owned public word record';
const select = {owned_collections: true, export_only: ['snapshot']};
for (const [label, reason, change, table = select] of [
  ['missing-policy', 'record returns require unhosted owned collections', () => {}, {export_only: ['snapshot']}],
  ['type-id', wrong, (a, b) => { b.def_id++; }],
  ['foreign', wrong, (a, b) => { llbcPath(b.item_meta.name)[0].Ident[0] = 'elsewhere'; }],
  ['private-outer', wrong, a => { a.item_meta.attr_info.public = false; }],
  ['private-inner', wrong, (a, b) => { b.item_meta.attr_info.public = false; }],
  ['private-field', wrong, (a, b) => { b.kind.Struct[1].attr_info.public = false; }],
  ['generics', wrong, (a, b) => { b.generics.types.push({}); }],
  ['not-a-struct', wrong, (a, b) => { b.kind = {Union: b.kind.Struct}; }],
  ['unknown', wrong, a => { a.kind.Struct[0].ty.Untagged.Adt.id = 9999; }],
  ['cycle', 'public record expansion limit', a => { a.kind.Struct[0].ty.Untagged.Adt.id = a.def_id; }],
  ['signed', 'expected a scalar public signature', (a, b) => {
    b.kind.Struct[0].ty.Untagged.Scalar = {Integer: {Signed: 'I32'}};
  }],
]) {
  const doc = structuredClone(original);
  const decl = name => llbcDecls(doc.translated.type_decls).find(d => d?.item_meta.is_local &&
    d.item_meta.name.Untagged.elem.Ident[0] === name);
  change(decl('Snapshot'), decl('Counter'));
  const dest = file(label + '.mjs'), evidence = file(label + '-proof');
  const result = run(exe, [save(file(label + '.llbc'), doc), dest, save(file(label + '.json'), table)],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, label, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[label] = reason;
}
save(file('checked.json'), report);
console.log(Object.keys(report.rejected).length, 'exact record signature refusals');
