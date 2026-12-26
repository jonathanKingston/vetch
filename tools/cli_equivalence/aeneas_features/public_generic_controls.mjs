import { llbcDecls, llbcPath } from '../../llbc.mjs';
// The Rust definition must supply a complete local public product with
// two uses of the sole type variable, instantiated at exactly i32.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const original = load(join(work, 'inputs/generics.llbc'));
const report = {command: hash(exe), rejected: {}};
const wrong = 'expected an owned public word record';
for (const [label, change, reason = wrong, bindings = {}] of [
  ['partial', () => {}, 'expected one signed pair in a complete module', {export_only: ['make_pair']}],
  ['private', d => { d.item_meta.attr_info.public = false; }],
  ['owner', d => { llbcPath(d.item_meta.name)[0].Ident[0] = 'foreign'; }],
  ['id', d => { d.def_id++; }],
  ['hidden', d => { d.kind.Struct[1].attr_info.public = false; }],
  ['missing-field', d => { d.kind.Struct.pop(); }],
  ['duplicate-field', d => { d.kind.Struct[1].name = d.kind.Struct[0].name; }],
  ['tuple', d => { d.kind.Struct[0].is_positional = true; }],
  ['wrong-slot', d => { d.kind.Struct[1].ty.Untagged.TypeVar.Free = 1; }],
  ['concrete', (d, sig) => { d.kind.Struct[0].ty = sig.inputs[0]; }],
  ['binder', d => { d.generics.types[0].index = 1; }],
  ['no-binder', d => { d.generics.types = []; }],
  ['extra-binder', d => { d.generics.types.push({index: 1, name: 'U'}); }],
  ['constrained', d => { d.generics.trait_clauses.push({}); }],
  ['unsigned', (d, sig, args) => { args.types[0].Untagged.Scalar.Integer = {Unsigned: 'U32'}; }],
  ['missing-argument', (d, sig, args) => { args.types = []; }],
  ['extra-argument', (d, sig, args) => { args.types.push(sig.inputs[0]); }],
  ['lifetime', (d, sig, args) => { args.regions.push('Static'); }],
  ['wrong-input', (d, sig) => { sig.inputs[1].Untagged.Scalar.Integer = {Unsigned: 'U32'}; },
    'signed pair requires two signed parameters'],
]) {
  const doc = structuredClone(original), t = doc.translated;
  const sig = llbcDecls(t.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'make_pair').signature;
  const adt = sig.output.Untagged.Adt, def = t.type_decls[adt.id].Ok;
  change(def, sig, adt.generics);
  const dest = file(label + '.mjs'), evidence = file(label + '-proof');
  const result = run(exe, [save(file(label + '.llbc'), doc), dest, save(file(label + '.json'), bindings)],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, label, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[label] = reason;
}
assert.equal(Object.keys(report.rejected).length, 19);
save(file('checked.json'), report);
console.log('19 exact generic pair signature refusals');
