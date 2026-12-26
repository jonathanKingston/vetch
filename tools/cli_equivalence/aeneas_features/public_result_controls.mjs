import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const original = load(join(work, 'inputs/result_try.llbc'));
const report = {command: hash(exe), rejected: {}};
const group = 'expected ordered Result groups from one public source';
const first = f => f.body.Structured.locals.locals[0];
for (const [name, edit, reason = group, table = {}] of [
  ['order', f => { first(f).index = 3; }],
  ['missing-return', f => { f.body.Structured.locals.locals.shift(); }],
  ['argument-count', f => { f.body.Structured.locals.arg_count++; }],
  ['argument', f => { f.body.Structured.locals.locals[1].ty = first(f).ty; }],
  ['return', f => { f.signature.output = f.signature.inputs[0]; }],
  ['visibility', (f, e) => { e.item_meta.attr_info.public = false; }],
  ['type-id', (f, e) => { e.def_id++; }],
  ['foreign', (f, e) => { e.item_meta.is_local = false; }],
  ['binder', f => { f.generics.types.push({index: 0, name: 'T'}); }],
  ['unsafe', f => { f.signature.is_unsafe = true; }],
  ['argument-arity', f => {
    for (const ty of [f.signature.output, first(f).ty]) ty.Untagged.Adt.generics.types.pop();
  }, 'standard Result requires exactly two payload types'],
  ['result-variant', (f, e, result) => { result.kind.Enum[0].name = 'Success'; },
    'invalid standard Result declaration'],
  ['ambiguous', (f, e, result, get) => {
    const scalar = get('recover').body.Structured.locals.locals.find(l => l.ty.Untagged.Adt?.id === result.def_id);
    const locals = get('describe').body.Structured.locals.locals;
    locals.push({...scalar, index: locals.length});
  }, 'mixed Result observer roles'],
  ['rename', () => {}, 'closed groups require original public names', {exports: {guarded: 'alias'}}],
]) {
  const doc = structuredClone(original), t = doc.translated;
  const get = name => llbcDecls(t.fun_decls).find(f => f?.item_meta.name.Untagged.elem.Ident?.[0] === name && f.item_meta.is_local);
  const root = get('span'), result = root.signature.output.Untagged.Adt;
  edit(root, t.type_decls[result.generics.types[1].Untagged.Adt.id].Ok, t.type_decls[result.id].Ok, get);
  assert(name === 'rename' || JSON.stringify(doc) !== JSON.stringify(original));
  const dest = file(name + '.mjs'), evidence = file(name + '-proof');
  const answer = run(exe, [save(file(name + '.llbc'), doc), dest, save(file(name + '.json'), table)],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(answer, name, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[name] = reason;
}
save(file('checked.json'), report);
console.log(Object.keys(report.rejected).length, 'exact Result selection refusals');
