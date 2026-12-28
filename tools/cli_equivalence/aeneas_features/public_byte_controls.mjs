import { llbcDecls, llbcPath } from '../../llbc.mjs';
// Prove that the checked exporter never starts on malformed public
// signatures. Child exit 2 or any process error fails these controls.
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
function check(id, input, wanted, change) {
  const doc = load(join(work, 'inputs', input + '.llbc'));
  const t = doc.translated;
  const [d] = llbcDecls(t.fun_decls).filter(d => d?.item_meta.is_local && d.src === 'Normal');
  const [r] = d.signature.inputs;
  change(d, r.Untagged.Ref, t);
  const evidence = file(id + '-proof'), dest = file(id + '.mjs');
  const result = run(exe, [save(file(id + '.llbc'), doc), dest, config],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, id, 'Aeneas emission failed: ' + wanted, [...pair(dest), evidence]);
  report.rejected[id] = wanted;
}

const bad = 'expected a scalar public signature';
const region = 'expected an independent shared byte lifetime';
const flat = 'expected a public flat word record';
for (const [id, wanted, change] of [
  ['mutable', bad, (d, r) => { r[2] = 'Mut'; }],
  ['not-bytes', bad, (d, r) => { r[1].Untagged.Slice[0].Untagged.Scalar.Integer.Unsigned = 'U32'; }],
  ['lifetime', region, (d, r) => { r[0].Var.Free++; }],
  ['binder', region, d => { d.generics.regions[0].index++; }],
  ['early', region, d => { d.generics.regions[0].late_bound = false; }],
  ['stale', 'unused public lifetime', d => d.generics.regions.push(d.generics.regions[0])],
  ['extra-type', 'expected one safe public Rust definition for read_byte', d => d.generics.types.push({})],
  ['returned', bad, d => { d.signature.output = d.signature.inputs[0]; }],
  ['missing-target', 'shared LLBC requires exactly one explicit target', (d, r, t) => { t.target_information = []; }],
  ['two-targets', 'shared LLBC requires exactly one explicit target', (d, r, t) => t.target_information.push(t.target_information[0])],
  ['wrong-width', 'shared LLBC supports only 4/8-byte target pointers', (d, r, t) => { t.target_information[0].value.target_pointer_size = 16; }],
]) check(id, 'index-host', wanted, change);
for (const [id, change] of [
  ['record-identity', decl => { decl.def_id++; }],
  ['record-private', decl => { decl.item_meta.attr_info.public = false; }],
  ['record-foreign', decl => { llbcPath(decl.item_meta.name)[0].Ident[0] = 'other'; }],
  ['field-private', decl => { decl.kind.Struct[0].attr_info.public = false; }],
]) check(id, 'scanner-wasm32', flat, (d, r, t) => change(t.type_decls[d.signature.output.Untagged.Adt.id].Ok));
check('width-leak', 'checked_add', 'expected a 64-bit source target',
  (d, r, t) => { t.target_information[0].value.target_pointer_size = 4; });
save(file('checked.json'), report);
console.log(Object.keys(report.rejected).length, 'exact byte signature refusals');
