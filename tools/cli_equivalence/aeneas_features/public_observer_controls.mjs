import { llbcDecls, llbcPath } from '../../llbc.mjs';
// Public inputs cannot supply a layout, a functional document or a proof.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const report = {command: hash(exe), rejected: {}};
const config = save(file('default.json'), {});
const source = load(join(work, 'inputs/try_from_enum.llbc'));
const unsupported = 'only local fieldless #[repr(u32)] enums are supported';
for (const [id, reason, change] of [
  ['identity', 'invalid fieldless enum declaration identity', a => { a.def_id++; }],
  ['foreign', 'invalid private enum owner', a => { llbcPath(a.item_meta.name)[0].Ident[0] = 'other'; }],
  ['duplicate', 'duplicate private enum identity', (a, b) => { b.item_meta.name = a.item_meta.name; }],
  ['owner', 'invalid private enum owner', a => { llbcPath(a.item_meta.name)[1].Ident[1]++; }],
  ['payload', unsupported, a => { a.kind.Enum[0].fields.push({}); }],
  ['order', 'fieldless enum variant order mismatch', a => a.kind.Enum.reverse()],
  ['width', unsupported, a => { a.layout[0].value.repr.explicit_discr_type.Unsigned = 'U8'; }],
  ['duplicate-tag', 'duplicate enum variant or discriminant', a => {
    a.kind.Enum[0].discriminant = a.kind.Enum[1].discriminant;
  }],
  ['layout', 'fieldless enum target layout mismatch', a => { a.layout[0].key = 'wrong'; }],
  ['tagger', 'fieldless enum variant layout mismatch', a => { a.layout[0].value.variant_layouts[0].tagger = []; }],
  ['missing-traits', 'fieldless enum requires explicit trait implementation metadata', (a, b, t) => {
    delete t.trait_impls;
  }],
]) {
  const input = structuredClone(source), t = input.translated;
  const [first, second] = llbcDecls(t.type_decls).filter(d => d?.item_meta.is_local);
  change(first, second, t);
  const dest = file(id + '.mjs'), evidence = file(id + '-proof');
  const result = run(exe, [save(file(id + '.llbc'), input), dest, config],
    {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, id, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[id] = reason;
}
save(file('checked.json'), report);
console.log(Object.keys(report.rejected).length, 'original enum layout refusals');
