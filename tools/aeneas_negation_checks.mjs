import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {bindCheckedNeg, bindWrappingNeg} from './aeneas_wrapping_neg_binding.mjs';
import {hash, load, read, save} from './cli_parity/checks.mjs';

// The raw module retains its unbound declarations. Match the Charon
// signature too, then link a separate, explicitly modeled source.
export function checkNegationLink(f, file, stage, roots, flag, checked) {
  const raw = file('WordBits.lean'), llbc = load(file('WordBits.llbc'));
  const text = read(raw);
  assert.equal(hash(raw), f.receipt.extraction.WordBits);
  const op = checked ? 'checked_neg' : 'wrapping_neg';
  const bind = checked ? bindCheckedNeg : bindWrappingNeg;
  const provider = checked ? 'AeneasCheckedNeg' : 'AeneasWrappingNeg';
  const models = checked ? [['I32','checkedWord']] : [['U32','unsignedWord'],['I32','signedWord']];
  assert.equal(roots.length,models.length);
  for (const [i,root] of roots.entries()) {
    const name = 'unbound-' + i;
    const r = f.invoke(name, 'lean', f.exportArgs('WordBits', [root], name, [flag]));
    f.refused(r, 'source has no unfolding theorem', 'uncaught exception: ', file(name), ['.json','.lean']);
  }
  for (const invalid of [{...llbc, has_errors:true}, {...llbc, charon_version:'0'},
      {...llbc, translated:{...llbc.translated, preset:'default'}}]) {
    assert.throws(() => bind(text, invalid), {name:'AssertionError'});
  }
  const linked = bind(text, llbc);
  const path = save(file('Linked.lean'), linked);
  f.run('linked', 'lean', [...f.kernel, '-o', file('Linked.olean'), path]);
  for (const [i,[width,model]] of models.entries()) {
    checkAuthority(text, llbc, width, op, bind);
    const label = 'Substitute' + i;
    const substitute = linked.replace('_root_.' + provider + '.' + model,
      checked ? 'fun x => .ok (some x)' : 'fun x => .ok x');
    assert.notEqual(substitute,linked);
    const impostor = save(file(label + '.lean'), substitute);
    f.run(label + '-build', 'lean', [...f.kernel, '-o', file(label + '.olean'), impostor]);
    const altered = f.invoke(label, 'lean', f.exportArgs(label, [roots[i]], label + '-unit', [flag]));
    const reason = checked ? 'expected exact checked negation linkage' : 'expected exact wrapping negation linkage';
    f.refused(altered, reason, 'uncaught exception: ', file(label + '-unit'), ['.json','.lean']);
  }
  f.receipt.models = {provider:hash(join(stage,provider + '.olean')), linked:hash(path)};
}

function checkAuthority(text, llbc, width, op, bind) {
  const source = 'axiom core.num.' + width + '.' + op;
  const items = llbcDecls(llbc.translated.fun_decls).filter(d =>
    d?.item_meta.name.Untagged.elem?.Ident?.[0] === op &&
    Object.values(d.src.InherentImpl.self_ty.Untagged.Scalar.Integer)[0] === width);
  assert.equal(items.length,1);
  const options = op === 'checked_neg' ? [
    (d,o) => o.item_meta.is_local = true, (d,o) => o.item_meta.lang_item = null,
    (d,o) => o.kind.Enum.reverse(), (d,o) => o.kind.Enum[1].fields[0].ty.Untagged.TypeVar.Free++,
    (d,o) => o.kind.Enum[1].discriminant.Signed[1] = '0', (d,o) => o.generics.types = [],
    d => d.signature.output.Untagged.Adt.id++, d => d.signature.output.Untagged.Adt.generics.types = []
  ] : [];
  for (const change of [
    d => d.item_meta.is_local = true, d => d.item_meta.is_extern = true,
    d => d.item_meta.attr_info.public = false, d => llbcPath(d.item_meta.name)[1].Ident[1]++,
    d => d.src = 'Normal', d => d.def_id++, d => d.body = {},
    d => d.signature.inputs = [], d => d.signature.output = null,
    d => d.generics.types.push(1), ...options
  ]) {
    const bad = structuredClone(llbc);
    const method = bad.translated.fun_decls[items[0].def_id].Ok;
    const option = op === 'checked_neg'
      ? bad.translated.type_decls[method.signature.output.Untagged.Adt.id].Ok
      : undefined;
    change(method, option);
    assert.throws(() => bind(text,bad), {name:'AssertionError'});
  }
  for (const changed of [
    text + '\n' + source, text.replace(source,source.replace('axiom','def')),
    text.replace(source + ' : Std.' + width,source + ' : Std.Bool')
  ]) {
    assert.notEqual(changed,text);
    assert.throws(() => bind(changed,llbc), {name:'AssertionError'});
  }
}
