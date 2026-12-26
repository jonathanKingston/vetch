import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {replaySelection} from './aeneas_selection_replay.mjs';
import {selectLocalRoots, checkLocalRoots} from './aeneas_local_roots.mjs';
import {falseClaim, mutateProgramCertificate} from './aeneas_certificate.mjs';
import {withoutLoopSourceProofs} from './loop_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import {check, input, names} from './aeneas_selected_loops_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(p => resolve(p));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
const source = join(root,'tools/loop_fixture.rs'), ns = 'AuditSource';
assert.equal(hash(source),'2bd439ae124e6b7afaae67d402e390b1c1580e5e4e8a09f6c539670d0e6740ab');
f.receipt.extraction = f.extract('Independent', ns, source, false, 'loop_fixture', names);
const {bytes, selected, witness} = replaySelection(f, file, bundle, source, 'loop_fixture',
  ns, names, file('Independent.lean'));

// These checks use the unmodified original as authority, including its
// private helper. Neither reordered roots nor forged replacements are inputs.
const original = load(file('Full.llbc')).translated;
const symbol = id => original.fun_decls[id].Ok.item_meta.name.Untagged.elem.Ident[0];
assert.deepEqual(witness.hidden.map(symbol).sort(), ['endless','nested']);
assert.deepEqual(witness.functions.map(symbol), ['calls','advance',...names.slice(1)]);
const helper = witness.functions[1];
for (const id of witness.functions)
  assert.deepEqual(JSON.parse(selected).translated.fun_decls[id].Ok, original.fun_decls[id].Ok);
for (const roots of [[], ['calls','calls'], ['advance'], ['missing']])
  assert.throws(() => selectLocalRoots(bytes, roots), /expected (distinct nonempty roots|public root)/);
const changed = (buf, edit) => {
  const item = JSON.parse(buf);
  edit(item.translated);
  return Buffer.from(JSON.stringify(item));
};
assert.throws(() => selectLocalRoots(changed(bytes, t => { t.fun_decls[helper].Ok.body = 'Opaque'; }), names),
  /local transparent definition/);
assert.throws(() => selectLocalRoots(changed(bytes, t => {
  t.ordered_decls = t.ordered_decls.filter(g => g.Fun?.NonRec !== helper);
}), names), /missing or late direct callee/);
assert.throws(() => checkLocalRoots(bytes, names.toReversed(), selected, witness), /selection witness/);
assert.throws(() => checkLocalRoots(bytes, names, selected, {...witness, functions:witness.roots}), /selection witness/);
for (const edit of [
  t => { t.fun_decls[helper].Ok.body = 'Opaque'; },
  t => { t.fun_decls[witness.roots[0]].Ok.body = original.fun_decls[witness.roots[1]].Ok.body; },
  t => { t.ordered_decls.pop(); },
]) assert.throws(() => checkLocalRoots(bytes, names, changed(selected, edit), witness), /selected LLBC/);

const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const roots = names.map(n => ns + '.' + n);
const raw = file('Selected.lean');
f.run('selected-kernel', 'lean', [...f.kernel, '-o', file('Selected.olean'), raw]);
f.run('export', 'lean', f.exportArgs('Selected', roots, 'unit', []));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.equal(unit.functions.length, 13);
assert.deepEqual(unit.functions.slice(0,6).map(fn => fn.name), roots);
assert.equal(unit.functions[12].name, 'AuditSource.advance');
assert.deepEqual(unit.functions[12].body, ['add',['param',0],['literal',1]]);
requireClosedCompletion(kernel('positive', cert), proof, 'selected loops', 13);

const manifest = save(file('selection.json'), {
  roots, exports:names.map((name,i) => ({name,function:i})), boundary:'checked_rust_scalars',
});
const js = file('aeneas.mjs'), legacy = file('legacy.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), join(bin, 'scalar-unit-emit'), ['aeneas', doc, manifest, dest]);
}
matchPair(js, file('repeat.mjs'));
const bindings = save(file('bindings.json'), {export_only:names});
copyFileSync(runtime, file('scalar.mjs'));
f.run('legacy', legacyReference(bin), [file('Full.llbc'), legacy, bindings]);
const native = file('native'), driver = join(root,'tools/loop_native.rs');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',native]);
const rows = f.run('rows', native, [], input);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(check(await moduleAt(legacy), rows), f.receipt.result);
console.log('Selected loops', f.receipt.result);

// Keep the changed helper's program, encoder and JSON coherent. Prove its
// bytes independently, then require the source claim itself to fail.
const wrong = file('wrong');
mkdirSync(wrong);
unit.functions[12].body[2][1] = 2;
save(join(wrong,'unit.json'), JSON.stringify(unit));
const altered = mutateProgramCertificate(proof, 12, '⟨1, by decide⟩', '⟨2, by decide⟩',
  '["literal",1]', '["literal",2]');
const consistent = withoutLoopSourceProofs(altered);
requireClosedCompletion(kernel('coherent', save(join(wrong,'Coherent.lean'), consistent)),
  consistent, 'changed helper', 13, 'callee-only');
for (const [label,text,claim] of [['Forged',altered,'source_eq12'],['Stale',proof,'json_matches']]) {
  const path = save(join(wrong,label+'.lean'), text);
  falseClaim(kernel(label,path), label + ' helper', path, claim);
}
f.receipt.driver = hash(driver);
f.receipt.hashes = Object.fromEntries(['Full.llbc','Selected.llbc','Selected.lean','Independent.llbc',
  'Independent.lean','unit.json','unit.lean','selection.json','aeneas.mjs','aeneas.d.mts',
  'legacy.mjs','legacy.d.mts','bindings.json','scalar.mjs','rows.stdout'].map(n => [n,hash(file(n))]));
f.receipt.complete = true;
f.save();
