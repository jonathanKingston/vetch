// Check the unchanged standalone model and JSON input, independently of
// the browser host graph. Only the constructor is a public functional unit.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync,readFileSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {parseChecked} from './aeneas_callback_projection.mjs';
import {normalizeLoops} from './aeneas_loop_exits.mjs';
import {specializePatterns,repairLiterals} from './aeneas_text_specialization.mjs';
import {requireEnumCompletion} from './aeneas_enum_checks.mjs';
import {requireKernelFalseClaim,requireLeanSuccess} from './lean_rejection.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,save} from './cli_parity/checks.mjs';
import {check,expected} from './aeneas_standalone_model_cases.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,out,runtime]=process.argv.slice(2).map(p=>resolve(p));
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const file=n=>join(out,n);
const source=join(root,'tools/todo_json_fixture.rs');
const full=file('Full.llbc'), plan=file('patterns.json');
f.run('extract',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
  '--no-dedup-serialized-ast','--dest-file='+full,'--','--crate-type=lib','--edition=2024',
  '-C','overflow-checks=on',source],undefined,root);
const original=parseChecked(readFileSync(full));
const inputs=[source,join(root,'src/todo.rs'),join(root,'browser-rust/todomvc/src/json.rs'),full];
const hashes=inputs.map(hash);
const authority=f.run('authority','env',['AENEAS_NAMED_INPUT='+full,'AENEAS_PATTERN_PLAN='+plan,
  'cargo','test','--locked','--manifest-path',join(root,'emitter/Cargo.toml'),'--target-dir',dirname(bin),
  '--lib','scalar_core::owned_text::prefix::aeneas::exact_borrowed_patterns','--','--exact','--ignored'],
  undefined,root);
assert.match(authority,/test result: ok\. 1 passed; 0 failed/);
function normalize(witness) {
  const doc=structuredClone(original);
  const {roles}=witness;
  assert.deepEqual(specializePatterns(doc.translated,witness),
    {[roles.prefix]:16,[roles.replace]:1,[roles.suffix]:1,[roles.split]:2});
  assert.deepEqual(normalizeLoops(doc.translated),{outer:1,returns:2,joins:1});
  return JSON.stringify(doc);
}
const witness=load(plan), missing=structuredClone(witness), stale=structuredClone(witness);
missing.sites.pop();
stale.sites[0].call.generics.regions[0].Body=2**31;
for (const invalid of [missing,stale])assert.throws(()=>normalize(invalid),/unwitnessed pattern instance/);
const projection=save(file('Standalone.llbc'),normalize(witness));
function generate(label) {
  const dir=file(label);
  mkdirSync(dir);
  const log=f.run(label,join(bundle,'aeneas'),['-backend','lean',projection,'-namespace','TodoMvcModel',
    '-dest',dir,'-no-progress-bar']);
  assert.doesNotMatch(log+read(file(label+'.stderr')),/partial file|ignoring the body|could not translate/i);
  const raw=read(join(dir,'Standalone.lean'));
  assert.doesNotMatch(raw,/\bsorry(?:Ax)?\b|\badmit\b|^axiom (?:json|todo)\./m);
  for(const name of ['json.encode','json.decode','todo.new_model','todo.snapshot','todo.restore'])
    assert.equal(raw.split('\ndef '+name+' ').length,2,'missing source '+name);
  return repairLiterals(raw,original);
}
const text=generate('first');
assert.equal(generate('second'),text);
const law=join(root,'proof/AeneasStorageWitness.lean');
function verify(dir,label,body) {
  const input=save(join(dir,'TodoDom.lean'),body);
  const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
  // The mutant lives in a different directory. Compile and load that
  // directory's object, ahead of the positive module or any imported files.
  const local=functionalFixture({root,stage,bundle,out:dir,lean:'lean',integrated:true});
  const runner=dir===out?f:local;
  runner.run(label+'-kernel','lean',[...flags,'--root='+dir,'-o',join(dir,'TodoDom.olean'),input]);
  return runner.invoke(label,'lean',[...flags,'--root='+join(root,'proof'),law]);
}
requireLeanSuccess(verify(out,'json',text),'JSON loops','checked JSON source, loop bodies and 34 escape pairs');
const wrong=file('wrong');
mkdirSync(wrong);
const exit='ok (done (value1, next, true))';
assert.equal(text.split(exit).length,2);
const mismatch=verify(wrong,'wrong-exit',text.replace(exit,'ok (done (value1, next, false))'));
const failure=requireKernelFalseClaim(mismatch,'wrong escape loop transfer');
assert.match(failure,/json\.decode_escapes_loop0_loop0\.body/);
assert.equal((failure.match(/: error(?:\([^)]*\))?:/g)??[]).length,1);
const roots=['TodoMvcModel.todo.new_model'];
const args=(names,stem)=>f.exportArgs('TodoDom',names,stem,[]);
const unready=args(['TodoMvcModel.json.encode','TodoMvcModel.json.decode'],'codec');
f.refused(f.invoke('codec','lean',unready),'unsupported or erased nominal functional type: Aeneas.Std.Str',
  'uncaught exception: ',file('codec'),['.json','.lean']);
f.run('export','lean',args(roots,'unit'));
const unit=file('unit.json'), cert=file('unit.lean');
const json=read(unit), proof=read(cert);
assert.deepEqual(load(unit).functions.map(fn=>fn.name),roots);
requireEnumCompletion(f.invoke('positive','lean',[...f.kernel,cert]),proof,json,'model in standalone JSON');
const manifest=save(file('manifest.json'),{roots,exports:[{name:'new_model',function:0}],boundary:'checked_rust_scalars'});
const bindings=save(file('bindings.json'),{export_only:['new_model'],owned_collections:true});
copyFileSync(runtime,file('scalar.mjs'));
const driver=join(root,'tools/aeneas_todo_constructor_native.rs');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',file('native')]);
const rows=f.run('rows',file('native'),[]);
const js=file('aeneas.mjs'), repeat=file('repeat.mjs'), legacy=file('legacy.mjs');
for(const path of [js,repeat]){
  absent(pair(path));
  f.run(path===js?'emit':'again',join(bin,'scalar-unit-emit'),['aeneas',unit,manifest,path]);
}
matchPair(js,repeat);
f.run('legacy',legacyReference(bin),[full,legacy,bindings]);
for(const path of [js,legacy])assert.deepEqual(check(await moduleAt(path),rows),expected);
assert.equal(read(unit),json);
assert.equal(read(cert),proof);
assert.deepEqual(inputs.map(hash),hashes);
assert.equal(normalize(load(plan)),read(projection));
f.receipt.inputs=hashes;
f.receipt.law=hash(law);
f.receipt.driver=hash(driver);
f.receipt.hashes=Object.fromEntries(['Full.llbc','Standalone.llbc','patterns.json','TodoDom.lean','unit.json','unit.lean',
  'manifest.json','bindings.json','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','rows.stdout','scalar.mjs',
  'wrong/report.json','wrong/wrong-exit.stdout'].map(n=>[n,hash(file(n))]));
f.receipt.result=expected;
f.receipt.complete=true;
f.save();
console.log('Checked standalone JSON source and the selected functional constructor');
