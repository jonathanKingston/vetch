// Reuse the checked, monomorphic standalone extraction. The effect witness
// still comes from Charon. All string roles are closed before kernel replay.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {codecControls} from './aeneas_codec_controls.mjs';
import {join,resolve} from 'node:path';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {actionCertificate} from './aeneas_collection_source.mjs';
import {formatter,parser} from './aeneas_collection_format.mjs';
import {check,expected,names} from './aeneas_collection_codec_cases.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,base,runtime]=process.argv.slice(2).map(s=>resolve(s));
const prior=n=>join(base,'aeneas-codec-actions',n);
const model=n=>prior('model/'+n);
const out=join(base,'aeneas-storage-text');
const file=n=>join(out,n);
for(const locate of [prior,model]){
  const report=load(locate('report.json'));
  assert.equal(report.complete,true);
  for(const [path,digest] of Object.entries(report.hashes))assert.equal(hash(locate(path)),digest,path);
}
assert.equal(hash(prior('scalar.mjs')),hash(runtime));
assert.deepEqual(load(model('bindings.json')).export_only,names.slice(0,-2));
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,integrated:true,lean:'lean'});
const module='TodoMvcModel';
const llbc=file(module+'.llbc'), lean=file(module+'.lean');
copyFileSync(prior(module+'.llbc'),llbc);
const raw=read(prior(module+'.lean'));
const bind=t=>bindBorrowedText(t,{ownedView:true,directReplace:true,closedText:true});
assert.throws(()=>bind(raw.replace('axiom core.str.Str.strip_suffix : Str → Str',
  'axiom core.str.Str.strip_suffix : String → Str')),/pinned external declaration/);
assert.throws(()=>bind(raw.replace('axiom core.str.Str.split_once','axiom core.str.Str.split_else')),
  /pinned external Lean name/);
const text=bind(raw);
assert.deepEqual([...text.matchAll(/^axiom (\S+)/gm)].map(m=>m[1]),['alloc.vec.Vec.remove']);
save(lean,text);
f.run('kernel','lean',[...f.kernel,'-o',file(module+'.olean'),lean]);
const {artifacts,header}=target64(f,file,module);
const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
const alias=save(file('TodoDom.lean'),'import '+module+'\n');
f.run('alias','lean',[...f.kernel,'-o',file('TodoDom.olean'),alias]);
const law=join(root,'proof/AeneasStorageWitness.lean');
requireLeanSuccess(kernel('storage',law),'storage text','checked JSON source, loop bodies and 34 escape pairs');

const program=load(model('unit.json')).program;
const previous=load(model('manifest.json'));
assert.equal(previous.source_artifacts.llbc,artifacts.llbc);
assert.equal(previous.source_artifacts.lean_module,raw);
const state=program.restore;
state.writer=formatter(text,program,'json.encode');
state.reader=parser(text,program,'json.decode');
const {data,proof,names:claims}=actionCertificate(program,header);
const input=save(file('unit.json'),JSON.stringify(data));
const cert=save(file('Certificate.lean'),proof);
const ok=kernel('positive',cert);
requireLeanSuccess(ok,module,"'CollectionWitness.json_matches' depends on axioms:");
const ledger=[...ok.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
assert.equal(claims.length,40);
assert.deepEqual(ledger.map(m=>m[1]),claims);
const removal=['body_eq','loop_eq','worker_eq','callee_eq1','callee_eq2','source_eq0','source_eq1',
  'clear_body','clear_loop','source_eq3'];
for(const [,name,list] of ledger){
  const deps=list.split(/,\s*/).filter(x=>!['propext','Quot.sound','Classical.choice'].includes(x));
  assert.deepEqual(deps,removal.includes(name)?[module+'.alloc.vec.Vec.remove']:[],name);
}

const selection={roots:[...previous.roots,state.writer.root,state.reader.root],
  exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars',source_artifacts:artifacts};
const manifest=save(file('manifest.json'),selection);
const bindings=save(file('bindings.json'),{export_only:names,owned_collections:true});
const compiler=join(bin,'scalar-unit-emit'),mode='--collection-actions';
const {refusals,evidence}=codecControls({f,file,kernel,program,data,proof,header,artifacts,selection,compiler,mode});
copyFileSync(runtime,file('scalar.mjs'));
const driver=join(root,'tools/aeneas_collection_codec_native.rs');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',file('native')]);
const codec=f.run('codec',file('native'),[]).trim().split('\n').map(JSON.parse);
const rows=JSON.stringify({rows:read(model('rows.stdout')),codec});
save(file('rows.stdout'),rows);
const js=file('aeneas.mjs'),repeat=file('repeat.mjs'),legacy=file('legacy.mjs');
for(const dest of [js,repeat]){
  absent(pair(dest));
  f.run(dest===js?'emit':'again',compiler,['aeneas',input,manifest,dest,mode]);
}
matchPair(js,repeat);
f.run('legacy',legacyReference(bin),[llbc,legacy,bindings]);
for(const path of [js,legacy])assert.deepEqual(check(await moduleAt(path),rows),expected);
f.run('roundtrip',process.execPath,[join(root,'tools/todo_json.mjs'),js],undefined,root);
assert.equal(read(input),JSON.stringify(data));
assert.equal(read(cert),proof);
assert.equal(read(lean),text);
assert.equal(read(llbc),artifacts.llbc);
f.receipt.result=expected;
f.receipt.claims=claims;
f.receipt.refusals=refusals;
f.receipt.parent=hash(prior('report.json'));
f.receipt.driver=hash(driver);
f.receipt.storage=hash(law);
f.receipt.hashes=Object.fromEntries([module+'.llbc',module+'.lean','TodoDom.lean','unit.json','Certificate.lean',
  'manifest.json','bindings.json','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','header.json',
  'rows.stdout','codec.stdout','scalar.mjs',...evidence].map(n=>[n,hash(file(n))]));
f.receipt.complete=true;
f.save();
console.log('Storage text',module,expected,claims.length,'claims',refusals,'refusals');
