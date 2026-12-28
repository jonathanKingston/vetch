// Conditional String moves with both argument orders and branch polarities.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(s=>resolve(s));
mkdirSync(out);
const file=n=>join(out,n);
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const packageInfo=load(join(build,'package/package.json'));
assert.equal(hash(app),packageInfo.reviewed);
assert.equal(hash(direct),packageInfo.standalone);
const contracts=new Contracts(out);
const source='tools/cli_equivalence/optional_text.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const decoder=new TextDecoder('utf8',{fatal:true,ignoreBOM:true});
const decode=hex=>decoder.decode(Buffer.from(hex,'hex'));
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(line=>{
  const [hex,flag,...expected]=JSON.parse(line);
  return [decode(hex),flag,...expected.map(x=>x===null?null:{value:decode(x)})];
});
assert.equal(rows.length,24);
const names=['present','reversed'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,refused:[]};
function check(name,before,after){
  const args=(x,b)=>name==='present'?[x,b]:[b,x];
  for(const [x,b,...expected] of rows){
    for(const fn of [before,after]){
      const value=fn(...args(x,b));
      assert.deepEqual(value,expected[names.indexOf(name)]);
      if(value!==null){
        value.value='mutated';
        assert.deepEqual(fn(...args(x,b)),expected[names.indexOf(name)]);
      }
    }
    report.observations++;
  }
  const hostile=new Proxy({},{get(){throw new Error('unexpected property read');}});
  function invalid(input,message){
    for(const fn of [before,after])assert.throws(()=>fn(...input),{name:'TypeError',message});
    report.invalid++;
  }
  for(const flag of [true,false]) for(const bad of [null,undefined,1,[],{},hostile,false,'\ud800','\udc00',new String('a')])
    invalid(args(bad,flag),'Invalid Rust value');
  for(const bad of [1,0,'true',null,undefined,{},hostile])invalid(args('a',bad),'Expected a Rust bool');
  invalid(args(null,null),name==='present'?'Invalid Rust value':'Expected a Rust bool');
}
const changed=[
  ['flag-slot',s=>{s[2].Assign[1].Use[0].Copy[0].kind.Local=1;}],
  ['flag-copy',s=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
  ['fallback',s=>{s[3].Switch.data.fallback=1;}],
  ['polarity',s=>{s[3].Switch.data.branches[0][0].Untagged.kind.Bool=true;}],
  ['source',(_,a)=>{a[1].Assign[1].Use[0].Move.kind.Local=4;}],
  ['payload',(_,a)=>{a[2].Assign[1].Aggregate[1][0].Move.kind.Local=1;}],
  ['arm',(_,a)=>{a[2].Assign[1].Aggregate[0].Adt[1]=0;}],
  ['type',(_,a)=>{a[2].Assign[1].Aggregate[0].Adt[0].id=999;}],
  ['none',s=>{s[3].Switch.branches[1].statements[0].kind.Assign[1].Aggregate[0].Adt[1]=1;}],
  ['reuse',s=>{s[3].Switch.branches[1].id=s[3].Switch.branches[0].id;}],
  ['glue',s=>{s[5].Drop.fn_ptr.kind.Fun=999;},true],
  ['scope',s=>{s[5].Drop.fn_ptr.generics.regions[0].Body=1;},true],
  ['drop',(_,a)=>{a[3].Drop.kind='Precise';},true],
  ['release',(_,a)=>{a[3].Drop.place.kind.Local=1;},true],
  ['resume',s=>{s[5].Drop.on_unwind.statements.at(-1).kind='Return';},true],
  ['cleanup',(_,a)=>{a[3].Drop.on_unwind.statements[0].kind.Drop.place.kind.Local=4;},true],
  ['double',(_,a)=>{a[3].Drop.on_unwind.statements[0].kind.Drop.on_unwind.statements[2].kind.UnwindTerminate[1].id=999;},true],
];
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]) {
    const selected=selection==='all'?names:selection==='reverse'?[...names].reverse():[selection];
    const prefix=width+'-'+selection,path=side=>file(prefix+'-'+side+'.mjs');
    const spec=save(file(prefix+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    for(const [side,bin] of [['old',old],['direct',direct],['reviewed',app],['repeat',app]]) {
      absent(pair(path(side)));
      const p=run(bin,[input,path(side),spec],{PATH:''});
      assert.equal(success(p,prefix+' '+side),'');
      assert.equal(p.stderr,'');
    }
    matchPair(path('reviewed'),path('repeat'));
    matchPair(path('reviewed'),path('direct'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('reviewed'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const before=await moduleAt(path('old')),after=await moduleAt(path('reviewed'));
    assert.deepEqual(Object.keys(after).sort(),[...selected].sort());
    for(const name of selected) check(name,before[name],after[name]);
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  for(const [tag,edit,cleanup] of changed) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='present');
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(s,s[3].Switch.branches[0].statements.map(t=>t.kind));
    assert.notEqual(JSON.stringify(doc),start,tag);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(app,[save(file(id+'.llbc'),doc),js,file(width+'-present.json')],{PATH:''});
    refusal(p,id,'LLBC emission failed: '+(cleanup?'invalid conditional String cleanup':'expected a conditional owned String transfer'),pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,288);
assert.equal(report.invalid,336);
assert.equal(report.refused.length,34);
const sourceProof=read(join(root,'proof/LlbcClosedTextCall.lean'));
const condition='(finish (moveWhen true "")).1 = some ""';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('LostEmpty.lean'),sourceProof.replace(condition,'(finish (moveWhen true "")).1 = none'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'lost empty string');
save(file('LostEmpty.log'),diagnostic);
const errors=[...diagnostic.matchAll(/LostEmpty\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'empty_kept');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Optional text',report.observations,'native comparisons,',report.invalid,
  'invalid calls,',report.refused.length,'LLBC refusals and lost empty value rejected');
