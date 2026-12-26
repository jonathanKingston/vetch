// Association between the condition, selected shared view and checked result.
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
const source='tools/cli_equivalence/string_choice.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const decoder=new TextDecoder('utf8',{fatal:true,ignoreBOM:true});
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(line=>{
  const [flag,encoded]=JSON.parse(line);
  return [flag,...encoded.map(b=>decoder.decode(Uint8Array.from(b)))];
});
assert.equal(rows.length,50);
const names=['choose','swap','first','repeat'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,refused:[]};

function check(name,before,after) {
  const args=(a,b,s)=>name==='swap'?[a,s,b]:name==='first'?[s,a,b]:[a,b,s];
  for(const [flag,x,y,...expected] of rows) {
    const input=args(x,y,flag),result=expected[names.indexOf(name)];
    assert.equal(before(...input),result);
    assert.equal(after(...input),result);
    report.observations++;
  }
  // A string in the unselected slot still needs validation.
  const hostile=new Proxy({},{get(){throw new Error('unexpected property read');}});
  for(const flag of [true,false]) {
    for(const bad of [null,undefined,1,[],{},hostile,false,'\ud800','\udc00',new String('a')]) {
      for(const input of [args(bad,'ok',flag),args('ok',bad,flag)]) {
        for(const f of [before,after])assert.throws(()=>f(...input),{name:'TypeError',message:'Invalid Rust value'});
        report.invalid++;
      }
    }
  }
  for(const bad of [1,0,'true',null,undefined,{},hostile]) {
    for(const f of [before,after]) assert.throws(()=>f(...args('a','b',bad)),{name:'TypeError',message:'Expected a Rust bool'});
    report.invalid++;
  }
  for(const f of [before,after])assert.throws(()=>f(...args(null,null,null)),
    {name:'TypeError',message:name==='first'?'Expected a Rust bool':'Invalid Rust value'});
  report.invalid++;
}
const changed=[
  ['flag-slot',(_,s)=>{s[2].Assign[1].Use[0].Copy[0].kind.Local=1;}],
  ['flag-copy',(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
  ['discriminant',(_,s)=>{s[3].Switch.data.scrutinee.Value.Move.kind.Local=3;}],
  ['fallback',(_,s)=>{s[3].Switch.data.fallback=1;}],
  ['false-tag',(_,s)=>{s[3].Switch.data.branches[0][0].Untagged.kind.Bool=true;}],
  ['branch-dup',(_,s)=>{s[3].Switch.branches[1].id=s[3].Switch.branches[0].id;}],
  ['extra-effect',(_,s,n)=>{s[3].Switch.branches[0].statements.push(n[0]);}],
  ['yes-bool',(_,s)=>{s[4].Assign[1].Use[0].Copy[0].kind.Local=3;}],
  ['no-owner',(_,s,n)=>{n[0].kind.Assign[1].Use[0].Copy[0].kind.Local=1;}],
  ['yes-metadata',(_,s)=>{s[4].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.generics.regions[0].Body=9;}],
  ['no-region',(_,s,n)=>{n[0].kind.Assign[1].Use[0].Copy[1].Untagged.trait_decl_ref.generics.types[0].Untagged.Ref[0].Body=5;}],
  ['copy-impl',(_,s,n)=>{n[0].kind.Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
  ['yes-cleanup',(_,s)=>{s[5].StorageDead=3;}],
  ['no-cleanup',(_,s,n)=>{n[4].kind.StorageDead=2;}],
  ['no-return',(_,s,n)=>{n[5].kind='UnwindResume';}],
  ['reuse-id',(d,s,n)=>{n[0].id=d.body.Structured.body.statements[4].id;}],
  ['output-binder',d=>{d.signature.output.Untagged.Ref[0].Var.Free=1;}],
  ['input-binder',d=>{d.signature.inputs[1].Untagged.Ref[0].Var.Free=1;}],
  ['variance',d=>{d.generics.regions[0].variance='Covariant';}],
  ['mutable',d=>{d.body.Structured.locals.locals[1].mutable=true;}],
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
  for(const [tag,edit] of changed) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='choose');
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(d,s,s[3].Switch.branches[1].statements);
    assert.notEqual(JSON.stringify(doc),start,tag);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(app,[save(file(id+'.llbc'),doc),js,file(width+'-choose.json')],{PATH:''});
    refusal(p,id,'LLBC emission failed: expected a closed shared string choice',pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,12);
assert.equal(report.observations,1200);
assert.equal(report.invalid,1152);
assert.equal(report.refused.length,40);
const sourceProof=read(join(root,'proof/CoreOwnedText.lean'));
const condition='materialize (if flag then yes else no)';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('SwappedChoice.lean'),sourceProof.replace(condition,'materialize (if flag then no else yes)'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'inverted borrowed choice');
save(file('SwappedChoice.log'),diagnostic);
const errors=[...diagnostic.matchAll(/SwappedChoice\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,3);
for(const [i,e] of errors.entries()) {
  const pos=read(wrong).split('\n').slice(0,Number(e[1])).join('\n');
  const theorem=[...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
  assert.equal(theorem,i<2?'choice_content':'choice_length');
  assert.equal(e[2],i<2?'Type mismatch':'Application type mismatch: The argument');
}
for(const flag of [false,true])assert(diagnostic.includes('chooseView '+flag+' (borrow yes) (borrow no) = some'));
assert(diagnostic.includes('wrong_length (if flag = true then no else yes) h'));
save(file('report.json'),report);
console.log('Borrowed choice',report.observations,'native comparisons,',report.invalid,
  'invalid calls,',report.refused.length,'LLBC refusals and inverted branch rejected');
