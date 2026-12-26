// Resolve nested fields again after entry validation.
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
const source='tools/cli_equivalence/nested_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,64);
const strict=join(build,'package/llbc-emit-js-shared');
const names=['write','deep'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function compare(name,a,b) {
  const deep=name==='deep';
  for(const [x,y,left,right,rank] of rows) {
    for(const fn of [a,b]) {
      const child={x},view={at:child},outer={rank:3,content:view};
      assert.equal(fn(deep?outer:view,y),undefined);
      assert.equal(child.x,deep?right:left);
      assert.equal(outer.rank,rank);
      assert.equal(outer.content,view);
      assert.equal(view.at,child);
    }
    report.observations++;
  }
  for(const bad of [null,[],{},2**33,'',undefined,-1,2**32,3.1,NaN,true]) {
    for(const fn of [a,b]){
      const view={at:{x:3}},good=deep?{rank:2,content:view}:view;
      assert.throws(()=>fn(good,bad),{name:'RangeError',message:'Expected a Rust u32'});
      assert.equal(view.at.x,3);
      for(const at of [bad,{x:bad}]){
        const malformed=deep?{rank:2,content:{at}}:{at};
        assert.throws(()=>fn(malformed,1),invalid);
        assert.throws(()=>fn(malformed,bad),invalid);
      }
    }
    report.invalid+=5;
  }
}
function replay(name,fn,cut=0,after=false){
  const trace=[],fault={},deep=name==='deep';
  const old={x:7},fresh={x:9},other={x:11};
  function point(...site){
    trace.push(site);
    if(trace.length===cut)throw fault;
  }
  function observe(t,id,read=k=>t[k]){
    return new Proxy(t,{
      getOwnPropertyDescriptor(t,k){point('own',id,k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k){point('get',id,k);return read(k);},
      set(t,k,v){
        point('set',id,k,v);t[k]=v+1;
        if(after)throw fault;
        return true;
      }
    });
  }
  const x=observe(old,'old'),y=observe(fresh,'fresh'),z=observe(other,'other');
  let checked=false;
  // The third x observation finishes the guard. For the deep case the
  // old intermediate is deliberately wrong for the subsequent store.
  let reads=0;
  const original=observe({at:x},'view',()=>{
    if(checked)return deep?z:y;
    if(++reads===7)checked=true;
    return x;
  });
  const replacement=observe({at:y},'replacement');
  const window=observe({rank:1,content:original},'window',
    k=>k==='rank'?1:checked?replacement:original);
  let threw=false;
  try {assert.equal(fn(deep?window:original,17),undefined);}
  catch(e){assert.equal(e,fault);threw=true;}
  return {trace,old,fresh,other,threw};
}
function histories(name,a,b){
  const expected=replay(name,a),deep=name==='deep';
  assert.deepEqual([expected.old.x,expected.fresh.x,expected.other.x,expected.threw],[7,18,11,false]);
  assert.equal(expected.trace.length,deep?31:14);
  assert.deepEqual(expected.trace.slice(deep?-3:-2),[
    ...(deep?[['get','window','content']]:[]),
    ['get',deep?'replacement':'view','at'],['set','fresh','x',17]]);
  assert.deepEqual(replay(name,b),expected);
  report.histories++;
  for(let cut=1;cut<=expected.trace.length;cut++){
    const interrupted=replay(name,a,cut);
    assert(interrupted.threw);
    assert.deepEqual(replay(name,b,cut),interrupted);
    report.cuts++;
  }
  const committed=replay(name,a,0,true);
  assert(committed.threw);
  assert.equal(committed.fresh.x,18);
  assert.deepEqual(replay(name,b,0,true),committed);
  report.late++;
}
const bad='expected a checked nested u32 store';
const field='invalid nested store projection';
const mutations=[
 ['write','region',bad,d=>{d.body.Structured.bound_body_regions=3;}],
 ['write','binder',bad,d=>{d.generics.regions[0].late_bound=false;}],
 ['write','mutable',bad,d=>{d.body.Structured.locals.locals[1].mutable=true;}],
 ['write','proof',bad,(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
 ['write','move',bad,(_,s)=>{s[3].Assign[1].Use[0].Move.kind.Local=2;}],
 ['write','duplicate-id',bad,d=>{const s=d.body.Structured.body.statements;s[3].id=s[2].id;}],
 ['write','late-use',bad,d=>{const s=d.body.Structured.body.statements;[s[6],s[7]]=[s[7],s[6]];}],
 ['write','leaf',field,(_,s)=>{s[3].Assign[0].kind.Projection[1].Field[1]=7;}],
 ['write','root',field,(_,s)=>{s[3].Assign[0].kind.Projection[0].kind.Projection[0].kind.Projection[0].kind.Local=2;}],
 ['write','variant',field,(_,s)=>{s[3].Assign[0].kind.Projection[1].Field[0]=0;}],
 ['deep','child',field,(_,s)=>{s[3].Assign[0].kind.Projection[0].kind.Projection[1].Field[1]=8;}],
 ['deep','nominal',field,(_,s)=>{s[3].Assign[0].kind.Projection[0].ty.Untagged.Adt.id=9999;}],
];
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const selected=selection==='all'?names:[selection];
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
    for(const name of selected) {
      compare(name,before[name],after[name]);
      if(selection==='all')histories(name,before[name],after[name]);
    }
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  function deny(tag,bin,path,spec,reason) {
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(bin,[path,js,spec],{PATH:''});
    refusal(p,id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  const spec=file(width+'-all.json');
  const blocked='storage plan refuses public or returned references';
  deny('strict',strict,input,spec,blocked);
  deny('bare',app,input,save(file(width+'-bare.json'),{}),blocked);
  for(const [name,tag,reason,edit] of mutations) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(d,s);
    assert.notEqual(JSON.stringify(doc),start,tag);
    deny(tag,app,save(file(width+'-'+tag+'.llbc'),doc),spec,reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,6);
assert.equal(report.observations,512);
assert.equal(report.invalid,440);
assert.equal(report.histories,4);
assert.equal(report.cuts,90);
assert.equal(report.late,4);
assert.equal(report.refused.length,28);
const model=read(join(root,'proof/LiveScalarFields.lean'));
const result='0 5 = (15, .ok ())';
assert.equal(model.split(result).length,2);
const stale=save(file('Stale.lean'),model.replace(result,'0 5 = (14, .ok ())'));
const check=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,stale]);
const log=requireKernelFalseClaim(check,'reusing an earlier child');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/Stale\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'fresh_target');
save(file('report.json'),report);
console.log('Nested stores',report.observations,'native comparisons,',report.invalid,'invalid inputs,',
  report.cuts,'injected exceptions,',report.refused.length,'refusals and stale child rejected');
