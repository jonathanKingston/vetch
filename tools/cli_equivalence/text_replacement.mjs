// String replacement must authenticate construction and both cleanup paths.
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
const source='tools/cli_equivalence/text_replacement.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,64);
const strict=join(build,'package/llbc-emit-js-shared');
const names=['set','update'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function compare(name,a,b){
  const pair=name==='update';
  for(const row of rows){
    const [prior,input,stored,before,after]=row.map(h=>Buffer.from(h,'hex').toString('utf8'));
    for(const fn of [a,b]){
      const arg=pair?{before:prior,title:prior}:{name:prior};
      assert.equal(fn(arg,input),undefined);
      assert.deepEqual(arg,pair?{before,title:after}:{name:stored});
    }
    report.observations++;
  }
  for(const bad of [null,{},[],undefined,0,1n,true,'\ud800','a\udfff','\ude00\ud83d']){
    for(const fn of [a,b]){
      const good=pair?{before:'ok',title:'ok'}:{name:'ok'};
      const broken=pair?{before:'ok',title:bad}:{name:bad};
      const saved={...good};
      assert.throws(()=>fn(good,bad),invalid);
      assert.deepEqual(good,saved);
      assert.throws(()=>fn(broken,'ok'),invalid);
      assert.throws(()=>fn(broken,bad),invalid);
    }
    report.invalid+=3;
  }
}
function replay(name,fn,cut=0,after=false){
  const pair=name==='update';
  const state=pair?{before:'old',title:'old'}:{name:'old'};
  const trace=[],fault={};
  function step(...s){trace.push(s);if(trace.length===cut)throw fault;}
  let threw=false;
  const shell=new Proxy(state,{
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){step('get',k);return t[k];},
    set(t,k,v){step('set',k,v);t[k]=v+'!';if(after)throw fault;return true;}
  });
  try{assert.equal(fn(shell,'e\u0301\0🦀'),undefined);}
  catch(e){assert.equal(e,fault);threw=true;}
  return {state,trace,threw};
}
function histories(name,a,b){
  const pair=name==='update',key=pair?'title':'name';
  const expected=replay(name,a);
  assert(!expected.threw);
  assert.deepEqual(expected.trace,[...(pair?[['own','before'],['get','before']]:[]),
    ['own',key],['get',key],['set',key,'e\u0301\0🦀']]);
  assert.deepEqual(replay(name,b),expected);
  report.histories++;
  for(let cut=1;cut<=expected.trace.length;cut++){
    const prior=replay(name,a,cut);
    assert(prior.threw);
    assert.deepEqual(replay(name,b,cut),prior);
    report.cuts++;
  }
  const committed=replay(name,a,0,true);
  assert(committed.threw);
  assert.equal(committed.state[key],'e\u0301\0🦀!');
  assert.deepEqual(replay(name,b,0,true),committed);
  report.late++;
}
const bad='editing requires its original closed call, branch and store schedule';
const cleanup='editing requires its original scope and unwind order';
const pointer='wire release requires exact generated drop instantiation';
const edges=s=>s[6].Drop.on_unwind.statements;
const nested=s=>edges(s)[1].kind.Drop;
const mutations=[
 ['set','copy',bad,(_,s)=>{s[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
 ['set','binder',bad,d=>{d.generics.regions[1].late_bound=false;}],
 ['set','alias',bad,(_,s)=>{s[4].Call.call.func.Regular.generics.regions[0].Body=7;}],
 ['set','operand',bad,(_,s)=>{s[4].Call.call.args[0].Move.kind.Local=2;}],
 ['set','constructor',bad,(_,s)=>{s[4].Call.call.func.Regular.kind.Fun=s[6].Drop.fn_ptr.kind.Fun;}],
 ['set','cleanup',cleanup,(_,s)=>{s[4].Call.on_unwind.statements[0].kind.StorageDead=1;}],
 ['set','glue',pointer,(_,s)=>{s[6].Drop.fn_ptr.kind.Fun=9999;}],
 ['set','retire',pointer,(_,s)=>{s[9].Drop.kind='Unconditional';}],
 ['set','replay',cleanup,(_,s)=>{edges(s)[0].kind.Assign[1].Use[0].Move.kind.Local=4;}],
 ['set','unwind-drop',pointer,(_,s)=>{nested(s).fn_ptr.kind.Fun=9999;}],
 ['set','unwind-panic',cleanup,(_,s)=>{nested(s).on_unwind.statements[2].kind.UnwindTerminate[1].id=9999;}],
 ['set','duplicate-site',cleanup,(_,s)=>{edges(s)[0].id=edges(s)[1].id;}],
 ['set','cleanup-order',cleanup,(_,s)=>{s[9].Drop.on_unwind.statements[1].kind.StorageDead=2;}],
 ['update','other-field',cleanup,(_,s)=>{s[7].Assign[0].kind.Projection[1].Field[1]=0;}],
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
  const blocked='unsupported storage-plan builtin';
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
assert.equal(report.invalid,240);
assert.equal(report.histories,4);
assert.equal(report.cuts,16);
assert.equal(report.late,4);
assert.equal(report.refused.length,32);
const model=read(join(root,'proof/LiveScalarFields.lean'));
const result='0 = (2, .error ())';
assert.equal(model.split(result).length,2);
const stale=save(file('Stale.lean'),model.replace(result,'0 = (1, .error ())'));
const check=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,stale]);
const log=requireKernelFalseClaim(check,'forgetting a throwing setter effect');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/Stale\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'text_store_trace');
save(file('report.json'),report);
console.log('Text replacement',report.observations,'native comparisons,',report.invalid,'invalid inputs,',
  report.cuts,'injected exceptions,',report.refused.length,'refusals and lost write rejected');
