// A live scalar transfer must keep both arguments, all guards and both writes.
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
const source='tools/cli_equivalence/paired_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,64);
const strict=join(build,'package/llbc-emit-js-shared');
const names=['copy','take'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function compare(name,a,b) {
  const simple=name==='copy';
  for(const [x,y,n,m,k,v,l,w] of rows) {
    const expected=simple?[{n},{n:m}]:[{key:k,value:v},{key:l,value:w}];
    for(const fn of [a,b]) {
      const args=simple?[{n:x},{n:y}]:[{key:x,value:3},{key:4,value:y}];
      assert.equal(fn(...args),undefined);
      assert.deepEqual(args,expected);
    }
    report.observations++;
  }
  for (const bad of [null,[],{},2**33,'',undefined,-1,2**32,3.1,NaN,true]) {
    for(const fn of [a,b]) {
      const good=simple?{n:7}:{key:7,value:3};
      const malformed=simple?{n:bad}:{key:9,value:bad};
      for(const x of [malformed,bad]){
        const before=structuredClone(good);
        assert.throws(()=>fn(good,x),invalid);
        assert.throws(()=>fn(x,good),invalid);
        assert.deepEqual(good,before);
      }
    }
    report.invalid+=4;
  }
}
function replay(name,fn,alias,cut=0,late=false) {
  const fault={},trace=[],simple=name==='copy';
  const left=simple?{n:3}:{key:3,value:7};
  const right=alias?left:(simple?{n:4}:{key:4,value:8});
  function step(...site) {
    trace.push(site);
    if(trace.length===cut)throw fault;
  }
  const guard=simple?8:16;
  function watch(t,label){
    return new Proxy(t,{
      getOwnPropertyDescriptor(t,k){step('own',label,k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k){
        step('get',label,k);
        if(trace.length===guard+1)return late?null:23;
        return t[k];
      },
      set(t,k,v){
        step('set',label,k,v);
        t[k]=v+1;
        return true;
      }
    });
  }
  const a=watch(left,1),b=alias?a:watch(right,2);
  let failure=null;
  try{assert.equal(fn(a,b),undefined);}catch(e){
    if(e===fault)failure='injected';
    else if(late && e instanceof RangeError) failure=e.message;
    else throw e;
  }
  return {trace,left,right,failure};
}
function histories(name,a,b) {
  const simple=name==='copy',src=simple?'n':'value',dst=simple?'n':'key';
  for(const alias of [false,true]) {
    const second=alias?1:2;
    const expected=replay(name,a,alias);
    assert.equal(expected.failure,null);
    assert.equal(expected.trace.length,simple?11:19);
    assert.deepEqual(expected.trace.slice(-3),[
      ['get',second,src],['set',1,dst,23],['set',second,src,simple?0:17]]);
    assert.deepEqual(replay(name,b,alias),expected);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++) {
      const prior=replay(name,a,alias,cut);
      assert.equal(prior.failure,'injected');
      if(cut===expected.trace.length)assert.equal(prior.left[dst],24);
      assert.deepEqual(replay(name,b,alias,cut),prior);
      report.cuts++;
    }
    const legacy=replay(name,a,alias,0,true);
    const late=replay(name,b,alias,0,true);
    assert.equal(legacy.failure,null);
    assert.equal(late.failure,'Expected a Rust u32');
    assert.deepEqual(late.trace,legacy.trace.slice(0,-2));
    report.late++;
  }
}
const bad='expected a closed scalar field update';
const slot='invalid word update storage or value';
const operand='invalid word update operand or Copy evidence';
const mutations=[
 ['copy','binder',bad,d=>{d.generics.regions[1].late_bound=false;}],
 ['copy','free',bad,d=>{d.signature.inputs[1].Untagged.Ref[0].Var.Free=0;}],
 ['copy','body',bad,d=>{d.body.Structured.locals.locals[2].ty.Untagged.Ref[0].Body=1;}],
 ['copy','borrow',bad,d=>{d.body.Structured.locals.locals[2].ty.Untagged.Ref[2]='Shared';}],
 ['copy','copy-impl',operand,(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
 ['copy','from-first',slot,(_,s)=>{s[2].Assign[1].Use[0].Copy[0]=s[3].Assign[0];}],
 ['copy','to-second',bad,(_,s)=>{s[3].Assign[0]=s[5].Assign[0];}],
 ['copy','reset-first',bad,(_,s)=>{s[5].Assign[0]=s[3].Assign[0];}],
 ['copy','dead',slot,(_,s)=>{s[4].StorageDead=2;}],
 ['copy','duplicate-id',bad,d=>{const s=d.body.Structured.body.statements;s[3].id=s[2].id;}],
 ['take','wrong-reset-field',bad,(_,s)=>{s[5].Assign[0].kind.Projection[1].Field[1]=0;}],
 ['take','missing-reset',bad,d=>{d.body.Structured.body.statements.splice(5,1);}],
 ['take','reset-before-copy',bad,d=>{const s=d.body.Structured.body.statements;[s[3],s[4],s[5]]=[s[5],s[3],s[4]];}],
 ['take','bad-word',operand,(_,s)=>{s[5].Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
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
assert.equal(report.invalid,352);
assert.equal(report.histories,8);
assert.equal(report.cuts,120);
assert.equal(report.late,8);
assert.equal(report.refused.length,32);
const model=read(join(root,'proof/LiveScalarFields.lean'));
const result='[] = ([23, 7], .ok ())';
assert.equal(model.split(result).length,2);
const stale=save(file('Stale.lean'),model.replace(result,'[] = ([7, 23], .ok ())'));
const check=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,stale]);
const log=requireKernelFalseClaim(check,'reordering writes on an alias');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/Stale\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'transfer_alias_trace');
save(file('report.json'),report);
console.log('Two live receivers',report.observations,'native comparisons,',report.invalid,'invalid inputs,',
  report.cuts,'injected exceptions,',report.refused.length,'refusals and reversed writes rejected');
