// Checked scalar Option inputs and private Result returns.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const binary=name=>join(build,'package/llbc-emit-js-'+name);
const app=binary('standalone'),reviewed=binary('reviewed'),strict=binary('shared');
const pkg=load(join(build,'package/package.json'));
assert.equal(hash(app),pkg.standalone);
assert.equal(hash(reviewed),pkg.reviewed);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/option_results.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,16);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['wrap','reject','presence'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
function check(fn,name){
  for(const [x,b,...expected] of rows){
    let i=names.indexOf(name)*2;
    for(const obj of [Object.freeze({value:name==='reject'?b:x}),null]){
      const args=name==='reject'?[obj,x]:[obj];
      const result=fn(...args);
      assert.deepEqual(result,expected[i++]);
      assert.notEqual(result,obj);
      assert.notEqual(result,fn(...args));
    }
  }
  for(const bad of [false,0,[],{},Object.create({value:1}),{other:true}])
    assert.throws(()=>fn(bad,0),invalid);
  const values=name==='reject'?[1,0,'true',null,undefined,1n]:[true,false,-1,2**32,1n,NaN,Infinity,1.5];
  for(const value of values)assert.throws(()=>fn({value},0),invalid);
  if(name==='reject'){
    assert.throws(()=>fn({},-1),invalid);
    assert.throws(()=>fn({value:true},-1),{name:'RangeError',message:'Expected a Rust u32'});
  }
}
// Each guard read may see a different valid value. Permit reentry and
// verify that the wildcard performs no binding read after the guard.
function history(fn,name,reenter,cut){
  const trace=[],fault={};
  let reads=0;
  function step(...site){trace.push(site);if(trace.length===cut)throw fault;}
  const obj=new Proxy({value:false,extra:0},{
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);
      assert.equal(k,'value');
      reads++;
      if(reenter&&reads===1)step('nested',fn(null,7));
      return name==='reject'?reads===1:reads;
    }
  });
  let result;
  try{result=fn(obj,23);}catch(e){assert.equal(e,fault);result='injected';}
  if(cut)assert.equal(result,'injected');
  else assert.equal(reads,{wrap:4,reject:2,presence:3}[name]);
  return {result,trace};
}
function reject(id,input,config,reason,bin=app,flags=[]){
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(bin,[input,js,config,...flags],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  report.refused.push(id);
}
for(const width of ['host','wasm32']){
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]){
    const id=width+'-'+selection,selected=selection==='all'?names:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const path=s=>file(id+'-'+s+'.mjs');
    for(const [label,bin] of Object.entries({old,shared:app,repeat:app,reviewed})){
      const js=path(label);
      absent(pair(js));
      const p=run(bin,[input,js,config],{PATH:''});
      assert.equal(success(p,js),'');
      assert.equal(p.stderr,'');
    }
    matchPair(path('shared'),path('reviewed'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const left=await moduleAt(path('old')),right=await moduleAt(path('shared'));
    for(const name of selected){
      check(left[name],name);check(right[name],name);
      report.native+=2*rows.length;
      for(const reenter of [false,true]){
        const expected=history(left[name],name,reenter);
        assert.deepEqual(history(right[name],name,reenter),expected);
        report.histories++;
        for(let i=1;i<=expected.trace.length;i++){
          assert.deepEqual(history(right[name],name,reenter,i),history(left[name],name,reenter,i));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy:artifacts(path('old')),shared:artifacts(path('shared'))};
    for(const mode of ['ordinary','live','owned']){
      const reason=mode==='ordinary'
        ? 'ResultExport(FunctionId(0))'
        :'payload function '+(20+names.indexOf(selected[0]))+': payload type arguments or builtin mismatch';
      reject(id+'-'+mode,input,config,reason,strict,mode==='ordinary'?[]:['--'+mode+'-payloads']);
    }
  }
  const before=await moduleAt(file(width+'-all-old.mjs')),after=await moduleAt(file(width+'-all-shared.mjs'));
  const late=()=>{let n=0;return {get value(){return ++n===4?-1:17;}};};
  assert.deepEqual(before.wrap(late()),{ok:-1});
  assert.throws(()=>after.wrap(late()),invalid);
  const tag='optional record discriminant identity or arm mismatch';
  const field='Some arm requires an immediate copy of its u32 payload';
  for(const [label,reason,change] of [
    ['nominal','scalar Core refuses statement/effect',c=>{c[0].Adt[0].id=999;}],
    ['arm','Result constructor payload type mismatch',c=>{c[0].Adt[1]=1;}],
    ['out-type','Result constructor payload type mismatch',c=>{c[0].Adt[0].generics.types.reverse();}],
    ['missing','Result constructor requires one payload',c=>{c[1]=[];}],
    ['source','payload local annotation mismatch',c=>{c[1][0].Move.kind.Local=1;}],
    ['multiple','Result constructor requires one payload',c=>{c[1].push(c[1][0]);}],
    ['copy','payload Copy witness mismatch',(_,s)=>{s[1].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['place','payload local annotation mismatch',(_,s)=>{s[4].Assign[0].ty.Untagged.Adt.generics.types.reverse();}],
    ['field',field,(_,s)=>{s[1].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0]=0;}],
    ['foreign',tag,(_,s,b)=>{b[0][0].Untagged.kind.Discriminant[0].id=999;}],
    ['duplicate',tag,(_,s,b)=>{b[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['target','optional record switch requires distinct arms',(_,s,b)=>{b[1][1]=0;}],
  ]){
    const doc=load(input),sw=doc.translated.fun_decls[20].Ok.body.Structured.body.statements[1].kind.Switch;
    const s=sw.branches[1].statements.map(x=>x.kind);
    change(s[4].Assign[1].Aggregate,s,sw.data.branches);
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-wrap.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveResultInputs.lean'));
const step='true 3).2 = 4 := by rfl';
assert.equal(model.split(step).length,2);
const changed=save(file('Lost.lean'),model.replace(step,'true 3).2 = 3 := by rfl'));
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'missing selected read');
save(file('Lost.log'),log);
const errors=[...log.matchAll(/Lost\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'present_reads_once');
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.refused.length,48);
assert.equal(report.native,384);
assert.equal(report.histories,24);
assert.equal(report.cuts,108);
save(file('report.json'),report);
console.log('Option to Result',report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
