// Live Result receiver, private kernel and checked two-slot output.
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
const source='tools/cli_equivalence/returned_results.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,48);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['flip','reverse','recover'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
function word(name,tag){return (name==='reverse')===(tag==='err');}
function check(fn,name){
  for(const [x,b,y,...expected] of rows){
    let i=names.indexOf(name)*2;
    for(const tag of ['ok','err']){
      const obj=Object.freeze({[tag]:word(name,tag)?x:b});
      const args=name==='recover'?[obj,y]:[obj];
      const result=fn(...args);
      assert.deepEqual(result,expected[i++]);
      assert.notEqual(result,obj);
      assert.notEqual(result,fn(...args));
    }
  }
  for(const bad of [null,[],{},Object.create({ok:1}),{ok:1,err:1},{other:true}])
    assert.throws(()=>fn(bad,0),invalid);
  for(const tag of ['ok','err']){
    const values=word(name,tag)?[true,false,-1,2**32,1n,NaN,Infinity,1.5]:[1,0,'true',null,undefined,1n];
    for(const v of values)assert.throws(()=>fn({[tag]:v},0),invalid);
  }
  if(name==='recover'){
    assert.throws(()=>fn({},-1),invalid);
    assert.throws(()=>fn({err:true},-1),{name:'RangeError',message:'Expected a Rust u32'});
  }
}
function history(fn,name,tag,flip,cut){
  const trace=[],fault={};
  let active=tag,reads=0;
  const guard=word(name,tag)?3:1;
  function step(...site){trace.push(site);if(trace.length===cut)throw fault;}
  const p=new Proxy({[tag]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);
      assert.equal(k,active);
      reads++;
      const x=word(name,k)?reads:reads%2===1;
      if(flip&&reads===guard){delete t[k];active=k==='ok'?'err':'ok';t[active]=true;}
      return x;
    }
  });
  let result;
  try{result=fn(p,23);}catch(e){assert.equal(e,fault);result='injected';}
  if(cut)assert.equal(result,'injected');
  else assert.equal(reads,guard+Number(name!=='recover'||active==='ok'));
  return {result,trace,active};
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
      for(const tag of ['ok','err']) for(const flip of [false,true]){
        const expected=history(left[name],name,tag,flip);
        assert.deepEqual(history(right[name],name,tag,flip),expected);
        report.histories++;
        for(let i=1;i<=expected.trace.length;i++){
          assert.deepEqual(history(right[name],name,tag,flip,i),history(left[name],name,tag,flip,i));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy:artifacts(path('old')),shared:artifacts(path('shared'))};
    for(const mode of ['ordinary','live','owned']){
      const n=mode==='ordinary'?0:2*selected.length;
      reject(id+'-'+mode,input,config,'ResultExport(FunctionId('+n+'))',strict,
        mode==='ordinary'?[]:['--'+mode+'-payloads']);
    }
  }
  const before=await moduleAt(file(width+'-all-old.mjs')),after=await moduleAt(file(width+'-all-shared.mjs'));
  const late=()=>{let n=0;return {get ok(){return ++n===4?-1:17;}};};
  assert.deepEqual(before.flip(late()),{err:-1});
  assert.throws(()=>after.flip(late()),invalid);
  for(const [label,reason,change] of [
    ['nominal','unknown payload identity',c=>{c[0].Adt[0].id=999;}],
    ['arm','Result payload type mismatch',c=>{c[0].Adt[1]=0;}],
    ['out-type','Result payload type mismatch',c=>{c[0].Adt[0].generics.types.reverse();}],
    ['missing','Result constructor requires one field',c=>{c[1]=[];}],
    ['source','payload local annotation mismatch',c=>{c[1][0].Move.kind.Local=1;}],
    ['multiple','Result constructor requires one field',c=>{c[1].push(c[1][0]);}],
    ['copy','payload Copy witness mismatch',(_,s)=>{s[5].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['place','payload local annotation mismatch',(_,s)=>{s[6].Assign[0].ty.Untagged.Adt.generics.types.reverse();}],
  ]){
    const doc=load(input),s=doc.translated.fun_decls[20].Ok.body.Structured.body.statements.map(x=>x.kind);
    change(s[6].Assign[1].Aggregate,s);
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-flip.json'),'Result input 20: '+reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveResultInputs.lean'));
const step='(some false, none) := by rfl';
assert.equal(model.split(step).length,2);
const changed=save(file('Lost.lean'),model.replace(step,'(none, none) := by rfl'));
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'missing false payload');
save(file('Lost.log'),log);
const errors=[...log.matchAll(/Lost\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'retain_false');
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.refused.length,40);
assert.equal(report.native,1152);
assert.equal(report.histories,48);
assert.equal(report.cuts,352);
save(file('report.json'),report);
console.log('Returned Results',report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
