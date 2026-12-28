// Live scalar Results, fresh pinned extractions, independent production oracle.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-standalone');
const strict=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/result_inputs.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,12);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['selected','error_flag','either','accepted'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
const bool=(name,tag)=>tag==='ok'?name==='accepted':['selected','error_flag'].includes(name);
function check(api,name) {
  const fn=api[name];
  for(const [n,flag,...expected] of rows) {
    let i=names.indexOf(name)*2;
    for(const key of ['ok','err']) {
      const input=Object.freeze({[key]:bool(name,key)?flag:n});
      assert.equal(fn(input),expected[i++]);
    }
  }
  for(const bad of [null,0,[],{},Object.create({ok:1}),{ok:0,err:false},{ok:-1},{err:undefined},
      {ok:1n},{err:2**32},{ok:NaN},{err:'a'},{other:true}]) assert.throws(()=>fn(bad),invalid);
  if(name==='selected') assert(Object.is(fn({ok:-0}),-0));
}
function history(api,name,tag,flip,cut) {
  const trace=[],fault={};
  let active=tag,reads=0;
  function observe(...site) {trace.push(site);if(trace.length===cut) throw fault;}
  const target={get [tag](){return true;}};
  const object=new Proxy(target,{
    ownKeys(t){observe('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){observe('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      observe('read',k);
      assert.equal(k,active);
      const flag=bool(name,k),value=flag?reads%2===0:19+reads;
      reads++;
      if(flip && reads===(flag?1:3)) {
        delete t[k];
        active=k==='ok'?'err':'ok';
        t[active]=value;
      }
      return value;
    }
  });
  let result;
  try {result=api[name](object);} catch(e){assert.equal(e,fault);result='injected';}
  if(cut) assert.equal(result,'injected');
  if(!cut&&!flip) {
    const used=name==='either'||(name==='error_flag'?tag==='err':tag==='ok');
    assert.equal(reads,(bool(name,tag)?1:3)+Number(used));
  }
  return {trace,result,active};
}
function emit(bin,input,config,js) {
  absent(pair(js));
  const p=run(bin,[input,js,config],{PATH:''});
  assert.equal(success(p,js),'');
  assert.equal(p.stderr,'');
  return artifacts(js);
}
function reject(id,input,config,reason,bin=app,flags=[]) {
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(bin,[input,js,config,...flags],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  report.refused.push(id);
}

for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const path=s=>file(id+'-'+s+'.mjs');
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(app,input,config,path('repeat'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const left=await moduleAt(path('old')),right=await moduleAt(path('shared'));
    for(const name of selected) {
      check(left,name);check(right,name);
      report.native+=2*rows.length;
      for(const tag of ['ok','err']) for(const flip of [false,true]) {
        const expected=history(left,name,tag,flip);
        assert.deepEqual(history(right,name,tag,flip),expected);
        report.histories++;
        for(let i=1;i<=expected.trace.length;i++) {
          assert.deepEqual(history(right,name,tag,flip,i),history(left,name,tag,flip,i));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy,shared};
    for(const mode of ['ordinary','live','owned']) reject(id+'-'+mode,input,config,
      'ResultExport(FunctionId(0))',strict,mode==='ordinary'?[]:['--'+mode+'-payloads']);
  }
  const before=await moduleAt(file(width+'-all-old.mjs')),after=await moduleAt(file(width+'-all-shared.mjs'));
  const late=()=>{let n=0;return {get ok(){return ++n===4?-1:17;}};};
  assert.equal(before.selected(late()),-1);
  assert.throws(()=>after.selected(late()),invalid);
  const schema='invalid standard Result declaration';
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  for(const [label,reason,change] of [
    ['foreign',schema,t=>{t.item_meta.is_local=true;}],
    ['variant',schema,t=>{t.kind.Enum[0].name='Other';}],
    ['payload',schema,t=>{t.kind.Enum[0].fields[0].ty.Untagged.TypeVar.Free=1;}],
    ['tag',tag,(_,s)=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['type',tag,(_,s)=>{s[1].Switch.data.branches[0][0].Untagged.kind.Discriminant[0].id=999;}],
    ['copy','Result input 20: payload Copy witness mismatch',(_,s)=>{s[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['branch','Result input 20: Result projection outside selected arm',(_,s)=>{s[3].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0]=1;}],
    ['field','Result input 20: expected product for payload field',(_,s)=>{s[3].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1;}],
    ['unknown','Result input 20: unknown or unselected payload branch',(_,s)=>{s[1].Switch.data.branches[1][1]=9;}],
  ]) {
    const doc=load(input),d=doc.translated.fun_decls[20].Ok;
    const type=doc.translated.type_decls[d.signature.inputs[0].Untagged.Adt.id].Ok;
    change(type,d.body.Structured.body.statements.map(x=>x.kind));
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-selected.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveResultInputs.lean'));
const step='bindStep isOk fun ok => if ok then yes else no';
assert.equal(model.split(step).length,2);
const changed=save(file('Stale.lean'),model.replace(step,
  'fun s => bindStep isOk (fun ok t => if ok then yes t else no s) s'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'lost tag effects in wildcard');
save(file('Stale.log'),log);
const failures=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
// The stale false edge also loses the post-tag state of a signed record
// capture and invalidates text error packing and its no-copy trace.
assert.deepEqual(failures.map(e=>{
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [[...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],e[2]];
}),[
  ['ignored_error','unsolved goals'],
  ['signed_field_fault','unsolved goals'],
  ['text_result_error','unsolved goals'],
  ['text_result_not_copied','Tactic `rfl` failed: The left-hand side'],
]);
assert(log.includes('failed : capture u = (Except.error e, w)'));
assert(log.includes('⊢ (match capture t with'));
assert(log.includes('⊢ t = u'));
assert(log.includes('⊢ s = t'));
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,48);
assert.equal(report.native,384);
save(file('report.json'),report);
console.log('Live Result inputs', report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
