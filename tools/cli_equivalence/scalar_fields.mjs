// Same Charon documents, independent reference executable, no hosted authority.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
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
const source='tools/cli_equivalence/scalar_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,20);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},observations:0,stricter:0,refused:[],cuts:0,histories:0};
const copies=['read_tag','read_flag'];
const names=['flip','toggle','inc','replace',...copies];
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),'');
  assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}

const reviewed=join(build,'package/llbc-emit-js-reviewed');
assert.equal(hash(reviewed),load(join(build,'package/package.json')).reviewed);
const malformed={name:'TypeError',message:'Invalid Rust value'};
const badBool={name:'TypeError',message:'Expected a Rust bool'};
const withArg=name=>name==='toggle'||name==='replace';
function native(api,name) {
  for(const [tag,active,b,fx,fy,tx,result,ty,ix,iy,rx,ry] of rows) {
    const x={tag,active};
    assert.equal(api[name](x,b),name==='toggle'?result:undefined);
    const [n,flag]={flip:[fx,fy],toggle:[tx,ty],inc:[ix,iy],replace:[rx,ry]}[name];
    assert.deepEqual(x,{tag:n,active:flag});
  }
  for(const x of [null,[],{},Object.create({tag:1,active:true}),{tag:-1,active:true},{tag:1,active:1}])
    assert.throws(()=>api[name](x,true),malformed);
  if(withArg(name)){
    const x={tag:9,active:false};
    assert.throws(()=>api[name](x,1),badBool);
    assert.deepEqual(x,{tag:9,active:false});
  }
}

function observe(api,name,mode,cut=0) {
  const target={tag:0xffffffff,active:false},trace=[],fault={};
  const counts={tag:0,active:0};
  function mark(...args) {
    trace.push(args);
    if(trace.length===cut) throw fault;
  }
  const proxy=new Proxy(target,{
    getOwnPropertyDescriptor(x,k){mark('own',k);return Reflect.getOwnPropertyDescriptor(x,k);},
    get(x,k){
      mark('get',k);
      const n=++counts[k];
      if(mode==='moving' && k==='tag' && n===4) return 9;
      if(k==='active' && n===2) {
        if(mode==='invalid') return 1;
        if(mode==='moving') return !x[k];
      }
      return x[k];
    },
    set(x,k,v){
      mark('set',k,v);
      x[k]=mode==='setter' && k==='active'?!v:v;
      mark('committed',k,x[k]);
      return true;
    }
  });
  let result;
  try { result={value:api[name](proxy,mode==='bad'?1:true)}; }
  catch(e) {
    if(e===fault) result={interrupted:true};
    else {assert(e instanceof TypeError);result={name:e.name,message:e.message};}
  }
  if(cut) assert(result.interrupted);
  return {trace,result,target};
}
// Alias cases are JavaScript controls. Safe Rust supplies separate
// objects for &mut and & arguments.
function copyHistory(api,name,mode,cut=0){
  const trace=[],fault={},alias=mode==='alias';
  function mark(...args){
    trace.push(args);
    if(trace.length===cut) throw fault;
  }
  const dst={tag:4,active:false}, src=alias?dst:{tag:8,active:true};
  function watch(label,x){
    const reads={tag:0,active:0};
    return new Proxy(x,{
      getOwnPropertyDescriptor(o,key){
        mark(label,'own',key);return Reflect.getOwnPropertyDescriptor(o,key);
      },
      get(o,key){
        mark(label,'get',key);
        const n=++reads[key],guard=(key==='tag'?3:1)*(alias?2:1);
        if(n>guard) {
          if(mode==='invalid') return key==='tag'?-1:42;
          if(mode==='moving'||alias) return key==='tag'?19:!o.active;
        }
        return o[key];
      },
      set(o,key,value){
        mark(label,'set',key,value);
        o[key]=value;
        mark(label,'after',key,value);
        return true;
      }
    });
  }
  const to=watch('dst',dst),from=alias?to:watch('src',src);
  let result;
  try { result={value:api[name](to,from)}; }
  catch(e) {
    if(e===fault) result={interrupted:true};
    else {
      assert(e instanceof TypeError || e instanceof RangeError);
      result={name:e.name,message:e.message};
    }
  }
  if(cut) assert(result.interrupted);
  return {trace,result,dst,src};
}

function compareCopy(a,b,name){
  const word=name==='read_tag',key=word?'tag':'active';
  for(const api of [a,b]) {
    for(const row of rows){
      const [tag,active,flag]=row,[tagA,flagA,tagB,flagB]=row.slice(12);
      const dst={tag,active},src=Object.freeze({tag:(~tag)>>>0,active:flag});
      assert.equal(api[name](dst,src),undefined);
      assert.deepEqual(dst,word?{tag:tagA,active:flagA}:{tag:tagB,active:flagB});
    }
    const dst={tag:4,active:true};
    for(const invalid of [null,[],{},Object.create(dst),{tag:-1,active:false},{tag:0,active:0}]) {
      assert.throws(()=>api[name](dst,invalid),malformed);
      assert.throws(()=>api[name](invalid,dst),malformed);
      assert.deepEqual(dst,{tag:4,active:true});
    }
  }
  report.observations+=rows.length;
  for(const mode of ['stable','moving','alias']){
    const expected=copyHistory(a,name,mode);
    assert.deepEqual(copyHistory(b,name,mode),expected);
    const label=mode==='alias'?'dst':'src';
    const guard=n=>[['own','tag'],['get','tag'],['get','tag'],['get','tag'],['own','active'],['get','active']]
      .map(e=>[n,...e]);
    assert.deepEqual(expected.trace.slice(0,13),[...guard('dst'),...guard(label),[label,'get',key]]);
    assert.deepEqual(expected.trace.slice(13),[['dst','set',key,expected.dst[key]],['dst','after',key,expected.dst[key]]]);
    assert.deepEqual(expected.result,{value:undefined});
    if(mode==='alias') assert.equal(expected.dst[key],word?19:true);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++) {
      assert.deepEqual(copyHistory(b,name,mode,cut),copyHistory(a,name,mode,cut));
      report.cuts++;
    }
  }
  const late=copyHistory(b,name,'invalid');
  assert.deepEqual(late.result,word?{name:'RangeError',message:'Expected a Rust u32'}:badBool);
  assert.deepEqual(late.dst,{tag:4,active:false});
  const before=copyHistory(a,name,'invalid');
  assert.equal(before.dst[key],word?-1:42);
  assert.deepEqual(late.trace,before.trace.slice(0,13));
  report.stricter++;
}

function compare(a,b,name) {
  if(copies.includes(name)) return compareCopy(a,b,name);
  native(a,name);native(b,name);
  report.observations+=rows.length;
  for(const mode of ['stable','moving','setter',...(withArg(name)?['bad']:[])]) {
    const expected=observe(a,name,mode);
    assert.deepEqual(observe(b,name,mode),expected);
    assert.deepEqual(expected.trace.slice(0,6),[
      ['own','tag'],['get','tag'],['get','tag'],['get','tag'],['own','active'],['get','active']]);
    if(mode==='setter'&&name==='toggle') assert.deepEqual(expected.result,{value:false});
    if(mode==='moving'&&name==='inc') assert.equal(expected.target.tag,10);
    if(mode==='stable'&&name==='inc') assert.equal(expected.target.tag,0);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++){
      assert.deepEqual(observe(b,name,mode,cut),observe(a,name,mode,cut));
      report.cuts++;
    }
  }
  if(name==='toggle') {
    // Legacy returns the hostile getter result even though it is not a bool.
    const before=observe(a,name,'invalid'),after=observe(b,name,'invalid');
    assert.deepEqual(before.result,{value:1});
    assert.deepEqual(after.result,badBool);
    assert.deepEqual(after.trace,before.trace);
    assert.deepEqual(after.target,before.target);
    report.stricter++;
  }
}
const bad='expected a closed scalar field update';
const slot='invalid word update storage or value';
const operand='invalid word update operand or Copy evidence';
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(reviewed,input,config,path('reviewed'));
    matchPair(path('shared'),path('reviewed'));
    emit(app,input,config,path('again'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const name of selected) compare(a,b,name);
    report.pairs[id]={input:digest,legacy,shared};
    if(selection!=='all') {
      const reason='storage plan refuses public or returned references';
      reject(id+'-strict',input,config,reason,strict);
      const bare=save(file(id+'-bare.json'),{export_only:selected});
      reject(id+'-bare',input,bare,reason);
    }
  }
  for(const [name,label,reason,change] of [

    ['read_tag','second-binder',bad,d=>{d.generics.regions[1].index=0;}],
    ['read_tag','second-free',bad,d=>{d.signature.inputs[1].Untagged.Ref[0].Var.Free=0;}],
    ['read_tag','second-region',bad,d=>{d.body.Structured.locals.locals[2].ty.Untagged.Ref[0].Body=1;}],
    ['read_tag','second-borrow',bad,d=>{d.body.Structured.locals.locals[2].ty.Untagged.Ref[2]='Mut';}],
    ['read_tag','second-nominal',bad,d=>{d.body.Structured.locals.locals[2].ty.Untagged.Ref[1].Untagged.Adt.id=88;}],
    ['read_flag','source-role',slot,(_,s)=>{s[2].Assign[1].Use[0].Copy[0]=s[3].Assign[0];}],
    ['read_flag','dest-role',slot,(_,s)=>{s[3].Assign[0]=s[2].Assign[1].Use[0].Copy[0];}],
    ['read_flag','field-identity',slot,(_,s)=>{s[2].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=0;}],
    ['read_flag','dead-source',slot,d=>{
      const seq=d.body.Structured.body.statements;
      seq.splice(2,0,seq.splice(6,1)[0]);
    }],
    ['flip','operator',operand,(_,s)=>{s[3].Assign[1].UnaryOp[0]='Neg';}],
    ['flip','copy',operand,(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
    ['flip','type',slot,(_,s)=>{s[3].Assign[0].kind.Projection[1].Field[1]=0;}],
    ['flip','slot',slot,(_,s)=>{s[3].Assign[1].UnaryOp[1].Move.kind.Local=1;}],
    ['toggle','reuse',slot,(_,s)=>{s[5].Assign[1].Use[0].Copy[0]=s[2].Assign[0];}],
    ['toggle','arg-type',bad,d=>{d.body.Structured.locals.locals[2].ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};}],
    ['toggle','wrong-read',slot,(_,s)=>{s[5].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=0;}],
    ['inc','wrong-target',operand,(d,s)=>{s[4].Call.call.func.Regular.kind.Fun=d.def_id;}],
    ['inc','unsafe',operand,(_,s)=>{s[4].Call.call.safety='Unsafe';}],
    ['inc','spill',slot,(_,s)=>{s[4].Call.on_unwind.statements[0].kind.StorageDead=3;}],
    ['inc','duplicate',bad,(d,s)=>{s[4].Call.on_unwind.statements[1].id=d.body.Structured.body.statements[2].id;}],
    ['inc','cleanup','scalar Core refuses call unwind effects',(_,s)=>{s[4].Call.on_unwind.statements[0].kind='Return';}],
    ['inc','local','invalid inherent integer method identity',(_,s,t)=>{
      t.fun_decls[s[4].Call.call.func.Regular.kind.Fun].Ok.item_meta.is_local=true;
    }],
  ]){
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(s=>s.kind),doc.translated);
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();

const model=read(join(root,'proof/LiveScalarFields.lean'));
for(const [id,from,to,theorem] of [
  ['Stale','=> read next','=> let _ := next; read s','fresh_bool'],
  ['Wrap','fun n => n + 1','fun n => n + 0','wrapping_boundary']
]) {
  assert.equal(model.split(from).length,2);
  const path=save(file(id+'.lean'),model.replace(from,to));
  const proc=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,path]);
  const log=requireLeanRejection(proc,id);
  save(file(id+'.log'),log);
  const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1);
  const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem);
  if(id==='Stale') {
    assert.equal(errors[0][2],'unsolved goals');
    assert(log.includes('⊢ read s = read next'));
  } else assert(errors[0][2].startsWith('Tactic `rfl` failed'));
}
const receiver='modify (read src) id (write dst)';
assert.equal(model.split(receiver).length,2);
const wrong=save(file('WrongArgument.lean'),model.replace(receiver,
  'let _ := src; modify (read dst) id (write dst)'));
const badRead=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,wrong]),'read through destination');
save(file('WrongArgument.log'),badRead);
const failures=[...badRead.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.deepEqual(failures.map(e=>{
  assert.equal(e[2],'unsolved goals');
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),['copy_after_get','source_failed','transfer_failed_first','transfer_second']);
// Each failed claim must still be about observing the wrong receiver.
// Extra diagnostics, even unused simp warnings, are not proof evidence.
for (const [i, failure] of failures.entries()) {
  const section=badRead.slice(failure.index,failures[i+1]?.index);
  assert.match(section,/read src s = /);
  assert.match(section,/⊢ \(match\s+(?:match )?read dst s with/);
}
assert.equal(Object.keys(report.pairs).length,14);
assert.equal(report.refused.length,68);
assert.equal(report.stricter,12);
save(file('report.json'),report);
console.log('Mixed field updates',report.observations,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
