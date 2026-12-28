// Live nominal products under the unhosted entry, with the legacy
// artifact produced separately from each unchanged Charon document.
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
const source='tools/cli_equivalence/live_products.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const native=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(native.length,20);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},histories:0,cuts:0,refused:[]};
const names=['first','borrowed','sum','choose','nested','fresh','across','axis','offset'];
const moves=['transfer','pass_group'];
const pixel=(x,y)=>({x,y,extra:23});
const invalid={name:'TypeError',message:'Invalid Rust value'};
function check(api,name) {
  for(const [x,y,a,b,c,i,j,sum] of native) {
    const p=Object.freeze(pixel(x,y)),q=pixel(y,9);
    if(moves.includes(name)) {
      const input=name==='transfer'?p:Object.freeze({a:p,b:q});
      assert.equal(api[name](input),input);
      continue;
    }
    const args={first:[p],borrowed:[p],axis:[p,true],offset:[p,y],sum:[p],choose:[p,true],fresh:[p],nested:[{a:p,b:q}],across:[p,p]}[name];
    const expected={first:a,borrowed:a,axis:b,offset:sum,choose:b,sum,nested:sum,across:sum,fresh:{x:i,y:j}}[name];
    if(expected===null) assert.throws(()=>api[name](...args),{name:'Error',message:'Rust panic'});
    else assert.deepEqual(api[name](...args),expected);
    if(name==='choose'||name==='axis') assert.equal(api[name](p,false),c);
    if(name==='fresh') {
      const value=api[name](p);
      assert.notEqual(value,p);
      value.x=88;
      assert.deepEqual(api[name](p),expected);
    }
  }
  if(name==='transfer') {
    const input=Object.assign(Object.create({prototypeKey:1}),pixel(-0,3));
    const result=api.transfer(input);
    assert.equal(result,input);
    assert(Object.is(result.x,-0));
    input.x=42;
    assert.equal(result.x,42);
  }
  for(const wrong of [null,[],{},Object.create(pixel(3,4)),pixel(-1,0),pixel(0,2**32),pixel(true,1)])
    assert.throws(()=>api[name](wrong,true),invalid);
}
function history(api,name,mode,stop) {
  const trace=[],fault={};
  function observe(...site) {
    trace.push(site);
    if(trace.length===stop) throw fault;
  }
  let state=1;
  function watch(label,target) {
    return new Proxy(target,{
      getOwnPropertyDescriptor(t,k){observe(label,'own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k){observe(label,'read',k);return Reflect.get(t,k);},
      ownKeys(){assert.fail('ordinary records permit extra properties');},
      set(){assert.fail('unexpected write');}
    });
  }
  const a=watch('left',{get x(){return state++;},get y(){return state++;}});
  const b=watch('right',{get x(){state+=2;return state;},get y(){return state++;}});
  let reads=0;
  const group=watch('parent',{get a(){return ++reads%2===0?b:a;},b:a});
  const args=name==='nested'||name==='pass_group'?[group]:name==='across'?[a,mode?a:b]:name==='offset'?[a,11]:name==='choose'||name==='axis'?[a,mode]:[a];
  let value;
  try {value=api[name](...args);}
  catch(e) {assert.equal(e,fault);value='injected';}
  if(stop) assert.equal(value,'injected');
  else if(moves.includes(name)) {
    assert.equal(value,args[0]);
    value='same reference';
  }
  return {trace,state,value};
}
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),''); assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app,flags=[]) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config,...flags],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names,'mixed',...moves]) {
    const id=width+'-'+selection;
    const selected=selection==='all'?names:selection==='mixed'?[...names,...moves]:[selection], path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='mixed'?{}:{export_only:selected})});
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    if(selected.some(n=>n==='axis'||n==='offset')) {
      emit(join(build,'package/llbc-emit-js-reviewed'),input,config,path('reviewed'));
      matchPair(path('shared'),path('reviewed'));
    }
    emit(app,input,config,path('again'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const name of selected) {
      check(a,name);check(b,name);
      for(const mode of name==='choose'||name==='axis'||name==='across'?[false,true]:[false]){
        const expected=history(a,name,mode);
        assert.deepEqual(history(b,name,mode),expected);
        report.histories++;
        for(let cut=1;cut<=expected.trace.length;cut++) {
          assert.deepEqual(history(b,name,mode,cut),history(a,name,mode,cut));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  for(const name of ['axis','offset']){
    const reason=name==='axis'?{name:'TypeError',message:'Expected a Rust bool'}:
      {name:'RangeError',message:'Expected a Rust u32'};
    for(const side of ['old','shared']) {
      const api=await moduleAt(file(width+'-'+name+'-'+side+'.mjs'));
      const order=[];
      const point={get x(){order.push('x');return 1;},get y(){order.push('y');return 2;}};
      assert.throws(()=>api[name](point,-1),reason);
      // A bad scalar must not suppress receiver validation or enter the body.
      assert.deepEqual(order,['x','x','x','y','y','y']);
      assert.throws(()=>api[name]({},-1),invalid);
    }
    const scope=file(width+'-'+name+'.json');
    reject(width+'-'+name+'-strict',input,scope,
      'storage plan refuses public or returned references',strict);
    const forged=load(input);
    const d=llbcDecls(forged.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const scalar=type=>({Untagged:{Scalar:type}});
    d.body.Structured.locals.locals[2].ty=scalar(name==='axis'?{Integer:{Unsigned:'U32'}}:'Bool');
    reject(width+'-'+name+'-forged',save(file(width+'-'+name+'-forged.llbc'),forged),scope,
      'payload function '+d.def_id+': payload local annotation mismatch');
    const original=d.signature.inputs[1];
    d.signature.inputs[1]=d.body.Structured.locals.locals[2].ty;
    d.body.Structured.locals.locals[2].ty=original;
    reject(width+'-'+name+'-signature',save(file(width+'-'+name+'-signature.llbc'),forged),scope,
      'payload function '+d.def_id+': payload body signature mismatch');
    d.signature.inputs[1]=original;
    d.body.Structured.locals.locals[1].ty.Untagged.Ref[0].Body=0;
    reject(width+'-'+name+'-scope',save(file(width+'-'+name+'-scope.llbc'),forged),scope,
      'live product requires one scoped readonly receiver');
  }
  const config=file(width+'-first.json');
  const before=await moduleAt(file(width+'-first-old.mjs')),after=await moduleAt(file(width+'-first-shared.mjs'));
  const late=()=>{let reads=0;return {get x(){return ++reads===4?-1:8;},y:2};};
  assert.equal(before.first(late()),-1);
  assert.throws(()=>after.first(late()),invalid);
  reject(width+'-ordinary',input,config,'unsupported shared public signature',strict);
  for(const flag of ['live','owned']) reject(width+'-'+flag,input,config,
    'public payload parameters require scalars or owned tagged values',strict,['--'+flag+'-payloads']);
  const changed=(label,apply)=>{
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='first');
    const slot=decl.body.Structured.body.statements[1].kind.Assign;
    apply(slot,decl,doc);
    return save(file(width+'-'+label+'.llbc'),doc);
  };
  const index=(slot,k)=>{slot[1].Use[0].Copy[0].kind.Projection[1].Field[1]=k;};
  const different=changed('second',slot=>index(slot,1));
  for(const [side,binary] of [['old',old],['shared',app]]) {
    const output=file(width+'-second-'+side+'.mjs');
    emit(binary,different,config,output);
    assert.equal((await moduleAt(output)).first(pixel(3,9)),9);
  }
  reject(width+'-field',changed('unknown-field',slot=>index(slot,3)),config,'payload function 20: unknown payload field');
  reject(width+'-copy',changed('bad-copy',slot=>{slot[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}),config,'payload function 20: payload Copy witness mismatch');
  const bodyScope='live product requires one scoped readonly receiver';
  for(const [label,reason,change] of [
    ['free','invalid payload parameter region',f=>{f.signature.inputs[0].Untagged.Ref[0].Var.Free=1;}],
    ['bound','payload requires safe monomorphic Rust value calls',f=>{f.generics.regions[0].late_bound=false;}],
    ['alias',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[2]='Mut';}],
    ['region',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[0].Body=0;}],
    ['extent',bodyScope,(f,b)=>{b.bound_body_regions=3;}],
    ['nominal',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[1].Untagged.Adt.id=999;}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='borrowed');
    change(decl,decl.body.Structured);
    reject(width+'-'+label,save(file(width+'-'+label+'.llbc'),doc),file(width+'-borrowed.json'),reason);
  }
  const transfer=file(width+'-transfer.json');
  reject(width+'-move-live',input,transfer,
    'live payload function 27: live payload identity cannot escape',strict,['--live-payloads']);
  reject(width+'-move-owned',input,transfer,
    'public payload parameters require scalars or owned tagged values',strict,['--owned-payloads']);
  // The same Core return with an additional source local cannot authorize a move.
  const doc=load(input);
  const mover=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='transfer');
  const body=mover.body.Structured;
  const extra=structuredClone(body.locals.locals[1]);
  extra.index=2;
  body.locals.locals.push(extra);
  reject(width+'-extra',save(file(width+'-extra.llbc'),doc),transfer,
    'live payload function '+mover.def_id+': live payload identity cannot escape');
  body.locals.locals.pop();
  body.body.statements[1].kind.Assign[1].Use[0].Move.kind.Local=0;
  reject(width+'-source',save(file(width+'-source.llbc'),doc),transfer,
    'payload function '+mover.def_id+': dead or uninitialized payload local');
  assert.equal(hash(input),digest);
}
contracts.check();
// Returning with the state from before the guard loses getter effects.
const model=read(join(root,'proof/LlbcLivePayloads.lean'));
const step='bindStep check fun _ t => (.ok original, t)';
assert.equal(model.split(step).length,2);
const changed=save(file('Stale.lean'),model.replace(step,
  'fun s => bindStep check (fun _ _ => (.ok original, s)) s'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'pre-guard state');
save(file('Stale.log'),log);
const failures=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.deepEqual(failures.map(e=>{
  assert.equal(e[2],'unsolved goals');
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),['transfer_after_check','transfer_alias']);
assert(log.includes('⊢ s = t') && log.includes('⊢ next original s = next original t'));
const guard='bindStep receiver fun _ => bindStep scalars fun _ => body';
assert.equal(model.split(guard).length,2);
const reversed=save(file('Reversed.lean'),model.replace(guard,
  'bindStep scalars fun _ => bindStep receiver fun _ => body'));
const outOfOrder=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,reversed]),'scalar before receiver');
save(file('Reversed.log'),outOfOrder);
const rejected=[...outOfOrder.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.deepEqual(rejected.map(e=>{
  assert.equal(e[2],'unsolved goals');
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),['receiver_before_scalar','fresh_after_scalars']);
assert.equal(outOfOrder.split('⊢ (match scalars s with').length,3);
assert.equal(Object.keys(report.pairs).length,26);
assert.equal(report.refused.length,46);
save(file('report.json'),report);
console.log('Live products',report.histories,'ordered histories,',report.cuts,'exception cuts,',
  report.refused.length,'exact refusals and',native.length,'native rows');
