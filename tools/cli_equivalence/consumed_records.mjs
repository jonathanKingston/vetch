// Differential for terminal record consumption. The empty policy
// grants no imports. Run the independent emitter on the exact same bytes.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../cli_parity/checks.mjs';
import {external} from './matrix.mjs';

const [bundle,work,build,dir]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(dir,name);
const old=join(work,'target-reference/debug/llbc-emit-js');
const fresh=join(build,'package/llbc-emit-js-shared');
const source='tools/llbc_app_drop_witness_fixture.rs';
assert.equal(hash(source),hash(join(work,'reference',source)));
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
const report={oracle:hash(old),candidate:hash(fresh),pairs:{},histories:0,cuts:0,refused:[]};
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
assert.equal(success(run(file('native'),[]),'native').trim(),'native ordered product retirement has no listener operation');
const contracts=new Contracts(dir);
const flags=external(save(file('empty.json'),{imports:{},host_signatures:{}}));
function emit(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
function reject(label,input,config,error,policy=flags) {
  const js=file(label+'.mjs');
  absent(pair(js));
  refusal(run(fresh,[input,js,config,...policy],{PATH:''}),label,'LLBC emission failed: '+error,pair(js));
  report.refused.push(label);
}
function extract(width,drop=false) {
  const llbc=file(width+(drop?'-drop':'')+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+dir,
    ...options,...(width==='host'?[]:['--target=wasm32-unknown-unknown']),...(drop?['--cfg','user_listener_drop']:[]),source]),width);
  return llbc;
}

function history(api,root,scenario,stop) {
  const trace=[],fault={};
  let reads=0,lengths=0;
  function log(...step) {trace.push(step);if(trace.length===stop) throw fault;}
  function observed(label,target) {
    return new Proxy(target,{
      getOwnPropertyDescriptor(t,k) {log('own',label,k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k) {
        log('read',label,k);
        if (label==='tasks'&&k==='length'&&scenario==='shrink') return ++lengths===1?2:1;
        if (label==='model'&&k==='next_id'&&++reads===4) return scenario==='late'?-1:0xffffffff;
        return Reflect.get(t,k);
      },
      set(){assert.fail('unexpected assignment');},
      deleteProperty(){assert.fail('unexpected deletion');}
    });
  }
  const task=observed('task',{id:1,title:scenario==='malformed'?'\udc00':'a📚'});
  const model=observed('model',{tasks:observed('tasks',[task,task]),next_id:2,filter:scenario==='absent'?0:1});
  let replaced=false;
  const listeners=observed('listeners',[observed('listener',{raw:17})]);
  const input=root==='consume'?observed('app',{
    get model(){return replaced?observed('replacement',{next_id:13}):model;},
    editing:scenario==='absent'?null:observed('some',{value:1}),
    get listeners(){replaced=scenario==='changed';return listeners;}
  }):task;
  let value,status='returned';
  try {value=api[root](input);}
  catch(e) {
    if(stop) {assert.equal(e,fault);status='injected';}
    else {assert(e instanceof TypeError||e instanceof RangeError);status=[e.name,e.message];}
  }
  if(stop) assert.equal(status,'injected');
  return {trace,value,status};
}
for(const width of ['host','wasm32']) {
  const input=extract(width),digest=hash(input);
  const roots=['consume','retain_task_drop'];
  for(const selection of ['all',...roots]) {
    const id=width+'-'+selection,path=side=>file(id+'-'+side+'.mjs');
    const selected=selection==='all'?roots:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const spec=save(file(id+'-unit.json'),{roots:selected,exports:selected.map((name,i)=>({name,function:i})),
      boundary:'checked_rust_scalars'});
    const legacy=emit(old,[input,path('old'),config],path('old'));
    const shared=emit(fresh,[input,path('shared'),config,...flags],path('shared'));
    emit(fresh,[input,path('again'),config,...flags],path('again'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',input,spec,path('unit'),...flags],path('unit'));
    matchPair(path('shared'),path('unit'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const root of selected) {
      for(const api of [a,b]) {
        const task=Object.freeze({id:1,title:'allocated task'});
        const app=Object.freeze({model:{tasks:[task],next_id:2,filter:1},editing:{value:1},listeners:[{raw:11},{raw:12}]});
        if(root==='consume') assert.equal(api.consume(app),2);
        else assert.equal(api.retain_task_drop(task),undefined);
        for(const invalid of [null,[],{},{...task,id:-1},{...app,listeners:[{raw:2**32}]}])
          assert.throws(()=>api[root](invalid),{name:'TypeError',message:'Invalid Rust value'});
      }
      const scenarios=root==='consume'?['ordered','changed','shrink','absent','malformed']:['ordered','malformed'];
      for(const scenario of scenarios) {
        const expected=history(a,root,scenario);
        if(scenario==='malformed') assert.deepEqual(expected.status,['TypeError','Invalid Rust value']);
        else {
          assert.equal(expected.status,'returned');
          assert.equal(expected.value,root==='consume'?(scenario==='changed'?13:0xffffffff):undefined);
        }
        assert.deepEqual(history(b,root,scenario),expected);
        report.histories++;
        for(let cut=1;cut<=expected.trace.length;cut++) {
          assert.deepEqual(history(b,root,scenario,cut),history(a,root,scenario,cut));
          report.cuts++;
        }
      }
      if(root==='consume') {
        // A post-validation getter can break its declared type. Keep this
        // stricter response explicit, outside the parity sample.
        const late=history(a,root,'late'),checked=history(b,root,'late');
        assert.equal(late.value,-1);
        assert.deepEqual(checked.trace,late.trace);
        assert.deepEqual(checked.status,['RangeError','Expected a Rust u32']);
      }
    }
    report.pairs[id]={digest,legacy,shared};
  }
  const config=file(width+'-all.json');
  const bad='consumption requires an exact record projection and generated release';
  const glue='wire release requires exact generated drop instantiation';
  reject(width+'-unflagged',input,config,'scalar Core refuses statement/effect',[]);
  reject(width+'-drop',extract(width,true),config,
    'wire release lacks a closed scalar element and no-custom-drop witness');
  for(const [name,reason,change] of [
    ['copy',bad,({copy})=>{copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['outer-index',bad,({field})=>{field[1].Field[1]=2;}],
    ['inner-index',bad,({field})=>{field[0].kind.Projection[1].Field[1]=2;}],
    ['receiver',bad,({field})=>{field[0].kind.Projection[0].kind.Local=0;}],
    ['coercion',bad,({steps})=>{steps[1].kind.Assign[1].Use[1]='No';}],
    ['unit',bad,({unit})=>{unit[1].kind.Assign[1].Aggregate[0].Adt[1]=0;}],
    ['cleanup',bad,({drop})=>{drop.place.kind.Local=0;}],
    ['wrong-glue',glue,({drop,unit})=>{drop.fn_ptr=unit[2].kind.Drop.fn_ptr;}],
    ['bad-region',glue,({drop})=>{drop.fn_ptr.generics.regions[0].Body=1;}],
    ['cleanup-mode',bad,({drop})=>{drop.kind='Precise';}],
    ['wrong-unwind',bad,({drop})=>{drop.on_unwind.statements[1].kind='Return';}],
    ['duplicate-id',bad,({drop,steps})=>{drop.on_unwind.statements[1].id=steps[0].id;}],
    ['lifetime',bad,({steps})=>{steps[3].kind.StorageDead=0;}],
    ['additional-effect',bad,({steps})=>{steps.splice(2,0,steps[1]);}],
  ]) {
    const doc=load(input);
    const body=name=>llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name)
      .body.Structured.body.statements;
    const steps=body('consume'),copy=steps[1].kind.Assign[1].Use[0].Copy;
    change({steps,copy,field:copy[0].kind.Projection,drop:steps[2].kind.Drop,unit:body('retain_task_drop')});
    reject(width+'-'+name,save(file(width+'-'+name+'.llbc'),doc),config,reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,6);
assert.equal(report.refused.length,32);
save(file('report.json'),report);
console.log('Consumed products',report.histories,'histories,',report.cuts,'failure cuts and',report.refused.length,'exact refusals');
