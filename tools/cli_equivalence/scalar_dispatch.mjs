// Differential for a checked mutable scalar dispatch. The empty policy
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
const source='tools/llbc_dispatch_prefix_fixture.rs';
assert.equal(hash(source),hash(join(work,'reference',source)));
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
const report={oracle:hash(old),candidate:hash(fresh),pairs:{},histories:0,cuts:0,refused:[]};
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'tools/cli_equivalence/dispatch_native.rs','-o',file('native')]),'native build');
const oracle=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(oracle.length,63);
const contracts=new Contracts(dir);
const flags=external(save(file('empty.json'),{imports:{},host_signatures:{}}));
const spec=save(file('unit.json'),{roots:['receive'],exports:[{name:'receive',function:0}],boundary:'checked_rust_scalars'});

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
    ...options,...(width==='host'?[]:['--target=wasm32-unknown-unknown']),...(drop?['--cfg','drop_pulse']:[]),source]),width);
  return llbc;
}
function history(api,code,raw,stop) {
  const trace=[],fault={};
  let value=11,reads=0;
  function log(...step) {trace.push(step);if(trace.length===stop) throw fault;}
  const obj=new Proxy({current:11},{
    getOwnPropertyDescriptor(t,k) {log('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k) {log('read',k);return ++reads;},
    set(t,k,v) {log('write',k,v);value=v;log('committed',k,v);return true;},
  });
  let status='returned';
  try {assert.equal(api.receive(obj,code,raw),undefined);}
  catch(e) {
    if (stop) {assert.equal(e,fault); status='injected';}
    else {assert(e instanceof RangeError);status=[e.name,e.message];}
  }
  if(stop) assert.equal(status,'injected');
  return {trace,value,status};
}
for(const width of ['host','wasm32']) {
  const input=extract(width),digest=hash(input);
  for(const selection of ['all','single']) {
    const id=width+'-'+selection,path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:['receive']})});
    const legacy=emit(old,[input,path('old'),config],path('old'));
    const shared=emit(fresh,[input,path('shared'),config,...flags],path('shared'));
    emit(fresh,[input,path('again'),config,...flags],path('again'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',input,spec,path('unit'),...flags],path('unit'));
    matchPair(path('shared'),path('unit'));
    matchPair(path('shared'),path('again'));
    const roots=['receive'];
    contracts.compare(await contracts.surface(path('old'),roots),await contracts.surface(path('shared'),roots),
      {receive:'receive'});
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const api of [a,b]) {
      for(const [current,code,raw,expected] of oracle){
        const obj={current};
        assert.equal(api.receive(obj,code,raw),undefined);
        assert.deepEqual(obj,{current:expected});
      }
      for(const invalid of [null,[],{},{current:-1},Object.create({current:0})])
        assert.throws(()=>api.receive(invalid,2,7),{name:'TypeError',message:'Invalid Rust value'});
      const frozen=Object.freeze({current:1});
      assert.equal(api.receive(frozen,0,2),undefined);
      assert.throws(()=>api.receive(frozen,2,2),TypeError);
    }
    for(const [code,raw] of [[2,-0],[13,0xffffffff],[8,5],[1,4],[0xffffffff,0],[2,2**32],[-1,4],[1,NaN]]) {
      const expected=history(a,code,raw);
      assert.deepEqual(history(b,code,raw),expected);
      report.histories++;
      for(let cut=1;cut<=expected.trace.length;cut++) {
        assert.deepEqual(history(b,code,raw,cut),history(a,code,raw,cut));
        report.cuts++;
      }
    }
    report.pairs[id]={digest,legacy,shared};
  }
  const config=file(width+'-all.json');
  reject(width+'-unflagged',input,config,'storage plan refuses public or returned references',[]);
  reject(width+'-drop',extract(width,true),config,
    'dispatch prefix requires the original constructor and ordered scalar sources');
  const shape='scalar dispatch requires one checked field write per successful arm';
  const direct='direct event arm requires its original scoped App and Event arguments';
  const mutation=(label,change)=>{
    const doc=load(input);
    const body=name=>llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name)
      .body.Structured.body.statements.map(s=>s.kind);
    const [call,clear,copy]=body('receive')[16].Switch.branches.map(b=>b.statements.map(s=>s.kind));
    const helper=body('save');
    change({call,clear,copy,helper});
    return save(file(width+'-'+label+'.llbc'),doc);
  };
  for(const [label,why,change] of [
    ['receiver','dispatch prefix requires exhaustive distinct arms and private selector locals',({clear})=>{clear[0].Assign[0].kind.Projection[0].kind.Projection[0].kind.Local=2;}],
    ['target',shape,({copy})=>{copy[2].Assign[0].kind.Projection[1].Field[1]=1;}],
    ['handle',shape,({copy})=>{copy[1].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1;}],
    ['copy-proof',shape,({helper})=>{helper[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['helper-write',shape,({helper})=>{helper[3].Assign[1].Use[0].Move.kind.Local=2;}],
    ['callee-loan',shape,({helper})=>{helper[3].Assign[0].kind.Projection[0].kind.Projection[0].kind.Local=2;}],
    ['helper-end',shape,({helper})=>{helper[6].StorageDead=1;}],
    ['changed-loan',direct,({call})=>{call[4].Assign[1].Ref.kind='Mut';}],
    ['wrong-literal',shape,({clear})=>{clear[0].Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
    ['stale-temp',shape,({copy})=>{copy[4].StorageDead=4;}],
    ['extra-effect',shape,({clear})=>{clear[1].Assign=clear[0].Assign;}],
  ]) reject(width+'-'+label,mutation(label,change),config,why);
  const changed=mutation('max',({clear})=>{clear[0].Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';});
  for(const [label,bin,opts] of [['shared',fresh,flags],['legacy',old,[]]]){
    const js=file(width+'-changed-'+label+'.mjs');
    emit(bin,[changed,js,config,...opts],js);
    const obj={current:2};
    (await moduleAt(js)).receive(obj,8,88);
    assert.equal(obj.current,0xffffffff);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,4);
assert.equal(report.refused.length,26);
save(file('report.json'),report);
console.log('Scalar dispatch',oracle.length,'native inputs,',report.histories,'histories,',report.cuts,
  'failure cuts and',report.refused.length,'exact refusals');
