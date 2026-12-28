import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';
import {compare} from './live.mjs';
import {external} from '../matrix.mjs';

const [work,build,dir] = process.argv.slice(2).map(p=>resolve(p));
const file = name => join(dir,name);
const old = join(work,'target-reference/debug/llbc-emit-js');
const fresh = join(build,'package/llbc-emit-js-shared');
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
const policy = save(file('empty.json'),{imports:{},host_signatures:{}});
const flags = external(policy);
const report = {oracle:hash(old),candidate:hash(fresh),pairs:{},histories:0,cuts:0,rejected:[]};
const names = ['remove','toggle','clear_completed'];
const contracts = new Contracts(dir);
function emit(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
function history(api) {
  const row = (id,done) => ({id,title:String(id),done});
  const original = [row(3,false),row(6,true),row(7,true),row(6,false),row(4,false)];
  const state = {tasks:original.slice()}, tasks = state.tasks;
  assert.equal(api.clear_completed(state),true);
  assert.equal(api.clear_completed(state),false);
  assert.equal(api.toggle(state,6),true);
  assert.equal(api.toggle(state,9),false);
  assert.equal(state.tasks[1],original[3]);
  assert(original[3].done);
  assert.equal(api.remove(state,6),true);
  assert.equal(api.remove(state,6),false);
  tasks.push(row(3,true));
  assert.equal(api.remove(state,3),true);
  assert.equal(state.tasks,tasks);
  assert.equal(tasks[0],original[4]);
  assert.deepEqual(tasks,[row(4,false),row(3,true)]);
  assert.throws(()=>api.toggle({tasks:[{}]},7),TypeError);
  assert.throws(()=>api.remove(state,-1),RangeError);
  assert.throws(()=>api.toggle(state,2**32),RangeError);
}
for (const width of ['host','wasm32']) {
  const source = file(width+'.llbc');
  const digest = hash(source);
  for (const choice of ['module',...names]) {
    const all = choice === 'module', roots = all ? names : [choice];
    const id = width+'-'+choice, path = side=>file(id+'-'+side+'.mjs');
    const config = save(file(id+'.json'),{owned_collections:true,...(all ? {} : {export_only:roots})});
    const spec = save(file(id+'-unit.json'),{roots,exports:roots.map((name,i)=>({name,function:i})),
      boundary:'checked_rust_scalars'});
    const legacy = emit(old,[source,path('old'),config],path('old'));
    const shared = emit(fresh,[source,path('shared'),config,...flags],path('shared'));
    emit(fresh,[source,path('repeat'),config,...flags],path('repeat'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',source,spec,path('unit'),...flags],path('unit'));
    matchPair(path('shared'),path('repeat'));
    matchPair(path('shared'),path('unit'));
    contracts.compare(await contracts.surface(path('old'),roots),await contracts.surface(path('shared'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    const before = await moduleAt(path('old')), after = await moduleAt(path('shared'));
    if (all) { history(before); history(after); }
    const {histories,cuts} = compare(before,after,roots);
    report.pairs[id] = {input:digest,legacy,shared,histories,cuts};
    report.histories += histories;
    report.cuts += cuts;
  }
  assert.equal(hash(source),digest);
  const config = file(width+'-remove.json');
  function reject(label,why,input=source,bindings=config,options=flags) {
    const id=width+'-'+label, js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(fresh,[input,js,bindings,...options],{PATH:''}),id,'LLBC emission failed: '+why,pair(js));
    report.rejected.push(id);
  }
  reject('no-view','storage plan refuses public or returned references',source,config,[]);
  reject('no-owned','expected a single owned module without add-only or hybrid options',
    source,save(file(width+'-no-owned.json'),{export_only:['remove']}));
  reject('wrong-policy','unhosted external views require an empty host table',source,config,external(config));
  const data = 'bounded Vec traversal data flow mismatch';
  const dependency = 'collection update requires private local dependencies';
  function change(label,update) {
    const doc = load(source);
    const find = name=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const root = find('remove');
    const call = root.body.Structured.body.statements.find(s=>s.kind.Call).kind.Call.call;
    assert.equal(call.args[2].Const.Untagged.kind.Bool,true);
    update(call,find);
    return save(file(width+'-'+label+'.llbc'),doc);
  }
  for (const [label,why,update] of [
    ['bad-key',data,c=>{c.args[1]=c.args[0];}],
    ['public-worker',dependency,(_,find)=>{find('change').item_meta.attr_info.public=true;}],
    ['different-edge',dependency,(c,find)=>{c.func.Regular.kind.Fun=find('toggle').def_id;}],
    ['missing-mode','indexed removal requires its original live captures, typed cursor and allocation-only release',
      c=>{c.args.pop();}],
    ['wrong-type',data,c=>{c.args[2].Const.Untagged.ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};}],
    ['private','missing public selection',(_,find)=>{find('remove').item_meta.attr_info.public=false;}],
  ]) reject(label,why,change(label,update));

  // A different valid LLBC literal must change behavior despite the same export name.
  const flipped=change('flipped',c=>{c.args[2].Const.Untagged.kind.Bool=false;});
  const output=file(width+'-flipped.mjs');
  emit(fresh,[flipped,output,config,...flags],output);
  const row={id:9,done:false,title:'keep'};
  const state={tasks:[row]};
  assert.equal((await moduleAt(output)).remove(state,9),true);
  assert.equal(state.tasks[0],row);
  assert(row.done);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.rejected.length,18);
save(file('report.json'),report);
console.log('Indexed wrappers',Object.keys(report.pairs).length,'pairs',report.histories,'histories',
  report.cuts,'failure injections',report.rejected.length,'exact refusals');
