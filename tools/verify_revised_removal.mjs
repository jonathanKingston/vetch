// Fresh revised app through the normal opt-in CLI. This compares only the
// fixed-order teardown. Neither generated module is edited for execution.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync,existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess,requireLeanRejection} from './lean_rejection.mjs';

const [emitter, source, bindings, dist, output, tsc] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(output);
const file = name => join(output, name);
const write = (name, body) => writeFileSync(file(name), body, {flag:'wx'});
write('roots.json',JSON.stringify({
  roots:['unmount'], exports:[{name:'unmount',function:0}], boundary:'checked_rust_scalars',
}));
const run = (bin,args) => spawnSync(bin,args,{encoding:'utf8',timeout:60_000});
const emit = (path,name) => run(emitter, ['llbc',path,file('roots.json'),file(name+'.mjs'),
  '--host-bindings',bindings,'--wire-views','--external-views']);
for (const name of ['shared','repeat']) requireProcessSuccess(emit(source,name),name);
for (const ext of ['mjs','d.mts']) {
  assert.deepEqual(readFileSync(file('shared.'+ext)),readFileSync(file('repeat.'+ext)));
  copyFileSync(join(dist,'todo-dom.'+ext),file('production.'+ext));
}
write('consumer.mts',`
import {unmount} from './shared.mjs';
import {mount,unmount as production} from './production.mjs';
const same: typeof production = unmount;
const other: typeof unmount = production;
const result: void = unmount(mount());
void [same,other,result];
// @ts-expect-error incomplete app
unmount({listeners: []});
// @ts-expect-error listeners are nominal handle records at the public boundary
unmount({...mount(), listeners: [1]});
`);
requireProcessSuccess(run(process.execPath,[tsc,'--strict','--noEmit','--target','es2024',
  '--module','nodenext',file('consumer.mts')]),'revised unmount TypeScript');

// Both modules use the same recording host. Other production imports retain
// their original, generated definitions. The actual DOM is tested in Chromium.
copyFileSync(join(dist,'scalar.mjs'),file('scalar.mjs'));
write('dom-checked.mjs',`
export * from ${JSON.stringify(pathToFileURL(join(dist,'dom-checked.mjs')).href)};
export function dom_query(...args) {return globalThis.replay.query(...args)}
export function dom_remove_event_listener(...args) {return globalThis.replay.remove(...args)}
`);
const load = name => import(pathToFileURL(file(name+'.mjs')));
const [{unmount:production},shared] = await Promise.all([load('production'),load('shared')]);
assert.deepEqual(Object.keys(shared),['unmount']);
const kinds=['submit','change','click','dblclick','focusout','keydown','hashchange'];

function observe(unmount,mode,at=0) {
  const trace=[];
  const thrown = new Error('original exception');
  let index=0;
  const row = i => ({raw:100+i});
  const original = Array.from({length:mode==='short'?at:8},(_,i)=>row(i));
  let current=original;
  const model={tasks:[{id:1,done:false,title:'café 🦀'}],next_id:2,filter:0};
  const editing={value:1};
  const app={model,editing,get listeners(){trace.push(['capture']); return current;}};
  if (mode==='bad-row') original[2].raw=2**32;
  if (mode==='bad-text') model.tasks[0].title='\ud800';
  if (mode==='alias') original[3]=original[0];
  globalThis.replay={
    query(parent,selector){
      trace.push(['query',parent,selector]);
      if(mode==='query-throw')throw thrown;
      if(mode==='query-err')return {err:{name:'SyntaxError'}};
      if(mode==='getter')Object.defineProperty(original[at],'raw',{get(){throw thrown}});
      if(mode==='splice')original.splice=()=>{throw thrown};
      return {ok:mode==='missing'?0:73};
    },
    remove(receiver,kind,handle){
      trace.push(['host',receiver,kind,handle,current.length]);
      if(index++===at){
        if(mode==='throw')throw thrown;
        if(mode==='err')return {err:{name:'InvalidStateError'}};
        if(mode==='replace')current=Array.from({length:7},(_,i)=>row(30+i));
        if(mode==='invalid')return {ok:undefined,err:{name:'both'}};
        if(mode==='bad-unit')return {ok:5};
        if(mode==='throw-result')return {get ok(){throw thrown}};
      }
      return {ok:undefined};
    },
  };
  let outcome='ok';
  try { assert.equal(unmount(app),undefined); }
  catch(e){
    if(e===thrown) outcome='same throw';
    else if(e.constructor===Error && e.message==='Rust panic') outcome='panic';
    else if(e instanceof TypeError && e.message==='Invalid Rust value') outcome='refusal';
    else throw e;
  } finally {delete globalThis.replay}
  assert.equal(app.model,model);
  assert.equal(app.editing,editing);
  return {outcome,trace,original:original.length,current:current.length};
}
let comparisons=0;
function compare(mode,at=0){
  const observed=observe(shared.unmount,mode,at);
  assert.deepEqual(observed,observe(production,mode,at),mode+' '+at);
  comparisons++;
  return observed;
}
const ordinary=compare('ordinary');
assert.equal(ordinary.outcome,'ok');
assert.equal(ordinary.original,1);
assert.deepEqual(ordinary.trace.filter(row=>row[0]==='host'),
  kinds.map((kind,i)=>['host',i===6?0:73,kind,100+i,7-i]));
for(const mode of ['missing','query-throw','query-err','bad-row','bad-text','splice']){
  const observed=compare(mode);
  assert.equal(observed.original,8);
  assert.equal(observed.trace.some(row=>row[0]==='host'),false);
}
compare('alias');
for (let i=0;i<7;i++){
  for(const mode of ['throw','err','getter']){
    const observed=compare(mode,i);
    assert.equal(observed.outcome,mode==='err'?'panic':'same throw');
    assert.equal(observed.original,7-i);
    assert.equal(observed.trace.filter(row=>row[0]==='host').length,i+Number(mode!=='getter'));
  }
  assert.equal(compare('short',i).outcome,'panic');
  const swapped=compare('replace',i);
  assert.equal(swapped.original,7-i);
  assert.equal(swapped.current,i+1);
}
for(const mode of ['invalid','bad-unit','throw-result']){
  const checked=observe(shared.unmount,mode,2);
  assert.equal(checked.original,5);
  assert.equal(checked.outcome,mode==='throw-result'?'same throw':'refusal');
}

const input=JSON.parse(readFileSync(source,'utf8'));
const steps=(doc,name)=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name)
  .body.Structured.body.statements.map(row=>row.kind);
const calls=(doc,name)=>steps(doc,name).filter(k=>k.Call).map(k=>k.Call);
let refused=0;
function reject(name,mutate,diagnostic){
  const doc=structuredClone(input);
  mutate(doc);
  write(name+'.llbc',JSON.stringify(doc));
  const result=emit(file(name+'.llbc'),name);
  const expected='scalar unit refused: '+diagnostic;
  requireLeanRejection(result,name,expected);
  assert.equal(result.stderr.trim(),expected);
  assert.equal(result.stdout,'');
  for (const ext of ['mjs','d.mts']) assert(!existsSync(file(name+'.'+ext)));
  refused++;
}
const badFrame='ordered removal requires the original straight-line loans and calls';
const badRegion='external removal requires exact in-scope receiver and call regions';
const badCleanup='external removal refuses altered or effectful unwind';
reject('different-index',doc=>{calls(doc,'unlisten')[0].call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='1'},badFrame);
reject('wrong-borrow',doc=>{steps(doc,'unmount').find(k=>k.Assign?.[1].Ref?.kind==='TwoPhaseMut').Assign[1].Ref.kind='Shared'},badRegion);
reject('swapped-receiver',doc=>{const args=calls(doc,'unlisten')[1].call.args; [args[0],args[2]]=[args[2],args[0]]},badFrame);
reject('duplicate-region',doc=>{const regions=calls(doc,'unmount')[1].call.func.Regular.generics.regions;regions[1]=regions[0]},badRegion);
reject('wrong-cleanup',doc=>{calls(doc,'unmount').at(-1).on_unwind.statements[0].kind.Drop.place.kind.Local=1},badCleanup);
reject('effectful-unwind',doc=>{calls(doc,'unlisten')[0].on_unwind.statements.at(-1).kind='Return'},badCleanup);
console.log('Revised LLBC unmount:',comparisons,'production comparisons, 3 decoder controls,',refused,'altered sources refused, repeat bytes and strict TS passed.');
