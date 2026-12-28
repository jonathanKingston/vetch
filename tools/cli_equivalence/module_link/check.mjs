import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,out]=process.argv.slice(2).map(x=>resolve(x));
const file=x=>join(out,x);
const oracle=join(work,'target-reference/debug/llbc-emit-js');
const [explicit,direct,app]=['shared','standalone','reviewed'].map(x=>join(build,'package/llbc-emit-js-'+x));
const original=['at','step','label','value','append','read','make','words'];
const contracts=new Contracts(out);
const rows=success(run(file('native'),[]),'native module').trim().split('\n').map(line=>{
  const [x,b,i,s,text,n,flag,tag]=line.split(' ');
  return [Number(x),JSON.parse(b),[Number(i),Number(s),text,Number(n),JSON.parse(flag),Number(tag)]];
});
assert.equal(rows.length,12);
const report={binaries:[oracle,explicit,direct,app].map(hash),native:hash(file('native')),
  pairs:{},histories:0,cuts:0,comparisons:0,refusals:[]};
function emit(bin,src,out,cfg) {
  absent(pair(out));
  const r=run(bin,[src,out,cfg],{PATH:''});
  assert.equal(success(r,out),'');
  assert.equal(r.stderr,'');
  return artifacts(out);
}
function deny(bin,label,src,cfg,why) {
  const js=file(label+'.mjs');
  absent(pair(js));
  refusal(run(bin,[src,js,cfg],{PATH:''}),label,'LLBC emission failed: '+why,pair(js));
  report.refusals.push(label);
}
function ordinary(api,x,b) {
  const v=[false], a=api.words(x,x+1);
  assert.equal(api.append(v,b),undefined);
  assert.deepEqual(v,[false,b]);
  assert.deepEqual(a,[x,x+1]);
  assert.notEqual(a,api.words(x,x+1));
  const item=api.make(x,b);
  assert.deepEqual(item,b?{value:{tag:x,active:b}}:null);
  return [api.at(a,Number(b)),api.step(x),api.label(b?'\u2003🙂ß\n':' a '),
    api.value(b?{ok:x}:{err:false},1),v[1],api.read(item)];
}

// Observe the public guard, re-enter a sibling and fail even after a write.
// Every cut must propagate the original thrown object without a later read.
function live(api,cut=0) {
  const trace=[],values=[],marker={};
  const see=k=>{trace.push(k);if(trace.length===cut)throw marker;};
  const v=new Proxy([41],{get(a,k){
    see('word:'+k);
    if(k==='0') see('reenter:'+api.step(40));
    return a[k];
  }});
  const target=new Proxy(values,{get(a,k){
    see('bool:'+k);
    if(k!=='push') return a[k];
    return b=>{a.push(b);see('stored');};
  }});
  const result={get ok(){see('result');return api.at(v,0);}};
  const item={get value(){see('option');return {tag:api.step(9),active:true};}};
  try {
    const r=api.value(result,1);
    api.append(target,true);
    const tag=api.read(item);
    assert.equal(cut,0);
    return {trace,r,tag,values};
  } catch(e) {
    assert.equal(e,marker);
    assert.equal(trace.length,cut);
    return {trace,values,stopped:true};
  }
}

const cfg=save(file('owned-policy.json'),{owned_collections:true});
const conflict='invalid or duplicate JS export';
for(const width of ['host','wasm32']){
  const input=file(width+'.llbc');
  for(const [mode,aliases] of [['plain',{}],['renamed',{at:'numberAt',step:'entry',label:'checkU32',read:'observe',make:'kernel'}]]) {
    const id=width+'-'+mode;
    const config=save(file(id+'.json'),{owned_collections:true,exports:aliases});
    const names=original.map(n=>aliases[n]??n);
    const a=file(id+'-oracle.mjs'),b=file(id+'-reviewed.mjs'),c=file(id+'-direct.mjs');
    report.pairs[id]={input:hash(input),config:hash(config),
      before:emit(oracle,input,a,config),after:emit(app,input,b,config)};
    emit(direct,input,c,config);
    matchPair(c,b);
    const repeat=file(id+'-repeat.mjs');
    emit(app,input,repeat,config);
    matchPair(repeat,b);
    contracts.compare(await contracts.surface(a,names),await contracts.surface(b,names),
      Object.fromEntries(names.map(n=>[n,n])));
    const apis=[];
    for(const path of [a,b]) {
      const m=await moduleAt(path);
      const api=Object.fromEntries(original.map((n,i)=>[n,m[names[i]]]));
      for(const [x,flag,want] of rows) {
        assert.deepEqual(ordinary(api,x,flag),want);
        report.comparisons+=want.length;
      }
      apis.push(api);
    }
    const expected=live(apis[0]);
    assert.deepEqual(expected.values,[true]);
    assert.deepEqual([expected.r,expected.tag],[42,10]);
    assert.deepEqual(live(apis[1]),expected);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++){
      assert.deepEqual(live(apis[1],cut),live(apis[0],cut));
      report.cuts++;
    }
    for(const invoke of [m=>m.at([],0),m=>m.step(0xffffffff),m=>m.value({ok:0xffffffff},1),
      m=>m.read({value:{tag:true,active:false}}),m=>m.label('\ud800')]) {
      const failure=m=>{
        try {invoke(m);} catch(e) {return [e.name,e.message];}
        assert.fail('expected a checked boundary error');
      };
      const expectedFailure=failure(apis[0]);
      assert.deepEqual(failure(apis[1]),expectedFailure);
    }
  }
  const bad=save(file(width+'-duplicate.json'),{owned_collections:true,exports:{at:'step'}});
  deny(app,width+'-duplicate',input,bad,conflict);
  deny(explicit,width+'-explicit',input,cfg,'wire Vec::index requires exact shared usize and Global allocator instantiation');
  deny(direct,width+'-unowned',input,save(file(width+'-no-ownership.json'),{}),
    'expected a unique public monomorphic payload root');
  for(const [name,reason] of [['append','expected an unhosted word vector root'],
    ['step','LLBC dependency body: invalid value: map, expected map with a single key'],
    ['extern','standalone input cannot carry host authority']]) {
    const source=load(input);
    const root=llbcDecls(source.translated.fun_decls).find(d=>d?.item_meta.is_local&&
      d.item_meta.name.Untagged.elem.Ident[0]===(name==='extern'?'read':name));
    if(name==='extern') root.item_meta.is_extern=true;
    else root.body={};
    const forged=save(file(width+'-'+name+'.llbc'),source);
    deny(app,width+'-'+name,forged,cfg,reason);
  }
}
contracts.check();
save(file('comparison.json'),report);
console.log('Mixed exports',report.comparisons,'native observations',report.histories,'histories',report.cuts,'cuts',report.refusals.length,'refusals');
