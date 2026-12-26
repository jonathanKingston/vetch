// Execute the exact reviewed and production pairs retained by the inventory.
// Keep these commands fixed even when more combinations become admissible.
import { llbcDecls, llbcPath } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,moduleAt,pair,read,refusal,run,save} from '../../cli_parity/checks.mjs';

import {calls,observe} from './vectors.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const fixture=read(join(import.meta.dirname,'../inventory/modules.jsonl')).trim().split('\n').map(x=>JSON.parse(x));
const report=load(join(dir,'report.json'));
const types=new Contracts(dir);
const selected=fixture.filter(row=>report.cases['modules/'+row.name+'/all'].reference.js);
assert.equal(selected.length,51);
let comparisons=0;
for(const {name,rust} of selected) {
  const root=join(dir,'modules-'+name);
  const names=[...rust.matchAll(/^pub fn (\w+)\(/gm)].map(m=>m[1]);
  const row=report.cases['modules/'+name+'/all'];
  copyFileSync(scalar,join(root,'scalar.mjs'));
  const apis=[],surfaces=[];
  for(const [label,expected] of [['oracle',row.reference],['candidate',row.candidate]]) {
    const file=join(root,'all-'+label+'.mjs');
    assert.deepEqual(artifacts(file).map(x=>x.sha256),[expected.js,expected.ts]);
    surfaces.push(await types.surface(file,names));
    apis.push(await moduleAt(file));
  }
  types.compare(...surfaces,Object.fromEntries(names.map(n=>[n,n])));
  for(const n of names) for(const args of calls[n]) {
    const before=observe(apis[0][n],args);
    if(before.failure) assert.deepEqual(before.failure,['Error','Rust panic']);
    assert.deepEqual(observe(apis[1][n],args),before,name+' '+n);
    comparisons++;
  }
}

// Drive live mutation, reads, nested calls and a throwing getter through
// different wrappers of the same assembled module. Reenter the pure product
// reader after a setter writes. Failure must retain the exact previous writes.
function live(api,cut=0) {
  const trace=[],marker={};
  const see=label=>{trace.push(label);if(cut===trace.length)throw marker;};
  const row={tag:4,active:false},other={tag:6,active:true},list=[];
  const liveRow=new Proxy(row,{
    get(obj,k){see('read '+k);return obj[k];},
    set(obj,k,value){
      obj[k]=value;
      see('write '+k);
      see('reenter '+api.by_ref(obj,1));
      return true;
    },
  });
  try {
    const sum=api.one(liveRow,{get tag(){see('other');row.tag=9;return 3;},active:true});
    api.flip(liveRow);
    api.inc(liveRow);
    api.addr(liveRow,other);
    const active=api.toggle(liveRow,false);
    const opt=api.opt({get value(){see('borrow');return liveRow;}});
    list.push(liveRow);
    api.add(list,api.flag({ok:opt},2));
    const first=api.tags(list);
    assert.equal(cut,0);
    return {trace,sum,active,opt,first,appended:list[1],row};
  } catch(e) {
    assert.equal(e,marker);
    assert.equal(trace.length,cut);
    return {trace,row,appended:list[1],stopped:true};
  }
}
const [legacy,shared]=await Promise.all(['oracle','candidate'].map(side=>
  moduleAt(join(dir,'modules-all_complex','all-'+side+'.mjs'))));
const expected=live(legacy);
assert.equal(expected.sum,12);
assert.deepEqual(expected.row,{tag:6,active:false});
assert.deepEqual(expected.appended,{tag:8,active:false});
assert.deepEqual(live(shared),expected);
for(let cut=1;cut<=expected.trace.length;cut++) assert.deepEqual(live(shared,cut),live(legacy,cut));
console.log('Cross-section failures',expected.trace.length);


// A single malformed section must fail the full selected module atomically.
const driver=resolve(process.argv[4]);
assert.equal(hash(driver),report.candidate);
const negative=[];
for(const [name,root,mode,reason] of [
  ['all_complex','flip','body','expected a closed scalar field update'],
  ['all_complex','opt','unsafe','expected a closed public optional record source'],
  ['all_complex','one','unsafe','payload function 20: payload requires safe monomorphic Rust value calls'],
  ['all_signed','div','body','LLBC dependency body: invalid value: map, expected map with a single key'],
  ['all_signed','fun','body','invalid mixed public selection'],
  ['all_complex','addr','unsafe','expected a closed scalar field update'],
  ['all_complex','flip','extern','standalone input cannot carry host authority'],
  ['all_complex','addr','foreign','invalid public root identity'],
]) {
  const id=[name,root,mode].join('-');
  const module=join(dir,'modules-'+name);
  const doc=load(join(module,'input.llbc'));
  const target=llbcDecls(doc.translated.fun_decls).filter(f=>f?.item_meta.is_local&&f.item_meta.name.Untagged.elem.Ident[0]===root);
  assert.equal(target.length,1);
  const [d]=target;
  if(mode==='body') d.body={};
  if(mode==='unsafe') d.signature.is_unsafe=true;
  if(mode==='extern') d.item_meta.is_extern=true;
  if(mode==='foreign') llbcPath(d.item_meta.name)[0].Ident[0]='other';
  const src=save(join(dir,id+'.llbc'),doc),js=join(dir,id+'.mjs');
  absent(pair(js));
  refusal(run(driver,[src,js,join(module,'all.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  negative.push({id,source:hash(src),reason});
}

types.check();
save(join(dir,'combined.json'),{modules:selected.map(x=>x.name),comparisons,cuts:expected.trace.length,negative});
console.log('Combined module replay',selected.length,'modules',comparisons,'calls');
