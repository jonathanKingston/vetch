import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {moduleAt, save} from './cli_parity/checks.mjs';

export function prepareEffects(controls) {
  mkdirSync(join(controls,'browser'),{recursive:true});
  mkdirSync(join(controls,'dist'));
  save(join(controls,'browser/host.mjs'),[
    'export let formatCount, setElementText;',
    'export function install(f,s) {formatCount=f;setElementText=s;}',
  ].join('\n'));
}

// Use the same original input with a controlled import for fault injection.
// Neither the checked-in host nor any compiler artifact is rewritten.
export async function checkEffects(out,js,checked) {
  const api=await moduleAt(js);
  const {install}=await moduleAt(join(out,'browser/host.mjs'));
  const trace=[], token={};
  const fail=()=>{throw token;};
  function set(produce,sink) {
    trace.length=0;
    install(i=>{trace.push(['format',i]);return produce(i);},
      (...args)=>{trace.push(['write',...args]);return sink(...args);});
  }
  const poison=new Proxy({},{get(){throw Error('unexpected host projection');}});
  for (const text of ['', '🌱\0', 'a\né', 'e\u0301']) {
    set(()=>text,()=>poison);
    assert.equal(api.render(-0),undefined);
    assert.deepEqual(trace,[['format',-0],['write','count',text]]);
  }
  if (!checked) {
    // Pin the original trusted-host contract. The checked paths must
    // refuse the same malformed reply without invoking the sink.
    set(()=>7,()=>{});
    api.render(2);
    assert.deepEqual(trace,[['format',2],['write','count',7]]);
  } else for(const answer of [undefined,null,false,7,1n,Symbol(),new String('x'),poison,'\ud800','\udc00']) {
    set(()=>answer,fail);
    assert.throws(()=>api.render(2),{name:'TypeError',message:'Expected a Rust string slice'});
    assert.deepEqual(trace,[['format',2]]);
  }
  set(fail,fail);
  assert.throws(()=>api.render(7),e=>e===token);
  assert.deepEqual(trace,[['format',7]]);
  set(String,fail);
  assert.throws(()=>api.render(7),e=>e===token);
  assert.deepEqual(trace,[['format',7],['write','count','7']]);
  set(n=>{if(n===1)api.render(2);return String(n);},()=>{});
  api.render(1);
  assert.deepEqual(trace,[['format',1],['format',2],['write','count','2'],['write','count','1']]);
  set(fail,fail);
  assert.throws(()=>api.render(1n),RangeError);
  assert.deepEqual(trace,[]);
}
