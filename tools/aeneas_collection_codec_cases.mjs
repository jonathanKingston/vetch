import {modelHistory,names as modelNames,expected as modelExpected} from './aeneas_collection_model_cases.mjs';

function ensure(ok,why){if(!ok)throw Error(why);}
function equal(a,b){ensure(JSON.stringify(a)===JSON.stringify(b),JSON.stringify([a,b]));}

export function observe(api,mode,cut=-1){
  let capture=0;
  const log=[],fail={};
  const hit=k=>{log.push(k);if(log.length===cut)throw fail;};
  const row={get id(){hit('id');return 7;},get completed(){hit('done');return true;},
    get title(){hit('title');return 'a\n🦀';}};
  const data={get version(){hit('version');return 1;},get next_id(){hit('next');return 8;},
    get tasks(){
      hit('rows');
      const n=++capture;
      if(n===1)return [];
      return new Proxy(n===3&&mode!=='short'?[row]:[],{get(a,k){
        hit(k);
        if(n===2&&k==='length')return 2**32;
        return a[k];
      }});
    }};
  let output,error;
  try{output=api.encode(data);}catch(e){error=e;}
  if(cut>=0)ensure(error===fail&&log.length===cut,'lost writer exception');
  else if(mode==='short')ensure(error?.message==='Rust panic','expected bounds panic');
  else if(error)throw error;
  return [log.join(' '),output];
}

export const names=[...modelNames,'encode','decode'];
export const expected={...modelExpected,roundTrips:6,malformed:36,invalidCalls:10,writerStops:32};
export function check(api,input){
  equal(Object.keys(api).sort(),names.slice().sort());
  const {rows,codec}=JSON.parse(input);
  const result=modelHistory(api,rows);
  const utf8=hex=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(
    Uint8Array.from(hex.match(/../g)??[],x=>parseInt(x,16)));
  let roundTrips=0,malformed=0,invalidCalls=0,writerStops=0;
  for(const [title,wire,valid] of codec){
    const text=utf8(wire);
    if(!valid){equal(api.decode(text),null);malformed++;continue;}
    const value={version:1,next_id:0xffffffff,tasks:[
      {id:1,completed:false,title:utf8(title)},{id:0xfffffffe,completed:true,title:'end'}]};
    equal(api.encode(value),text);
    equal(text,JSON.stringify(value));
    const first=api.decode(text),second=api.decode(text);
    equal(first,{value});
    const restored=api.restore(first.value);
    first.value.tasks[0].title='changed';
    equal(second,{value});
    equal(api.encode(second.value),text);
    ensure(!restored.tasks.some(t=>t.title==='changed'),'borrow leaked');
    const after=api.snapshot(restored);
    equal(api.decode(api.encode(after)),{value:after});
    roundTrips++;
  }
  const trap={valueOf(){throw Error('coercion');},toString(){throw Error('coercion');}};
  function invalid(fn,value){
    let error;
    try{fn(value);}catch(e){error=e;}
    ensure(error instanceof TypeError&&error.message==='Invalid Rust value','incorrect storage rejection');
    invalidCalls++;
  }
  for(const bad of [null,trap,new String('a'),'\ud800','\udfff'])invalid(api.decode,bad);
  const inputRow={id:1,completed:false,title:'a'};
  for(const change of [{id:trap},{completed:1},{title:trap},{title:'\ud800'},{id:-1}])
    invalid(api.encode,{version:1,next_id:2,tasks:[{...inputRow,...change}]});
  const prefix='version version version next next next rows version next rows length rows length';
  for(const mode of ['ok','short']){
    const schedule=mode==='ok'?prefix+' 0 done id title rows length':prefix;
    const saved={version:1,next_id:8,tasks:[{id:7,completed:true,title:'a\n🦀'}]};
    equal(observe(api,mode),[schedule,mode==='short'?undefined:JSON.stringify(saved)]);
    const steps=schedule.split(' ');
    for(let i=1;i<=steps.length;i++){
      equal(observe(api,mode,i),[steps.slice(0,i).join(' '),undefined]);
      writerStops++;
    }
  }
  return {...result,roundTrips,malformed,invalidCalls,writerStops};
}
