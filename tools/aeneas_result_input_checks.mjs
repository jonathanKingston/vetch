// Node and Chromium share the exact public-call histories.
import {nativeUnit,unitInputs,unitNames} from './aeneas_unit_result_checks.mjs';
import {nativeRecords,recordInputs,recordNames} from './aeneas_result_record_checks.mjs';
import {nativeText,textInputs,textNames} from './aeneas_text_result_checks.mjs';
export const suites={
  text_result_flow:textNames,
  unit_results:unitNames,
  result_records:recordNames,
  result_inputs:['selected','error_flag','either','accepted'],
  returned_results:['flip','reverse','recover'],
  signed_results:['signed','negative','both','fallback'],
};
function equal(a,b){
  if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));
}
function type(name,key){
  if(name==='both')return 'i32';
  if(name==='signed')return key==='ok'?'i32':'u32';
  if(name==='negative')return key==='ok'?'bool':'i32';
  if(name==='fallback')return key==='ok'?'i32':'bool';
  if(name==='either')return 'u32';
  return (name==='accepted'||name==='reverse')===(key==='err')?'u32':'bool';
}
function observes(name,key){
  if(name==='error_flag'||name==='negative')return key==='err';
  return key==='ok'||['either','both','flip','reverse'].includes(name);
}
function history(fn,name,key,flip,cut=0){
  const trace=[],signal={};
  let active=key,reads=0;
  const step=(...site)=>{trace.push(site);if(trace.length===cut)throw signal;};
  const guard={u32:3,i32:4,bool:1}[type(name,key)];
  const input=new Proxy({[key]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);equal(k,active);
      const value={u32:19+reads,i32:-19+reads,bool:reads%2===0}[type(name,k)];
      if(++reads===guard&&flip){
        delete t[k];active=k==='ok'?'err':'ok';t[active]=true;
        step('nested',fn({[active]:{u32:41,i32:-41,bool:false}[type(name,active)]},12));
      }
      return value;
    },
  });
  let result;
  try{result=fn(input,23);}
  catch(e){if(e!==signal)throw e;result='injected';}
  if(cut)equal(result,'injected');
  else equal(reads,guard+Number(observes(name,active)));
  return {result,trace,active};
}

export function checkInputs(suite,reference,api){
  if(suite==='unit_results')return unitInputs(reference,api);
  if(suite==='text_result_flow')return textInputs(reference,api);
  if(suite==='result_records')return recordInputs(reference,api);
  let histories=0,cuts=0,invalid=0;
  for(const name of suites[suite]){
    function refuse(input,y,failure=TypeError,message='Invalid Rust value'){
      for(const fn of [reference[name],api[name]]){
        try{fn(input,y);}
        catch(e){if(e.constructor!==failure||e.message!==message)throw e;continue;}
        throw Error('Invalid result admitted');
      }
      invalid++;
    }
    for(const arg of [null,[],{},0,Object.create({ok:1}),{ok:1,err:false},{other:false}])refuse(arg,0);
    for(const key of ['ok','err']){
      const ty=type(name,key);
      const invalidValues={
        u32:[false,-1,2**32,1n,NaN,Infinity,0.5],
        i32:[false,true,undefined,null,2**31,-2147483649,1n,NaN,Infinity,-0,0.5],
        bool:[undefined,0,1n,'true',null],
      };
      for(const bad of invalidValues[ty]){
        refuse({[key]:bad},0);
        if(name==='fallback'&&key==='ok')refuse({ok:3},bad,RangeError,'Expected a Rust i32');
      }
      for(const flip of [false,true]){
        const left=history(reference[name],name,key,flip);
        equal(history(api[name],name,key,flip),left);
        histories++;
        for(let i=1;i<=left.trace.length;i++){
          const interrupted=history(reference[name],name,key,flip,i);
          equal(interrupted.trace,left.trace.slice(0,i));
          equal(history(api[name],name,key,flip,i),interrupted);
          cuts++;
        }
      }
      if(suite==='returned_results'){
        const arg=Object.freeze({[key]:ty==='u32'?1:false});
        const result=api[name](arg,7);
        if(result===arg||result===api[name](arg,7))throw Error('Result must be fresh');
      }
    }
    if(name==='recover'){
      refuse({},-1);
      refuse({err:true},-1,RangeError,'Expected a Rust u32');
    }
    if(name==='selected'&&!Object.is(api.selected({ok:-0}),-0))throw Error('lost signed zero');
  }
  return {histories,cuts,invalid};
}

export function nativeCases(suite,api,rows){
  if(suite==='unit_results')return nativeUnit(api,rows);
  if(suite==='text_result_flow')return nativeText(api,rows);
  if(suite==='result_records')return nativeRecords(api,rows);
  const returned=suite==='returned_results';
  if(suite==='signed_results'){
    equal(rows.length,32);
    for(const [x,y,...answers] of rows){
      const actual=suites[suite].flatMap(name=>['ok','err'].map(key=>{
        const arg=Object.freeze({[key]:{i32:x,u32:7,bool:true}[type(name,key)]});
        return name==='fallback'?api[name](arg,y):api[name](arg);
      }));
      equal(actual,answers);
      if(actual.some(v=>Object.is(v,-0)))throw Error('i32 returned negative zero');
    }
    return rows.length*suites[suite].length*2;
  }
  equal(rows.length,returned?48:12);
  for(const [x,b,...tail] of rows){
    const y=returned?tail.shift():undefined;
    const actual=suites[suite].flatMap(name=>['ok','err'].map(key=>{
      const arg=Object.freeze({[key]:type(name,key)==='u32'?x:b});
      return name==='recover'?api[name](arg,y):api[name](arg);
    }));
    equal(actual,tail);
  }
  return rows.length*suites[suite].length*2;
}
