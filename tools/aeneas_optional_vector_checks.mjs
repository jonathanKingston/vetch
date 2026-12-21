// Shared Node and browser observations for Option<Vec<u32 | bool>>.
// The public guard and the actual Rust borrow see independent properties.
function equal(got,want,why){
  if(JSON.stringify(got)!==JSON.stringify(want))
    throw Error(why+' '+JSON.stringify({got,want}));
}
const panic=['Error','Rust panic'],invalid=['TypeError','Invalid Rust value'];
function outcome(fn,input,token){
  try{
    const value=fn(input);
    return ['ok',Object.is(value,-0)?'-0':value];
  }catch(e){
    return token && e===token?['token']:[e.name,e.message];
  }
}
function trace(fn,i,flags,mode,cut=0){
  const log=[],token={};
  const step=key=>{log.push(key);if(log.length===cut)throw token;};
  const initial=flags?[false,true]:[4,5],fresh=flags?[true,false]:[30,31];
  let count=0;
  const watched=(a,stage)=>new Proxy(a,{get(t,k){
    step(stage+' '+k);
    if(stage==='borrow'&&k==='length'){
      equal(outcome(fn,{value:initial}),['ok',initial[i]],'nested call');
      step('returned');
      if(mode==='shrink')return i;
      if(mode==='wide')return 2**32;
    }
    return t[k];
  }});
  const before=watched([...initial],'guard'),after=watched(fresh,'borrow');
  const wrapper=new Proxy({value:before},{
    getOwnPropertyDescriptor(t,k){step('own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read '+k);
      if(++count===1)return before;
      if(mode==='alias'){before[i]=fresh[i];return before;}
      return after;
    }
  });
  const result=outcome(fn,wrapper,token);
  const expected=['own value','read value','guard length','guard 0','guard length','guard 1',
    'guard length','read value'];
  if(mode==='alias')expected.push('guard length','guard '+i);
  else{
    expected.push('borrow length','returned');
    if(mode!=='shrink')expected.push('borrow '+i);
  }
  equal(log,cut?expected.slice(0,cut):expected,mode+' observation order');
  equal(result,cut?['token']:mode==='shrink'?panic:['ok',fresh[i]],mode+' result');
  return {log,result};
}
export function optionalChecks(key,reference,llbc,aeneas){
  const flags=key==='optionalFlags';
  if(!flags&&key!=='optionalWords')throw Error('unknown optional vector profile');
  const apis=[reference,llbc,aeneas];
  const counts={histories:0,cuts:0,invalid:0,late:0};
  for(const api of apis)equal(Object.keys(api),['first','next'],'exports');
  for(const [i,name] of ['first','next'].entries()){
    const all=apis.map(a=>a[name]);
    for(const fn of all){
      equal(outcome(fn,null),['ok',flags?!!i:i*0xffffffff],'absent');
      equal(outcome(fn,{value:[]}),panic,'empty');
      const value=Object.freeze(flags?[true,false]:[-0,-0]);
      equal(outcome(fn,Object.freeze({value})),['ok',flags?value[i]:'-0'],'present');
    }
    for(const mode of ['read','alias','wide','shrink']){
      const run=cut=>{
        const [want,...got]=all.map(fn=>trace(fn,i,flags,mode,cut));
        for(const actual of got)equal(actual,want,'optional read');
        return want.log.length;
      };
      const n=run(0);counts.histories++;
      for(let cut=1;cut<=n;cut++){run(cut);counts.cuts++;}
    }
    const bad=flags?0:-1;
    for(const arg of [undefined,{},[],{value:null},{value:{}},{value:[bad]},
      Object.create({value:[]}),{value:new Array(1)}]){
      for(const fn of all)equal(outcome(fn,arg),invalid,'malformed');
      counts.invalid++;
    }
    // A late invalid scalar escapes the legacy guard. Preserve the stricter
    // shared check separately from the valid-input equivalence results.
    for(const [role,fn] of all.entries()){
      let reads=0;
      const arg={get value(){return ++reads===1?[]:[bad,bad];}};
      equal(outcome(fn,arg),role===0?['ok',bad]:invalid,'late invalid');
      equal(reads,2,'late payload count');
    }
    counts.late++;
  }
  return counts;
}
