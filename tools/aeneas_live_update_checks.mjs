// Live ABI agreement is tested separately from the equivalence of stable
// input values in Lean. Replaying a failed push must keep every earlier write.
function requireValue(ok, name) {
  if (!ok) throw Error(name);
}
function equal(actual, expected, name) {
  requireValue(JSON.stringify(actual) === JSON.stringify(expected),
    name+' '+JSON.stringify({actual,expected}));
}

function replay(api,name,nested,cut) {
  const transfers=['moved','pack','put'].includes(name);
  const array=transfers?[false]:[7], token={}, events=[];
  const step=(...event)=>{events.push(event);if(events.length===cut)throw token;};
  let generation=0;
  const receiver=new Proxy(array,{
    get(target,key,r) {
      step('get',key);
      if (key!=='push')return Reflect.get(target,key,r);
      const n=++generation;
      if(nested && n===2) {
        requireValue(api.append(receiver,88,99)===undefined,'nested result');
        step('return',n);
      }
      return function(value) {
        requireValue(this===receiver,'changed receiver');
        step('call',n,value);
        Array.prototype.push.call(this,value);
        step('committed',n);
        return {valueOf(){throw Error('coerced push result');}};
      };
    },
    set(target,key,value){
      step('set',key,value);
      return Reflect.set(target,key,value);
    }
  });
  const args={moved:[],pack:[true],put:[true],reorder:[4,5]}[name];
  try {
    const result=api[name](receiver,...args);
    requireValue(!cut,'missed injected exception');
    requireValue(result===(name==='pack'||name==='moved'?receiver:undefined),name+' result identity');
    const expected=transfers?(name==='moved'?[false]:[false,true]):nested?[7,5,88,99,4,5]:[7,5,4,5];
    equal(array,expected,'successful writes');
    const count=transfers?(name==='moved'?3:9):nested?39:21;
    requireValue(events.length===count,name+' observation count');
  } catch(error) {
    if (!cut || error!==token)throw error;
    requireValue(events.length===cut,'execution continued after exception');
  }
  return {array,events};
}

function invalid(fn,args) {
  try{fn(...args);}catch(error){return [error.name,error.message];}
  throw Error('invalid vector input accepted');
}

export function updateChecks(key,legacy,llbc,aeneas) {
  const transfers=key==='transfers';
  const sites=transfers?[['moved',false],['pack',false],['put',false]]:[['reorder',false],['reorder',true]];
  const totals={histories:0,cuts:0,invalid:0,nested:0};
  for(const [name,nested] of sites) {
    const expected=replay(legacy,name,nested,0);
    for(const api of [llbc,aeneas])equal(replay(api,name,nested,0),expected,name);
    totals.histories++;
    if(nested)totals.nested++;
    for(let i=1;i<=expected.events.length;i++) {
      const stopped=replay(legacy,name,nested,i);
      equal(stopped.events,expected.events.slice(0,i),'failure prefix');
      for(const api of [llbc,aeneas])equal(replay(api,name,nested,i),stopped,name+' exception');
      totals.cuts++;
    }
  }
  for(const value of [null,undefined,1n,{},-1,0.5,2**32]) {
    const root=transfers?'put':'append';
    const results=[legacy,llbc,aeneas].map(api=>{
      const xs=transfers?[true]:[1];
      const failure=invalid(api[root],transfers?[xs,value]:[xs,9,value]);
      equal(xs,transfers?[true]:[1],'write before last scalar guard');
      const before=invalid(api[root],[[null],value,value]);
      equal(before,['TypeError','Invalid Rust value'],'guard order');
      return failure;
    });
    for(const result of results.slice(1))equal(result,results[0],root+' invalid');
    totals.invalid+=2;
  }
  for(const api of [legacy,llbc,aeneas]){
    if(transfers){
      const v=Object.freeze([true,false]);
      requireValue(api.moved(v)===v,'identity of frozen array');
    }else{
      const xs=[];
      api.four(xs,-0,1,0xffffffff);
      requireValue(Object.is(xs[2],-0),'preserve signed zero');
      const flags=[];
      api.repeat(flags,false);
      equal(flags,[false,false],'repeat Boolean argument');
    }
  }
  return totals;
}
