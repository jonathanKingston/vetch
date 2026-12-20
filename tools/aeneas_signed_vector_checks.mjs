// The functional result loses the public distinction between a returned
// vector and a writeback. These observations retain the original receiver.
const min=-2147483648,max=2147483647;
function assert(ok,why){
  if(!ok)throw Error(why);
}
function same(left,right,where){
  if(Array.isArray(left)&&Array.isArray(right)){
    assert(left.length===right.length,where+' length');
    left.forEach((x,i)=>same(x,right[i],where+'['+i+']'));
  }else assert(Object.is(left,right),where+' changed');
}
function call(f,args){
  try{return ['ok',f(...args)]}
  catch(e){return [e.name,e.message]}
}

function observe(api,op,cut){
  const reads=op==='signed_read'||op==='signed_first';
  const array=[min],trace=[],sentinel={};
  const step=(...e)=>{trace.push(e);if(cut===trace.length)throw sentinel};
  let seen=false;
  const v=new Proxy(array,{
    get(target,k,r){
      step('get',k);
      if(reads&&k==='0'){
        if(seen)return max;
        seen=true;
      }
      if(k!=='push')return Reflect.get(target,k,r);
      return function(value){
        assert(this===v,'lost receiver');
        step('call',value);
        Array.prototype.push.call(this,value);
        step('committed');
      };
    },
    set(target,k,value){
      step('set',k,value);
      return Reflect.set(target,k,value);
    }
  });
  try{
    const result=api[op](v,...(op==='signed_read'?[0]:op==='signed_pass'||op==='signed_first'?[]:[max]));
    assert(!cut,'missed exception');
    assert(result===(reads?max:op==='signed_put'?undefined:v),'lost result or observation');
    same(array,reads||op==='signed_pass'?[min]:[min,max],'post-state');
  }catch(e){
    if(!cut||e!==sentinel)throw e;
    assert(trace.length===cut,'continued after exception');
  }
  return [array,trace];
}

export function signedChecks(key,legacy,llbc,aeneas){
  const reads=key==='signedReads';
  const names=reads?['signed_read','signed_first']:['signed_put','signed_pack','signed_pass'];
  const counts={histories:0,cuts:0,invalid:0,boundary:0};
  for(const op of names){
    const ref=observe(legacy,op,0);
    for(const m of [llbc,aeneas])same(observe(m,op,0),ref,op);
    counts.histories++;
    for(let i=1;i<=ref[1].length;i++){
      const partial=observe(legacy,op,i);
      same(partial[1],ref[1].slice(0,i),'prefix');
      for(const m of [llbc,aeneas])same(observe(m,op,i),partial,op+' failure');
      counts.cuts++;
    }
    for(const bad of [min-1,max+1,-0,0.5,NaN,Infinity,{},null,'4',1n]){
      for(const m of [legacy,llbc,aeneas]){
        const xs=[bad];
        same(call(m[op],[xs,0]),['TypeError','Invalid Rust value'],'array guard');
        same(xs,[bad],'guard changed array');
        if(!reads&&op!=='signed_pass'){
          const good=[min];
          same(call(m[op],[good,bad]),['RangeError','Expected a Rust i32'],'scalar guard');
          same(good,[min],'invalid write');
        }
      }
      counts.invalid+=(!reads&&op!=='signed_pass')?2:1;
    }
  }
  if(reads){
    for(const i of [-1,-0,1,0xffffffff,2**32]){
      const expected=call(legacy.signed_read,[[min],i]);
      for(const m of [llbc,aeneas])same(call(m.signed_read,[[min],i]),expected,'selector');
      counts.boundary++;
    }
  }
  return counts;
}
