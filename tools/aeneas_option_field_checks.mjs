// The wrapper is allocated for Some(false) and Some(0) too. Mutating
// one return must never change either level of a subsequent return.
export function checkOptionFields(api){
  let valid=0,invalid=0;
  function check(fn,args,key,present,expected,n){
    const first=fn(...args),next=fn(...args);
    if(first===next)throw Error('aliased output');
    for(const obj of [first,next]){
      if(Object.getPrototypeOf(obj)!==Object.prototype || !Object.hasOwn(obj,key) ||
          Reflect.ownKeys(obj).length!==(key==='n'?1:2))throw Error('record layout');
      if(key==='enabled' && (!Object.hasOwn(obj,'value') || !Object.is(obj.value,n)))throw Error('changed sibling');
      const opt=obj[key];
      if(present ? opt===null || Object.getPrototypeOf(opt)!==Object.prototype ||
          !Object.hasOwn(opt,'value') || Reflect.ownKeys(opt).length!==1 || !Object.is(opt.value,expected)
        : opt!==null)throw Error('option layout');
    }
    if(present){
      if(first[key]===next[key])throw Error('aliased Some');
      first[key].value='modified';
    }
    first[key]=1;
    if(present?!Object.is(next[key].value,expected):next[key]!==null)throw Error('mutable result leaked');
    valid++;
  }
  for(const n of [0,-0,1,2**31,0xffffffff])for(const flag of [false,true]){
    check(api.maybe,[n,flag],'n',flag,n);
    for(const b of [false,true])check(api.flag,[b,flag,n],'enabled',!flag,b,n);
  }
  function fails(call,kind,expected){
    try{call();}
    catch(e){if(e instanceof kind && e.message===expected){invalid++;return;}throw e;}
    throw Error('bad argument accepted');
  }
  for(const n of [-1,0x100000000,1n,null,undefined,'1',true,NaN,0.5]){
    fails(()=>api.maybe(n,false),RangeError,'Expected a Rust u32');
    fails(()=>api.flag(true,true,n),RangeError,'Expected a Rust u32');
  }
  for(const v of [0,1,{},'true',null,undefined]){
    fails(()=>api.maybe(0,v),TypeError,'Expected a Rust bool');
    fails(()=>api.flag(v,true,0),TypeError,'Expected a Rust bool');
    fails(()=>api.flag(false,v,0),TypeError,'Expected a Rust bool');
  }
  fails(()=>api.maybe(-1,0),RangeError,'Expected a Rust u32');
  fails(()=>api.flag(0,0,-1),TypeError,'Expected a Rust bool');
  return {valid,invalid};
}
