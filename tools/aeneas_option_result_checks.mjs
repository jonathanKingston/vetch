// Run in Node and Chromium against the unchanged public ABI.
export const names=['wrap','reject','presence'];
function equal(actual,expected){
  if(JSON.stringify(actual)!==JSON.stringify(expected))
    throw Error(JSON.stringify({actual,expected}));
}
function history(api,name,reenter,cut=0){
  const log=[],token={};
  let reads=0;
  const step=(...site)=>{log.push(site);if(log.length===cut)throw token;};
  const receiver=new Proxy({value:0},{
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);equal(k,'value');
      if(++reads===1&&reenter)step('nested',api[name](null,7));
      return name==='reject'?reads===1:reads;
    }
  });
  let value;
  try{value=api[name](receiver,23);}
  catch(e){if(e!==token)throw e;value='injected';}
  if(cut)equal(value,'injected');
  else{
    equal(reads,{wrap:4,reject:2,presence:3}[name]);
    equal(value,{wrap:{ok:4},reject:{err:false},presence:{ok:false}}[name]);
  }
  return {log,value};
}

export function checkOptionResults(reference,api){
  let histories=0,cuts=0,invalid=0;
  for(const name of names){
    for(const reenter of [false,true]){
      const original=history(reference,name,reenter);
      equal(history(api,name,reenter),original);
      histories++;
      for(let cut=1;cut<=original.log.length;cut++){
        const prefix={log:original.log.slice(0,cut),value:'injected'};
        for(const impl of [reference,api])equal(history(impl,name,reenter,cut),prefix);
        cuts++;
      }
    }
    function refuse(args,type=TypeError,message='Invalid Rust value'){
      for(const impl of [reference,api]){
        try{impl[name](...args);}
        catch(e){if(e.constructor!==type||e.message!==message)throw e;continue;}
        throw Error('Accepted invalid option input');
      }
      invalid++;
    }
    for(const bad of [false,0,[],{},Object.create({value:1}),{other:true}])refuse([bad,0]);
    const values=name==='reject'?[1,0,'true',null,undefined,1n]:[true,false,-1,2**32,1n,NaN,Infinity,1.5];
    for(const value of values)refuse([{value},0]);
    if(name==='reject'){
      refuse([{},-1]);
      // Invalid fallback stops execution before the Some payload is projected.
      let reads=0;
      refuse([{get value(){reads++;return true;}},-1],RangeError,'Expected a Rust u32');
      equal(reads,2);
    }
    for(const obj of [null,Object.freeze({value:name==='reject'?false:0xffffffff})]){
      const first=api[name](obj,9);
      equal(first,reference[name](obj,9));
      if(first===obj||first===api[name](obj,9))throw Error('Required a fresh Rust Result');
    }
  }
  return {histories,cuts,invalid};
}
