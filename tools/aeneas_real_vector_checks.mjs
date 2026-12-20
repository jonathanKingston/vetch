// Node and Chromium use the same floating payload and observable-read checks.
// Object.is distinguishes -0 and accepts NaN. NaN payload bits are not a JS ABI promise.
const values=[-0,0,NaN,Infinity,-Infinity,Number.MIN_VALUE,-Number.MAX_VALUE,1.75];

function same(actual,expected,label){
  if(Array.isArray(expected)){
    if(!Array.isArray(actual)||actual.length!==expected.length)throw Error(label+' length');
    expected.forEach((x,i)=>same(actual[i],x,label));
  }else if(!Object.is(actual,expected))throw Error(label+' mismatch');
}

function call(f,...args){
  try{return ['ok',f(...args)]}catch(e){return [e.name,e.message]}
}

function observe(api,op,mode,cut=0){
  const trace=[],token={},array=[-0,2];
  const step=(...event)=>{trace.push(event);if(trace.length===cut)throw token;};
  let lengths=0;
  const selector=mode==='large'?0xffffffff:0;
  const receiver=new Proxy(array,{
    get(target,k){
      step('get',k);
      if(k==='length'&&++lengths===4){
        if(mode==='shrink')return 0;
        if(mode==='large')return 2**32;
      }
      if(lengths===4&&k===String(selector)){
        const nested=api.real_read(array,0);
        same(nested,-0,'alias');
        step('inner',nested);
        return NaN;
      }
      return target[k];
    },
    set(){throw Error('unexpected write')}
  });
  let outcome;
  try{outcome=['ok',api[op](receiver,selector)]}
  catch(e){outcome=e===token?['cut']:[e.name,e.message]}
  same(outcome,cut?['cut']:mode==='shrink'?['Error','Rust panic']:['ok',NaN],op);
  same(array,[-0,2],op+' post-state');
  return trace;
}

export function realChecks(key,legacy,llbc,aeneas){
  if(key!=='realReads')throw Error('unexpected floating vector group');
  const counts={histories:0,cuts:0,invalid:0,boundary:0};
  for(const op of ['real_read','real_first']){
    for(const x of values){
      for(const api of [legacy,llbc,aeneas])same(api[op](Object.freeze([x]),0),x,op);
      counts.boundary++;
    }
    for(const bad of [1n,'4',null,{},false,undefined,new Number(3)]){
      for(const api of [legacy,llbc,aeneas])
        same(call(api[op],[bad],-1),['TypeError','Invalid Rust value'],'receiver before selector');
      counts.invalid++;
    }
    for(const mode of op==='real_read'?['change','shrink','large']:['change','shrink']){
      const trace=observe(legacy,op,mode);
      const want=['length','0','length','1','length','length'].map(k=>['get',k]);
      if(mode!=='shrink')want.push(['get',mode==='large'?'4294967295':'0'],['inner',-0]);
      same(trace,want,'reference order');
      for(const api of [llbc,aeneas])same(observe(api,op,mode),trace,op);
      counts.histories++;
      for(let cut=1;cut<=trace.length;cut++){
        for(const api of [legacy,llbc,aeneas])same(observe(api,op,mode,cut),trace.slice(0,cut),'failure prefix');
        counts.cuts++;
      }
    }
  }
  for(const i of [-1,-0,0,1,0xffffffff,2**32,0.5,NaN,1n]){
    const expected=i===0?['ok',-0]:i===1||i===0xffffffff?['Error','Rust panic']:['RangeError','Expected a Rust u32'];
    for(const api of [legacy,llbc,aeneas])same(call(api.real_read,[-0],i),expected,'selector');
    counts.boundary++;
  }
  return counts;
}
