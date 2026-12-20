// Same public record Result histories in Node and Chromium.
export const recordNames=['point','failed','signed','signed_error'];
const selectedKey=name=>name==='point'||name==='signed'?'ok':'err';
const signed=name=>name==='signed'||name==='signed_error';
function equal(actual,expected){
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error(JSON.stringify({actual,expected}));
}

export function nativeRecords(api,rows){
  equal(rows.length,17);
  for(const [x,...expected] of rows.slice(0,5)){
    const row=Object.freeze({x});
    const actual=[api.signed({ok:row}),api.signed({err:9}),
      api.signed_error({ok:9}),api.signed_error({err:row})];
    equal(actual,expected);
    if(actual.some(n=>Object.is(n,-0)))throw Error('negative zero in a signed result');
  }
  for(const [x,active,...expected] of rows.slice(5)){
    const row=Object.freeze({x,active});
    equal([api.point({ok:row}),api.point({err:active}),
      api.failed({ok:x}),api.failed({err:row})],expected);
  }
  return 4*rows.length;
}

function observe(fn,name,rowAtEntry,flip,cut=0){
  const trace=[],signal={};
  const selected=selectedKey(name);
  const key=rowAtEntry?selected:selected==='ok'?'err':'ok';
  const field=name==='failed'?'active':'x';
  const value=signed(name)?-91:name==='failed'?true:91;
  const guardValue=signed(name)?-11:11;
  let body=false,checks=0;
  const step=(...where)=>{trace.push(where);if(trace.length===cut)throw signal;};
  const input=new Proxy({[key]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){
      step('own',k);
      // Object.keys visits the original key. Two later ok tests occur
      // in the public validator and then in the function's own match.
      if(k==='ok'&&++checks===(key==='ok'?3:2))body=true;
      if(body&&flip)return k===key?undefined:{enumerable:true,configurable:true,value:0};
      return Reflect.getOwnPropertyDescriptor(t,k);
    },
    get(t,k){
      const phase=body?'body':'guard';
      step(phase,k);
      if(k!==selected)return name==='point'?false:17;
      const row={x:body?(signed(name)?-91:91):guardValue};
      if(!signed(name))row.active=body;
      return new Proxy(row,{
        getOwnPropertyDescriptor(t,k){step('field-own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
        get(t,k){
          step(phase+'-field',k);
          if(body){
            equal(k,field);
            const inner=fn({[selected]:signed(name)?{x:-12}:{x:12,active:false}});
            equal(inner,signed(name)?-12:name==='failed'?false:12);
            step('nested',inner);
          }
          return t[k];
        },
      });
    },
  });
  let out;
  try{out=fn(input);}catch(e){if(e!==signal)throw e;out='threw';}
  if(cut)equal(out,'threw');
  else {
    const project=rowAtEntry!==flip;
    equal(trace.filter(t=>t[0]==='body'),project?[['body',selected]]:[]);
    equal(trace.filter(t=>t[0]==='body-field'),project?[['body-field',field]]:[]);
    equal(out,project?value:name==='failed'?false:0);
  }
  return {trace,out};
}

export function recordInputs(reference,api){
  let histories=0,cuts=0,invalid=0;
  for(const name of recordNames){
    const key=selectedKey(name);
    const bad=signed(name)?[-0,2**31,-2147483649,NaN,0.1,1n,false].map(x=>({x})):
      [{x:-1,active:true},{x:2**32,active:false},{x:3,active:1},{x:4},{active:true}];
    for(const arg of [null,{},[],{ok:0,err:0},...[{},null,...bad].map(v=>({[key]:v}))]){
      for(const fn of [reference[name],api[name]]){
        try{fn(arg);}catch(e){
          if(e.constructor!==TypeError||e.message!=='Invalid Rust value')throw e;
          continue;
        }
        throw Error('Invalid Result row admitted');
      }
      invalid++;
    }
    for(const row of [false,true])for(const flip of [false,true]){
      const before=observe(reference[name],name,row,flip);
      equal(observe(api[name],name,row,flip),before);
      histories++;
      for(let i=1;i<=before.trace.length;i++){
        const expected=observe(reference[name],name,row,flip,i);
        equal(expected.trace,before.trace.slice(0,i));
        equal(observe(api[name],name,row,flip,i),expected);
        cuts++;
      }
    }
  }
  return {histories,cuts,invalid};
}
