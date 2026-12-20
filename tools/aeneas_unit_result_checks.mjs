// Same histories in Node and Chromium. The owned public Result is still
// observed again after validation, even when the successful payload is ().
export const unitNames=['check','recover','flag','select'];
const args={check:[],recover:[true],flag:[2],select:[7,9]};
const types={check:['unit','word'],recover:['unit','bool'],flag:['word','bool'],select:['unit','bool']};
function same(a,b){
  if(!Object.is(a,b))throw Error('unexpected Result observation '+String(a)+' vs '+String(b));
}
function fail(call,kind,message){
  try{call();}catch(e){same(e.constructor,kind);same(e.message,message);return;}
  throw Error('accepted invalid Result or missed panic');
}

export function nativeUnit(api,rows){
  same(rows.length,24);
  for(const [v,k,b,yes,no,ok,other,sum,fallback,first,second] of rows){
    same(api.check({ok:undefined}),yes);
    same(api.check({err:v}),no);
    same(api.recover({ok:undefined},b),ok);
    same(api.recover({err:!b},b),other);
    if(sum===null)fail(()=>api.flag({ok:v},k),Error,'Rust panic');
    else same(api.flag({ok:v},k),sum);
    same(api.flag({err:b},k),fallback);
    same(api.select({ok:undefined},v,k),first);
    same(api.select({err:b},v,k),second);
  }
  return rows.length*8;
}

function history(fn,name,key,mode,cut){
  const trace=[],fault={};
  let active=key,reads=0;
  const step=(...entry)=>{trace.push(entry);if(trace.length===cut)throw fault;};
  const kind=k=>types[name][Number(k==='err')];
  const guard=kind(key)==='word'?3:1;
  const input=new Proxy({[key]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);same(k,active);
      const value={unit:undefined,word:mode==='overflow'&&reads===guard?0xffffffff:11+reads,bool:reads===0}[kind(k)];
      if(++reads===guard&&mode==='flip'){
        delete t[k];active=k==='ok'?'err':'ok';t[active]=true;
        const fresh={unit:undefined,word:4,bool:true}[kind(active)];
        step('reenter',fn({[active]:fresh},...args[name]));
      }
      return value;
    },
  });
  const tail=[...args[name]];
  if(mode==='bad')tail[tail.length-1]=null;
  let value;
  try{value=fn(input,...tail);}
  catch(e){
    if(e===fault)value='injected';
    else if(mode==='overflow'){same(e.constructor,Error);same(e.message,'Rust panic');value='overflow';}
    else if(mode==='bad'){
      same(e.constructor,name==='recover'?TypeError:RangeError);
      same(e.message,name==='recover'?'Expected a Rust bool':'Expected a Rust u32');value='bad';
    }else throw e;
  }
  if(cut)same(value,'injected');
  else if(mode==='bad'||mode==='overflow')same(value,mode);
  else {
    const observed=active==='ok'?name==='flag':name==='check'||name==='recover';
    same(reads,guard+Number(observed));
  }
  return {trace,value};
}

export function unitInputs(reference,api){
  let histories=0,cuts=0,invalid=0;
  for(const name of unitNames){
    for(const bad of [null,[],{},Object.create({ok:undefined}),{ok:undefined,err:false},
        {ok:null},{err:null},{ok:1n},{err:[]},{other:true}]){
      for(const m of [reference,api])fail(()=>m[name](bad,...args[name]),TypeError,'Invalid Rust value');
      invalid++;
    }
    for(const key of ['ok','err']){
      const modes=['live','flip'];
      if(name!=='check')modes.push('bad');
      if(name==='flag'&&key==='ok')modes.push('overflow');
      for(const mode of modes){
        const run=(m,i)=>history(m[name],name,key,mode,i);
        const seen=run(reference);
        same(JSON.stringify(run(api)),JSON.stringify(seen));histories++;
        for(let i=1;i<=seen.trace.length;i++){
          const stop=run(reference,i);
          same(JSON.stringify(stop.trace),JSON.stringify(seen.trace.slice(0,i)));
          same(JSON.stringify(run(api,i)),JSON.stringify(stop));cuts++;
        }
      }
    }
  }
  for(const m of [reference,api]){
    same(m.check({err:-0}),-0);
    same(m.select({ok:undefined},-0,3),-0);
    same(m.select({err:true},3,-0),-0);
    same(m.flag({err:false},-0),-0);
  }
  return {histories,cuts,invalid};
}

// Keep these malformed histories separate from the agreement checks.
// The original guard tests a different property of each observation.
// Core validates each observation completely before another getter can run.
export function malformedWords(api, route) {
  if (route !== 'reference' && route !== 'shared') throw Error('unknown Result route');
  const counts = [];
  for (const [name, key] of [['check', 'err'], ['flag', 'ok']]) {
    for (const initial of [-1, 2 ** 32]) {
      for (const mode of ['constant', 'throw', 'change']) {
        let reads = 0;
        const fault = new Error('second observation');
        const input = {get [key]() {
          if (++reads === 1 || mode === 'constant') return initial;
          if (mode === 'throw') throw fault;
          return 3;
        }};
        const call = () => api[name](input, ...args[name]);
        if (route === 'shared' || mode === 'constant') {
          fail(call, TypeError, 'Invalid Rust value');
          same(reads, route === 'shared' ? 1 : initial < 0 ? 2 : 3);
        } else if (mode === 'throw') {
          let thrown;
          try { call(); } catch (e) { thrown = e; }
          same(thrown, fault);
          same(reads, 2);
        } else {
          same(call(), name === 'check' ? 3 : 5);
          same(reads, 4);
        }
        counts.push(reads);
      }
    }
  }
  return counts;
}
