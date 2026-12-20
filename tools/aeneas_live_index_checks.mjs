// Native ES module shared by the Node and Chromium replays.
function equal(actual, expected, label) {
  if (JSON.stringify(actual) !== JSON.stringify(expected))
    throw Error(label + ': ' + JSON.stringify({actual, expected}));
}
const max = 0xffffffff;
const panic = ['Error','Rust panic'], invalid = ['TypeError','Invalid Rust value'];
const range = ['RangeError','Expected a Rust u32'];
function observe(fn, input, index, token) {
  try {
    const result = fn(input,index);
    return ['ok', Object.is(result,-0) ? '-0' : result];
  } catch (e) {
    return e === token ? ['token'] : [e.name,e.message];
  }
}
function trace(api, name, mode, cut = 0) {
  const token={}, log=[], flag=name==='flag', good=flag?false:23;
  const index = name==='before'?2:0;
  const key={after:'1',before:'0',flag:'2',far:String(max-1),at:'0',lookup:'0'}[name];
  const target=flag?[true]:[7];
  const live=new Proxy(target,{get(receiver,k) {
    log.push(k);
    if (log.length===cut) throw token;
    if (log.length<=3) return receiver[k];
    if (k==='length') return mode==='shrink'?0:2**32;
    return good;
  }});
  const bad=mode==='overflow'||mode==='invalid';
  const operand=mode==='invalid' ? 1n : mode==='overflow' ? (name==='before'?1:max) : index;
  const result=observe(api[name],live,operand,token);
  const full=['length','0','length',...(bad?[]:['length']),...(mode==='read'?[key]:[])];
  equal(log,cut?full.slice(0,cut):full,name+' order');
  equal(result,cut?['token']:mode==='read'?['ok',good]:mode==='invalid'?range:panic,name+' result');
  return {result,log};
}

// Reenter a different read with the same proxy. A write through its backing
// array after the guard must be visible to the outer lookup.
function reenter(api) {
  const items=[4,5],log=[];
  let active=false;
  const v=new Proxy(items,{get(a,k){
    log.push((active?'inner ':'outer ')+k);
    if(!active && log.length===6) {
      active=true;
      equal(api.before(v,2),4,'nested selection');
      items[1]=30;
      active=false;
    }
    return a[k];
  }});
  equal(api.after(v,0),30,'fresh original receiver');
  equal(log,['outer length','outer 0','outer length','outer 1','outer length','outer length',
    'inner length','inner 0','inner length','inner 1','inner length','inner length','inner 0','outer 1'],
    'nested reads');
  return log;
}

// Let the validation walk see an empty array. Each source index has its
// own later length and value observation, even for v[1] + v[1].
function constantTrace(api, name, mode, cut = 0) {
  const token={}, log=[];
  const [left,right]={shared:['0'],sum:['0','1'],difference:['2','0']}[name];
  const live=new Proxy([], {get(_target,key) {
    log.push(key);
    if (log.length===cut) throw token;
    if (key==='length') {
      if (log.length===1 || mode==='first' || (mode==='second' && log.length===4)) return 0;
      return 2**32;
    }
    if (log.length===3) return mode==='overflow'?(name==='difference'?0:max):7;
    return 3;
  }});
  const result=observe(api[name],live,undefined,token);
  const full=['length','length',...(mode==='first'?[]:[left]),
    ...(right && mode!=='first'?['length',...(mode==='second'?[]:[right])]:[])];
  equal(log,cut?full.slice(0,cut):full,name+' constant order');
  const value=name==='shared'?7:name==='difference'?4:10;
  equal(result,cut?['token']:mode==='read'?['ok',value]:panic,name+' constant result');
  return {result,log};
}

// The getter returns a different array at the original borrow. A reentrant
// call during the length read must leave that receiver selected.
function fieldTrace(api,name,mode,cut=0) {
  const token={},log=[],flag=name==='enabled',key=flag?'bits':'numbers';
  const step=k=>{log.push(k);if (log.length===cut) throw token;};
  const before=flag?[false,false]:[9];
  const next=mode==='shrink'?[]:flag?[false,true]:[43];
  let gets=0;
  const observed=(xs,label)=>new Proxy(xs,{get(a,k){
    step(label+' '+k);
    if(label==='borrow' && k==='length'){
      equal(api[name]({[key]:before}),flag?false:9,name+' nested');
      step('return');
    }
    return a[k];
  }});
  const record=new Proxy({[key]:observed(before,'guard')},{
    getOwnPropertyDescriptor(o,k){step('own '+k);return Reflect.getOwnPropertyDescriptor(o,k);},
    get(o,k){step('get '+k);return ++gets===1?o[k]:observed(next,'borrow');}
  });
  const result=observe(api[name],record,undefined,token);
  const full=['own '+key,'get '+key,'guard length','guard 0','guard length',
    ...(flag?['guard 1','guard length']:[]),'get '+key,'borrow length','return',
    ...(mode==='read'?['borrow '+(flag?1:0)]:[])];
  equal(log,cut?full.slice(0,cut):full,name+' field order');
  equal(result,cut?['token']:mode==='shrink'?panic:['ok',flag?true:43],name+' field result');
  return {result,log};
}

function checkConstants(apis,key,totals) {
  const names={index:['shared'],paired:['sum','difference'],field:['head','enabled']}[key];
  if(!names)return;
  if(key==='paired')for(const api of apis)equal(Object.keys(api),['difference','sum'],'selected roots');
  const run=key==='field'?fieldTrace:constantTrace;
  for(const name of names) {
    const modes=key==='field'?['read','shrink']:key==='paired'?['read','first','second','overflow']:['read','first'];
    for (const mode of modes) {
      const ref=run(apis[0],name,mode);
      for(const api of apis.slice(1))equal(run(api,name,mode),ref,name);
      totals.histories++;
      if(key==='field')totals.nested++;
      for(let cut=1;cut<=ref.log.length;cut++){
        const expected=run(apis[0],name,mode,cut);
        for(const api of apis.slice(1))equal(run(api,name,mode,cut),expected,name);
        totals.cuts++;
      }
    }
    const field=name==='enabled'?'bits':'numbers';
    const bad=key==='field'?[null,{},[],Object.create({[field]:[]}),{[field]:[null]}]:[null,{},[null],[1n],[-1]];
    for(const arg of bad) {
      for(const api of apis)equal(observe(api[name],arg),invalid,name+' bad receiver');
      totals.invalid++;
    }
  }
}

export function liveChecks(key, legacy, llbc, aeneas) {
  const apis=[legacy,llbc,aeneas];
  const names=key==='index'?['lookup','at']:key==='offsets'?['after','before','far','flag']:[];
  const totals={histories:0,cuts:0,invalid:0,wide:0,late:0,nested:0};
  for (const name of names) {
    const modes=['read','shrink','invalid',...(key==='index'?[]:['overflow'])];
    for (const mode of modes) {
      const ref=trace(legacy,name,mode);
      for (const api of [llbc,aeneas]) equal(trace(api,name,mode),ref,name);
      totals.histories++;
      for(let cut=1;cut<=ref.log.length;cut++) {
        const stopped=trace(legacy,name,mode,cut);
        for(const api of [llbc,aeneas])equal(trace(api,name,mode,cut),stopped,name);
        totals.cuts++;
      }
    }
    for (const arg of [null,true,-1,0.1,1n,max+1,{valueOf(){throw Error('coerced')}}]){
      for(const api of apis){
        equal(observe(api[name],[null],arg),invalid,name+' array before selector');
        equal(observe(api[name],[],arg),range,name+' selector');
      }
      totals.invalid+=2;
    }
  }
  if(key==='offsets'){
    for(const api of apis) {
      reenter(api);
      equal(observe(api.after,[9,-0],-0),['ok','-0'],'preserve signed zero');
    }
    totals.nested++;
    for(const n of [max,max+1,Number.MAX_SAFE_INTEGER]) {
      for(const api of apis){
        const log=[];
        const v=new Proxy([],{get(_,k){log.push(k);return log.length===1?0:k==='length'?n:42;}});
        equal(observe(api.far,v,1),n>max?['ok',42]:panic,'wide bounds');
        equal(log,['length','length',...(n>max?[String(max)]:[])],'wide selector');
      }
      totals.wide++;
    }
    // A malformed changed value is refused by both shared routes. Preserve
    // the older emitter's different behavior as an explicit comparison.
    for (const api of apis) {
      let reads=0;
      const v=new Proxy([4,5],{get(a,k){return k==='1' && ++reads===2 ? 'late' : a[k]}});
      equal(observe(api.after,v,0),api===legacy?['ok','late']:invalid,'late invalid');
    }
    totals.late++;
  }
  checkConstants(apis,key,totals);
  return totals;
}
