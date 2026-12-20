// The guard reads the word three times. Only the next load feeds
// wrapping_add. The Rust result is unit, so there is no post-store load.
function equal(actual,expected) {
 if (JSON.stringify(actual)!==JSON.stringify(expected))
  throw Error('wrapping update mismatch '+JSON.stringify({actual,expected}));
}

function observe(fn,mode,cut=0) {
 const target={tag:7,active:false}, events=[], token={};
 let reads=0;
 const visit=name=>{events.push(name);if(events.length===cut)throw token};
 const live=new Proxy(target,{
  getOwnPropertyDescriptor(t,k){
   visit('own '+k);
   return Reflect.getOwnPropertyDescriptor(t,k);
  },
  get(t,k){
   visit('get '+k);
   if(k==='tag'&&++reads===4){
    if(mode==='wrap')return 0xffffffff;
    if(mode==='invalid')return 'bad';
    if(mode==='changed')return 30;
   }
   return t[k];
  },
  set(t,k,v){
   t[k]=v;
   visit('set '+k+' '+v);
   if(mode==='reenter'){
    t.active=true;
    fn(t);
   }
   return true;
  }
 });
 let outcome;
 try {outcome=fn(live)===undefined?'unit':'unexpected return'}
 catch(e){outcome=e===token?'stop':[e.name,e.message]}
 return {events,target,outcome};
}

export function wrappingChecks(reference,llbc,aeneas) {
 const entries=[reference,llbc,aeneas],stats={histories:0,cuts:0,invalid:0,stricter:0,offsets:0};
 const load=['own tag','get tag','get tag','get tag','own active','get active','get tag'];
 for(const [mode,stored] of [['stable',8],['wrap',0],['changed',31],['reenter',8]]) {
  const events=[...load,'set tag '+stored];
  const target=mode==='reenter'?{tag:9,active:true}:{tag:stored,active:false};
  for(const api of entries)equal(observe(api.inc,mode),{events,target,outcome:'unit'});
  stats.histories++;
  for(let cut=1;cut<=events.length;cut++){
   const state={tag:cut===events.length?stored:7,active:false};
   for(const api of entries)equal(observe(api.inc,mode,cut),{events:events.slice(0,cut),target:state,outcome:'stop'});
   stats.cuts++;
  }
 }
 const failed={events:load,target:{tag:7,active:false},outcome:['RangeError','Expected a Rust u32']};
 equal(observe(reference.inc,'invalid'),{events:[...load,'set tag 0'],target:{tag:0,active:false},outcome:'unit'});
 for(const api of entries.slice(1))equal(observe(api.inc,'invalid'),failed);
 stats.stricter++;
 for(const bad of [null,{}, {tag:0}, {tag:-1,active:true}, {tag:0,active:1}, {tag:4294967296,active:false}]) {
  for(const api of entries){
   const input=structuredClone(bad);
   let outcome='accepted';
   try{api.inc(input)}catch(error){outcome=error.name}
   equal(outcome,'TypeError');equal(input,bad);
  }
  stats.invalid++;
 }
 if (typeof reference.plus==='function') {
  for(const [input,expected] of [[0,1],[0xfffffffe,0xffffffff],[0xffffffff,['Error','Rust panic']]]){
   for(const api of entries){
    let answer;
    try{answer=api.plus(input)}catch(error){answer=[error.name,error.message]}
    equal(answer,expected);
   }
   stats.offsets++;
  }
 }
 return stats;
}
