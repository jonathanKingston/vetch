// Shared by Node and Chromium. Check both argument orders and both
// outcomes even when the branch does not return the payload.
export function checkChoices(signed, text) {
  const counts = {valid:0,invalid:0};
  function correct(actual, value, some) {
    if (!some ? actual!==null : !actual || Object.getPrototypeOf(actual)!==Object.prototype ||
        Reflect.ownKeys(actual).length!==1 || !Object.hasOwn(actual,'value') ||
        !Object.is(actual.value,value)) throw Error('wrong Option result');
    counts.valid++;
  }
  function fails(call, kind, msg) {
    try { call(); }
    catch (e) {
      if (e instanceof kind && e.message===msg) { counts.invalid++; return; }
      throw e;
    }
    throw Error('invalid argument was accepted');
  }
  for (const n of [-2147483648,-1,0,1,2147483647]) {
    correct(signed.always(n),n,true);
    for(const b of [false,true])correct(signed.to_i(n,b),n,b);
  }
  for(const s of ['','\0','a\0b','e\u0301','é','東','𝄞','\u{10ffff}']) {
    for(const b of [false,true]) {
      correct(text.present(s,b),s,b);
      correct(text.reversed(b,s),s,!b);
    }
  }
  const trap = {valueOf(){throw Error('coerced')},toString(){throw Error('coerced')}};
  for(const n of [-2147483649,2147483648,-0,NaN,Infinity,0.5,'1',false,null,1n,trap]) {
    fails(()=>signed.to_i(n,false),RangeError,'Expected a Rust i32');
    fails(()=>signed.always(n),RangeError,'Expected a Rust i32');
  }
  for(const s of ['\ud800','\udfff','a\ud800b',null,undefined,0,1n,true,trap]){
    fails(()=>text.present(s,false),TypeError,'Invalid Rust value');
    fails(()=>text.reversed(true,s),TypeError,'Invalid Rust value');
  }
  for (const flag of [0,null,'false',1n,trap]) {
    fails(()=>signed.to_i(1,flag),TypeError,'Expected a Rust bool');
    fails(()=>text.present('',flag),TypeError,'Expected a Rust bool');
    fails(()=>text.reversed(flag,trap),TypeError,'Expected a Rust bool');
  }
  fails(()=>signed.to_i(-0,0),RangeError,'Expected a Rust i32');
  fails(()=>text.present(trap,0),TypeError,'Invalid Rust value');
  const first=signed.always(4);
  first.value=2;
  correct(signed.always(4),4,true);
  return counts;
}

// The String is validated at entry. The source match observes only the tag.
export function checkTextPresence({absent}) {
  if (absent(null)!==true) throw Error('None was treated as present');
  for (const value of ['', 'é🦀\0', 'a'.repeat(64)])
    if (absent({value})!==false) throw Error('Some was treated as absent');

  let invalid=0;
  for (const v of [undefined,0,[],Object.assign([],{value:'text'}),{},Object.create({value:'text'}),
    {value:new String('x')},{value:false},{value:'\ud800'}]) {
    try { absent(v); }
    catch (e) {
      if (e.constructor===TypeError && e.message==='Invalid Rust value') { invalid++; continue; }
      throw e;
    }
    throw Error('malformed optional text accepted');
  }

  for (const fail of [0,1,2]) {
    const log=[], marker={};
    const record=key=>{log.push(key);if (log.length===fail) throw marker;};
    const input=new Proxy({get value(){record('read');return 'é';}},
      {getOwnPropertyDescriptor(target,key){record('own '+String(key));return Reflect.getOwnPropertyDescriptor(target,key);}});
    try {
      if (absent(input)!==false || fail) throw Error('unexpected optional text return');
    } catch (error) {
      if (!fail || error!==marker) throw error;
    }
    if (log.join(',')!==(fail===1?'own value':'own value,read')) throw Error('changed optional text observations');
  }
  return {valid:4,invalid,histories:3};
}

// Browser and Node must see the same unchecked reply identity from a checked
// platform. Use a sentinel getter to detect unintended eager projections.
export function checkOptionalQuery({find}, {install}) {
  const calls = [];
  const marker = {};
  const never = () => { throw Error('unexpected platform effect'); };
  const reply = {get value(){throw Error('read through the host reply');}};
  const lookup = i => {
    calls.push(i);
    if (i === 1) return null;
    if (i === 2) return {value:'é🦀\0'};
    return reply;
  };
  install(lookup, never);
  if (find(0)!==null || find(-0)!==null || calls.length) throw Error('query on skipped branch');
  const empty = find(1);
  if (!empty || !Object.hasOwn(empty,'value') || empty.value!==null) throw Error('lost Some(None)');
  if (find(2).value.value!=='é🦀\0') throw Error('incorrect nested text');
  const a = find(0xffffffff), b = find(0xffffffff);
  if (a===b || a.value!==reply || b.value!==reply) throw Error('wrong outer or inner identity');
  let invalid = 0;
  for (const arg of [-1,0x100000000,0.5,NaN,Infinity,1n,true,null,'1']) {
    try {find(arg);}
    catch (e) {
      if (e.constructor!==RangeError || e.message!=='Expected a Rust u32') throw e;
      invalid++;
      continue;
    }
    throw Error('invalid u32 admitted');
  }
  if (calls.join(',')!=='1,2,4294967295,4294967295') throw Error('unexpected query arguments');
  calls.length=0;
  install(i => {calls.push(i);throw marker;},never);
  try {find(3);throw Error('exception suppressed');} catch(e) {if(e!==marker) throw e;}
  install(i => {
    if(i!==4) return lookup(i);
    calls.push(i);
    if (find(0)!==null || find(2).value.value!=='é🦀\0') throw Error('bad nested lookup');
    return reply;
  }, never);
  if (find(4).value!==reply || calls.join(',')!=='3,4,2') throw Error('incorrect re-entry');
  install(never,never);
  return {invalid, calls:7};
}

// Every call receives a new result, and a throw must prevent all later calls.
export function checkHostedValues(api, platform) {
  const never=()=>{throw Error('unexpected host call');};
  platform.install(never,never);
  const presence=checkTextPresence(api);
  const query=checkOptionalQuery(api,platform);
  const tags=[7,8,9], trace=[];
  function expect(actual, values) {
    if (!Array.isArray(actual) || actual.length!==values.length || values.some((v,i)=>actual[i]!==v))
      throw Error('different ordered values');
  }
  let previous;
  for(const replies of [[7,8,9],[0,4,5],[7,0xffffffff,0]]) {
    trace.length=0;
    platform.install(never,i=>{trace.push(i);return replies[trace.length-1];});
    const result=api.evaluation_order();
    expect(trace,tags);
    expect(result,[replies[0]===7?replies[1]:0,replies[2]]);
    if(result===previous) throw Error('reused vector');
    previous=result;
    result[0]=12;
  }
  for(const stop of tags) {
    trace.length=0;
    const marker={};
    platform.install(never,i=>{trace.push(i);if(i===stop)throw marker;return i;});
    try {api.evaluation_order();throw Error('lost mark exception');}
    catch(e){if(e!==marker)throw e;}
    expect(trace,tags.slice(0,tags.indexOf(stop)+1));
  }
  trace.length=0;
  let active=false,inner;
  platform.install(never,i=>{
    trace.push(i);
    if (!active && i===9) {
      active=true;
      inner=api.evaluation_order();
      active=false;
    }
    return active?i+1:i;
  });
  const outer=api.evaluation_order();
  expect(outer,[8,9]);
  expect(inner,[0,10]);
  expect(trace,[7,8,9,7,8,9]);
  if(outer===inner) throw Error('aliased reentrant results');
  platform.install(never,never);
  return {presence,query,ordered:3,throws:3,nested:1};
}
