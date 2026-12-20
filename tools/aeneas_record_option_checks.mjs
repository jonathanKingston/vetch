// Each access to the wrapper can produce a different object. The final
// field lookup must still follow the complete public validation schedule.
function expect(condition, message) {
  if (!condition) throw Error('optional record: ' + message);
}

function observe(api, root, cut, malformed) {
  const stop = {}, trace = [];
  const visit = label => {
    trace.push(label);
    if (trace.length === cut) throw stop;
  };
  let count = 0;
  const option = new Proxy({value: null}, {
    getOwnPropertyDescriptor(target, key) {
      visit('own ' + key);
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(_, key) {
      expect(key === 'value', 'unexpected option key');
      const i = ++count;
      visit('value ' + i);
      return new Proxy({tag: i, active: i === 10}, {
        getOwnPropertyDescriptor(target, field) {
          visit(i + ' own ' + field);
          return Reflect.getOwnPropertyDescriptor(target, field);
        },
        get(row, field) {
          visit(i + ' read ' + field);
          return i === 10 && malformed ? 'invalid' : row[field];
        }
      });
    }
  });
  try {
    return {trace, result: api[root](option)};
  } catch (error) {
    if (error === stop) return {trace, stopped: true};
    throw error;
  }
}

export function recordOptionChecks(reference, llbc, aeneas) {
  const stats = {histories: 0, cuts: 0, invalid: 0, stricter: 0};
  const same = (a, b) => expect(JSON.stringify(a) === JSON.stringify(b), 'trace, exception or result');
  const invalid = f => {
    let error;
    try { f(); } catch (e) { error = e; }
    expect(error?.name === 'TypeError' && error.message === 'Invalid Rust value', 'malformed input');
  };
  for (const [name, field, result] of [['opt','tag',10], ['enabled','active',true]]) {
    const trace = ['own value','value 1','value 2','value 3','value 4','4 own tag',
      'value 5','5 read tag','value 6','6 read tag','value 7','7 read tag',
      'value 8','8 own active','value 9','9 read active','value 10','10 read ' + field];
    const modules = [reference, llbc, aeneas];
    for (const api of modules) same(observe(api, name, 0, false), {trace, result});
    stats.histories++;
    for (let cut = 1; cut <= trace.length; cut++) {
      for (const api of modules)
        same(observe(api, name, cut, false), {trace: trace.slice(0, cut), stopped: true});
      stats.cuts++;
    }
    for (const bad of [undefined,0,{},[],Object.create({value:{tag:1,active:true}}),
      {value:null},{value:[]},{value:{active:false}},{value:{tag:0}},
      {value:{tag:1,active:1}},{value:{tag:2**32,active:true}}]) {
      for (const api of modules) invalid(() => api[name](bad));
      stats.invalid++;
    }
    expect(observe(reference, name, 0, true).result === 'invalid', 'reference late read');
    for (const api of [llbc, aeneas]) invalid(() => observe(api, name, 0, true));
    stats.stricter++;
  }
  for (const api of [reference, llbc, aeneas]) {
    expect(api.opt(null) === 3 && api.enabled(null) === false, 'absent');
    expect(api.build(0, false) === null, 'absent result');
    const a = api.build(0xffffffff, true), b = api.build(0xffffffff, true);
    expect(a !== b && a.value !== b.value && Object.getPrototypeOf(a.value) === Object.prototype, 'fresh records');
    same(Object.keys(a.value), ['tag','active']);
    a.value.tag = 0;
    expect(api.opt(b) === 0xffffffff && api.enabled(b) === true, 'separate rows');
    expect(Object.is(api.opt(api.build(-0, true)), -0), 'signed zero');
  }
  return stats;
}

export function recordOffsetChecks(reference,llbc,aeneas) {
  const options=recordOptionChecks(reference,llbc,aeneas);
  let offsets=0;
  for(const [input,expected] of [[0,1],[0xfffffffe,0xffffffff],[0xffffffff,'Rust panic']]){
    for(const api of [reference,llbc,aeneas]){
      let actual;
      try {actual=api.plus(input);}
      catch(error){if(error.name!=='Error')throw error;actual=error.message;}
      expect(actual===expected,'independent addition');
      const row=api.build(input,true);
      expect(api.opt(row)===input&&api.enabled(row)===true,'intact optional export');
    }
    offsets++;
  }
  return {options,offsets};
}
