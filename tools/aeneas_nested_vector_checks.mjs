// Browser replay of the two distinct bounds checks and the captured
// inner receiver. During the call the outer array can yield a new row.
function check(ok, why) {
  if (!ok) throw Error('nested vectors: ' + why);
}
const indices = {nested:[0,0], inner:[1,2], flag:[0,1]};
function observe(api, name, mode, cut = 0) {
  const [i,j] = indices[name], token = {}, trace = [];
  const visit = what => {
    trace.push(what);
    if (trace.length === cut) throw token;
  };
  const base = name === 'flag' ? false : 1;
  const guard = new Proxy([base], {
    get(row, key) {
      visit('guard ' + key);
      return row[key];
    }
  });
  const leaf = name === 'flag' ? true : 61;
  let lengths = 0, selected = false;
  const live = new Proxy([], {
    get(_, key) {
      visit('row ' + key);
      if (key === 'length') {
        if (mode === 'short') return j;
        if (mode === 'reenter') {
          const again = api[name](name === 'flag' ? [[true,false]] : [[7],[1,2,8]]);
          visit('reentered ' + again);
        }
        return mode === 'wide' ? 2 ** 32 : j + 1;
      }
      check(key === String(j), 'inner selector');
      return mode === 'malformed' ? 'bad' : leaf;
    }
  });
  const receiver = new Proxy([guard,guard], {
    get(rows,key) {
      visit('outer ' + key);
      if (key === 'length' && ++lengths === 4) {
        if (mode === 'absent') return i;
        if (mode === 'wide') return 2 ** 32;
      }
      if (lengths !== 4 || key === 'length') return rows[key];
      check(key === String(i) && !selected, 'single row capture');
      selected = true;
      return live;
    }
  });
  try {
    const result = api[name](receiver);
    return {trace,result};
  } catch (error) {
    if (error === token) return {trace,injected:true};
    if (error?.name === 'Error' && error.message === 'Rust panic') return {trace,panic:true};
    throw error;
  }
}
function invalid(run) {
  let caught;
  try {run();} catch (error) {caught=error;}
  check(caught instanceof TypeError && caught.message === 'Invalid Rust value', 'invalid receiver');
}
export function nestedChecks(reference, llbc, aeneas) {
  const stats = {histories:0,cuts:0,invalid:0,stricter:0};
  const same = (actual,expected) => check(JSON.stringify(actual) === JSON.stringify(expected), 'trace or result');
  for (const [name,[i,j]] of Object.entries(indices)) {
    for (const mode of ['stable','absent','short','reenter','wide']) {
      const expected = observe(reference,name,mode);
      const reads = k => ['outer length','outer '+k,'guard length','guard 0','guard length'];
      const trace = [...reads(0),...reads(1),'outer length','outer length'];
      if (mode !== 'absent') trace.push('outer '+i,'row length');
      if (mode === 'reenter') trace.push('reentered '+({nested:7,inner:8,flag:false})[name]);
      if (mode === 'absent' || mode === 'short') same(expected,{trace,panic:true});
      else {
        trace.push('row '+j);
        same(expected,{trace,result:name === 'flag' ? true : 61});
      }
      for (const api of [llbc,aeneas]) same(observe(api,name,mode),expected);
      stats.histories++;
      for (let k=1;k<=trace.length;k++) {
        const stopped = {trace:trace.slice(0,k),injected:true};
        for (const api of [reference,llbc,aeneas]) same(observe(api,name,mode,k),stopped);
        stats.cuts++;
      }
    }
    for (const bad of [null,[1],[{}],[null],[[undefined]],[['bad']]]) {
      for (const api of [reference,llbc,aeneas]) invalid(()=>api[name](bad));
      stats.invalid++;
    }
    for (const api of [reference,llbc,aeneas]) {
      check(Object.is(api.nested([[-0]]),-0), 'signed zero');
      check(api.inner([[],[0,1,0xffffffff]]) === 0xffffffff, 'maximum');
    }
    check(observe(reference,name,'malformed').result === 'bad', 'late legacy read');
    for (const api of [llbc,aeneas]) invalid(()=>observe(api,name,'malformed'));
    stats.stricter++;
  }
  return stats;
}
