export const names = ['one', 'flip', 'by_ref', 'toggle', 'addr', 'inc', 'opt', 'build',
  'tags', 'add', 'flag', 'check', 'either'];
export const expected = {valid:114, panics:13, invalid:13, histories:13, stops:87};

// A changing getter, aliased arguments, and a throw at each observed operation.
// Keep the backing array outside the proxy so inspection adds no observations.
function trace(api, name, stop = 0) {
  const events = [];
  const marker = {};
  const observe = event => {
    events.push(event);
    if (events.length === stop) throw marker;
    if (events.length > 64) throw Error('Unexpected extra record access');
  };
  let tag = 9, active = false, reads = 0;
  const row = {
    get tag() { observe('tag'); return tag + reads++; },
    set tag(v) { observe('tag=' + v); tag = v; },
    get active() { observe('active'); return active; },
    set active(v) { observe('active=' + v); active = v; },
  };
  const wrap = {
    get value() { observe('value'); return name === 'opt' ? row : true; }
  };
  const array = [row];
  const vector = new Proxy(array, {
    get(a,key) { observe('vector.' + String(key)); return Reflect.get(a,key); },
    set(a,key,v) { observe('vector.' + String(key) + '='); return Reflect.set(a,key,v); }
  });
  const result = {get ok(){ observe('ok'); return name === 'flag' ? 4 : undefined; }};
  const args = {
    one:[row,row], flip:[row], by_ref:[row,2], toggle:[row,true],
    addr:[row,row], inc:[row], opt:[wrap], build:[7,true],
    tags:[vector], add:[vector,7], flag:[result,1], check:[result], either:[wrap,wrap]
  };
  let value;
  try { value = api[name](...args[name]); }
  catch(error) {
    if (error !== marker) throw error;
    value = 'threw';
  }
  return {events, value, tag, active, reads, appended: array.slice(1)};
}

// Observed public order from the original emitter. Values, record fields,
// getter count and appended rows are checked after the last access.
const histories = {
  add: ['vector.length vector.0 tag tag tag active vector.length vector.push vector.length vector.1= vector.length=',null,9,false,3,[{'tag':7, 'active':false}]],
  addr: ['tag tag tag active tag tag tag active tag tag=15',null,15,false,7,[]],
  build: ['',{'value':{'tag':7, 'active':true}},9,false,0,[]],
  by_ref: ['tag tag tag active tag',14,9,false,4,[]],
  check: ['ok',1,9,false,0,[]],
  either: ['value value value',true,9,false,0,[]],
  flag: ['ok ok ok ok',5,9,false,0,[]],
  flip: ['tag tag tag active active active=true',null,9,true,3,[]],
  inc: ['tag tag tag active tag tag=13',null,13,false,4,[]],
  one: ['tag tag tag active tag tag tag active tag tag',31,9,false,8,[]],
  opt: ['value value value value value tag value tag value tag value value active value tag',12,9,false,4,[]],
  tags: ['vector.length vector.0 tag tag tag active vector.length vector.length vector.0 tag',12,9,false,4,[]],
  toggle: ['tag tag tag active active=true active',true,9,true,3,[]],
};

function same(actual, wanted, label) {
  if (JSON.stringify(actual) !== JSON.stringify(wanted))
    throw Error(label + ': ' + JSON.stringify(actual) + ' expected ' + JSON.stringify(wanted));
}

export function check(api, native) {
  same(Object.keys(api).sort(), [...names].sort(), 'exports');
  const counts = {valid:0, panics:0, invalid:0, histories:0, stops:0};
  const lines = native.trimEnd().split('\n');
  let i = 0;
  function next(value) {
    same(String(value), lines[i++], 'native row ' + i);
    counts[value === 'panic' ? 'panics' : 'valid']++;
  }
  function checked(f) {
    let value;
    try { value = f(); }
    catch (error) {
      if (error.constructor !== Error || error.message !== 'Rust panic') throw error;
      value = 'panic';
    }
    next(value);
  }
  const row = (tag, active) => ({tag, active});
  const read = x => x.tag + ' ' + x.active;
  for (const n of [0,1,2**31,2**32-1]) {
    for (const k of [0,1,2**32-1]) {
      checked(() => api.one(row(n,true), row(k,false)));
      checked(() => api.by_ref(row(n,false), k));
      checked(() => api.flag({ok:n}, k));
      next(api.flag({err:n !== 0}, k));
    }
    for (const b of [false,true]) {
      const x = row(n,b);
      same(api.flip(x), undefined, 'flip');
      next(read(x));
      next(api.toggle(x,b) + ' ' + read(x));
      same(api.inc(x), undefined, 'inc');
      next(read(x));
      same(api.addr(x,row(n,!b)), undefined, 'addr');
      next(read(x));
      const built = api.build(n,b);
      next(built === null ? 'none' : read(built.value));
      next(api.opt(built));
      const rows = [x];
      same(api.add(rows,n), undefined, 'add');
      if (rows[0] !== x || rows[1] === x) throw Error('append identity');
      next(rows.length + ' ' + read(rows[0]) + ' ' + read(rows[1]));
      next(api.tags(rows));
    }
    next(api.check({err:n}));
  }
  next(api.check({ok:undefined}));
  checked(() => api.tags([]));
  const bits = [null,{value:true},{value:false}];
  for (const a of bits) for (const b of bits) next(api.either(a,b));
  same(i, lines.length, 'native observations');
  const x = row(4,false), invalid = {
    one:[x,{}], flip:[{}], by_ref:[x,-1], toggle:[x,1], addr:[x,{}], inc:[{tag:0}],
    opt:[{value:{}}], build:[4,1], tags:[[{}]], add:[[x],-1], flag:[{ok:true},0],
    check:[{ok:null}], either:[false,null],
  };
  for (const name of names) {
    let threw = false;
    try { api[name](...invalid[name]); }
    catch (error) {
      const number = name === 'by_ref' || name === 'add';
      const bit = name === 'toggle' || name === 'build';
      if (error.constructor !== (number ? RangeError : TypeError)) throw error;
      same(error.message, number ? 'Expected a Rust u32' : bit ? 'Expected a Rust bool' : 'Invalid Rust value', name);
      threw = true;
    }
    same(threw,true,name);
    same(x,row(4,false),'invalid mutation');
    same(invalid.add[0].length,1,'invalid append');
    counts.invalid++;
    const [order, value, tag, active, reads, appended] = histories[name];
    const events = order ? order.split(' ') : [];
    const end = trace(api, name);
    same(end, {events, value:value === null ? undefined : value, tag, active, reads, appended}, name);
    counts.histories++;
    for (let j = 1; j <= events.length; j++) {
      const done = events.slice(0, j-1);
      const tagWrite = done.find(s => s.startsWith('tag='));
      same(trace(api,name,j), {
        events:events.slice(0,j), value:'threw',
        tag:tagWrite ? Number(tagWrite.slice(4)) : 9, active:done.includes('active=true'),
        reads:done.filter(s => s === 'tag').length,
        appended:done.includes('vector.1=') ? [row(7,false)] : [],
      }, name + ' stop ' + j);
      counts.stops++;
    }
  }
  same(counts, expected, 'coverage');
  return counts;
}
