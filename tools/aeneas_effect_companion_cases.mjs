// The public boundary validates first, then the Rust match observes a live
// payload. An ignored Err or unit Ok has no second payload projection.
const same = (a,b) => {
  if (JSON.stringify(a) !== JSON.stringify(b)) throw Error('effect companion ' + JSON.stringify({a,b}));
};

function observe(api, name, key, stop, k) {
  const log = [], failure = Error('payload');
  const unit = name === 'check', word = unit ? key === 'err' : key === 'ok';
  let n = 0;
  const step = item => {
    log.push(item);
    if (stop === log.length) throw failure;
  };
  const payload = new Proxy({[key]:true}, {
    ownKeys(t) { step('keys'); return Reflect.ownKeys(t); },
    getOwnPropertyDescriptor(t, p) { step('has ' + p); return Reflect.getOwnPropertyDescriptor(t, p); },
    get(t, p) {
      step('get ' + p);
      if (p !== key) throw Error('wrong arm');
      n++;
      return word ? api.plus(n) : unit ? undefined : false;
    }
  });
  try {
    const v = unit ? api.check(payload) : api.flag(payload, k);
    return {log,value:v};
  } catch (e) {
    if (e === failure) return {log,stopped:true};
    if (k === -1 && e.constructor === RangeError && e.message === 'Expected a Rust u32')
      return {log,rejected:true};
    throw e;
  }
}

function history(api, name, key) {
  const unit = name === 'check', word = unit ? key === 'err' : key === 'ok';
  const reads = ['keys','has ' + key,'has ok'];
  if (key === 'err') reads.push('has err');
  reads.push(...Array(word ? 3 : 1).fill('get ' + key));
  if (!unit) same(observe(api, name, key, 0, -1), {log:reads,rejected:true});
  reads.push('has ok');
  if (word) reads.push('get ' + key);
  same(observe(api, name, key, 0, 2), {log:reads,value:unit ? (word ? 5 : 1) : (word ? 7 : 2)});
  for (let i=1;i<=reads.length;i++)
    same(observe(api, name, key, i, 2), {log:reads.slice(0,i),stopped:true});
  return reads.length;
}

// Exercise both ordinary effects and every possible exception prefix.
// Inspect the target directly after failure to avoid incidental proxy reads.
function live(api, name, stop, option) {
  const record = name === 'toggle', failure = Error(name);
  const target = record ? {tag:7,active:false} : [4,8];
  const log = [];
  const step = key => {
    log.push(key);
    if (stop === log.length) throw failure;
  };
  let lengths = 0;
  const receiver = new Proxy(target, record ? {
    getOwnPropertyDescriptor(t,k) {
      step('has ' + k);
      return Reflect.getOwnPropertyDescriptor(t,k);
    },
    get(t,k) {
      step('get ' + k);
      return k === 'tag' ? api.plus(t[k]) : t[k];
    },
    set(t,k,b) {
      if (k !== 'active' || b !== true) throw Error('wrong update');
      step('enter');
      t[k] = option === 'transform' ? !b : b;
      step('stored');
      return true;
    }
  } : {
    get(t,k) {
      step('get ' + k);
      if (k === 'length' && ++lengths === 4 && option === 'shrink') return 0;
      if (k !== 'splice') return t[k];
      return function(...args) {
        if (this !== receiver) throw Error('changed receiver');
        same(args,[0,1]);
        step('enter');
        const removed = t.splice(...args);
        step('stored');
        return {get 0() { step('result'); return api.plus(removed[0]); }};
      };
    }
  });
  let value;
  try {
    value = record ? api.toggle(receiver,option === 'bad' ? 1 : true) : api[name](receiver);
  } catch (e) {
    if (e === failure) value = 'stopped';
    else if (option === 'bad' && e.constructor === TypeError && e.message === 'Expected a Rust bool') value = 'bad';
    else if (option === 'shrink' && e.constructor === Error && e.message === 'Rust panic') value = 'panic';
    else throw e;
  }
  return {log,target,value};
}

function effects(api, name) {
  const record = name === 'toggle';
  const reads = record ?
    ['has tag','get tag','get tag','get tag','has active','get active'] :
    ['get length','get 0','get length','get 1','get length','get length'];
  const before = record ? {tag:7,active:false} : [4,8];
  const after = record ? {tag:7,active:true} : [8];
  const log = [...reads,...(record ? [] : ['get splice']),'enter','stored',record ? 'get active' : 'result'];
  same(live(api,name,0), {log,target:after,value:record ? true : 5});
  same(live(api,name,0,record ? 'bad' : 'shrink'),
    {log:reads,target:before,value:record ? 'bad' : 'panic'});
  if (record) same(live(api,name,0,'transform'), {log,target:before,value:false});
  for (let i=1;i<=log.length;i++)
    same(live(api,name,i), {log:log.slice(0,i),target:i>log.indexOf('stored') ? after : before,value:'stopped'});
  return log.length;
}

function invalidInputs(name) {
  const none = [undefined,null,{},true,1];
  if (name === 'toggle') return [...none,[],{tag:0},{active:false},{tag:0,active:1},
    {tag:-1,active:false},{tag:2**32,active:true}];
  return [...none,new Uint32Array([1]),[-1],[2**32],[null],[0,NaN],[1,2.5]];
}

function check(name, api, rows) {
  same(Object.keys(api).sort(), [name,'plus'].sort());
  const seen = new Set();
  let panics = 0, invalid = 0;
  for (const line of rows.trim().split('\n')) {
    const [root,args,value,after] = JSON.parse(line), key = JSON.stringify([root,args]);
    if (!['plus',name].includes(root) || seen.has(key)) throw Error('invalid case ' + key);
    seen.add(key);
    if (root === 'check' && args[0].ok === null) args[0].ok = undefined;
    let observed;
    try { observed = api[root](...args); } catch (e) {
      if (value !== 'panic' || e.constructor !== Error || e.message !== 'Rust panic') throw e;
      observed = 'panic';
      panics++;
    }
    if (!Object.is(observed, value)) throw Error('wrong result ' + key);
    if (after !== undefined) same(args[0],after);
  }
  const result = name === 'check' || name === 'flag';
  const malformed = result ?
    [undefined,null,[],{},true,1,{ok:1,err:false},{ok:null},{err:'bad'},{ok:2**32},{err:-1}] :
    invalidInputs(name);
  for (const arg of malformed) {
    const before = structuredClone(arg);
    try { api[name](arg, result ? 2 : true); } catch (e) {
      if (e.constructor !== TypeError || e.message !== 'Invalid Rust value') throw e;
      same(arg,before);
      invalid++;
      continue;
    }
    throw Error('malformed input accepted');
  }
  const cuts = result ? history(api,name,'ok') + history(api,name,'err') : effects(api,name);
  return {native:seen.size,panics,invalid,cuts};
}

// Explicit discrepancies for malformed values produced *after* validation.
// Never return them on a shared boundary. A preceding store must survive.
function lateInvalid(name, api, reference) {
  const result = name === 'flag' || name === 'check', record = name === 'toggle';
  for (const invalid of [-1,1.25,2**32]) {
    let reads = 0, written = false;
    const read = () => ++reads === 4 ? invalid : 0;
    const args = record ? [{
      tag:0,
      get active() { return written ? invalid : false; },
      set active(v) { written = v; }
    }, true] : name === 'flag' ? [{get ok() { return read(); }}, 0] :
      name === 'check' ? [{get err() { return read(); }}] :
      [Object.assign([7], { splice() { this.length = 0; written = true; return [invalid]; } })];
    let actual;
    try { actual = api[name](...args); }
    catch (e) { actual = [e.constructor.name,e.message]; }
    const legacy = name === 'flag' && invalid >= 2**32 ? ['Error','Rust panic'] : invalid;
    same(actual,reference ? legacy : ['TypeError',record ? 'Expected a Rust bool' : 'Invalid Rust value']);
    same([reads,written],result ? [4,false] : [0,true]);
    if (!result && !record) same(args[0].length,0);
  }
}

export const receivers = [
  ['complex','flag',16,2,14], ['complex','check',9,1,14],
  ['words','take',10,2,10], ['words','drop_item',10,2,10], ['complex','toggle',12,1,9]
].map(([family,name,native,panics,cuts]) => ({
  family,name,directory:'aeneas-companion-' + name,names:[name,'plus'],
  check:(api,rows) => check(name,api,rows),
  lateInvalid:(api,reference) => lateInvalid(name,api,reference),
  expected:{native,panics,invalid:11,cuts}
}));
