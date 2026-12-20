export const names = ['build','one'];
const max = 0xffffffff;
function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('mixed option mismatch ' + String(actual) + ' / ' + String(expected));
}
function call(fn, token) {
  try { return fn(); } catch (e) {
    if (token && token === e) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    if (e.constructor === RangeError && e.message === 'Expected a Rust u32') return 'range';
    if (e.constructor === TypeError && e.message === 'Expected a Rust bool') return 'bool';
    throw e;
  }
}

// Use a result from the first export as the input of the second. After
// both guards the first projection reenters build and changes the next.
function history(api, alias, cut) {
  const stop = {}, log = [];
  const guard = id => ['?tag','tag','tag','tag','?active','active'].map(k => id + k);
  const second = alias ? 'a' : 'b';
  const expected = [...guard('a'),...guard(second),'atag',second+'tag'];
  const mark = k => {
    log.push(k);
    if (log.length === cut) throw stop;
  };
  const a = api.build(4,true).value, b = alias ? a : api.build(5,true).value;
  function live(id, row) {
    const proxy = new Proxy(row,{
      getOwnPropertyDescriptor(t,k) {
        mark(id+'?'+k);
        return Reflect.getOwnPropertyDescriptor(t,k);
      },
      get(t,k,r) {
        expect(r,proxy);
        mark(id+k);
        const value = Reflect.get(t,k,r);
        if (log.length === 13) b.tag = api.build(19,true).value.tag;
        return value;
      },
    });
    return proxy;
  }
  const x = live('a',a), y = alias ? x : live('b',b);
  expect(call(() => api.one(x,y),stop),cut ? 'stopped' : 23);
  expect(log.join(),expected.slice(0,cut || expected.length).join());
  expect(b.tag,cut && cut <= 13 ? (alias ? 4 : 5) : 19);
  return expected.length;
}

export const expected = {valid:48, signedZero:2, invalid:18, histories:2, cuts:28};
export function check(api, native) {
  expect(Object.keys(api).join(),names.join());
  const lines = [], words = [0,1,37,0x80000000,max-1,max];
  for (const x of words) {
    expect(api.build(x,false),null);
    lines.push('none');
    const obj = api.build(x,true);
    expect(Reflect.ownKeys(obj).join(),'value');
    expect(Reflect.ownKeys(obj.value).join(),'tag,active');
    lines.push(obj.value.tag + ' ' + obj.value.active);
    for (const y of words)
      lines.push(call(() => api.one(obj.value,{tag:y,active:false})));
    obj.value.tag = 42;
    expect(api.build(x,true).value.tag,x);
  }
  expect(lines.join('\n'),native.trimEnd());
  const zero = api.build(-0,true).value;
  expect(zero.tag,-0);
  expect(api.one(zero,zero),-0);
  const bad = [null,0,{},[],Object.create(zero),{tag:0},{tag:1,active:1},{tag:-1,active:false}];
  for (const x of bad) {
    expect(call(() => api.one(x,zero)),'invalid');
    expect(call(() => api.one(zero,x)),'invalid');
  }
  expect(call(() => api.build(-1,false)),'range');
  expect(call(() => api.build(0,1)),'bool');
  let cuts = 0;
  for (const alias of [false,true]) {
    const length = history(api,alias,0);
    for (let i = 1; i <= length; i++) {
      history(api,alias,i);
      cuts++;
    }
  }
  return {valid:lines.length,signedZero:2,invalid:2*bad.length+2,histories:2,cuts};
}

// Keep invalid post-validation values separate from the Rust comparison.
export function lateInvalid(api, legacy) {
  for (const [v,old] of [[null,1],[-1,0],[2**32,'panic']]) {
    let reads = 0;
    const left = {get tag(){ return ++reads <= 3 ? 2 : v; }, active:true};
    expect(call(() => api.one(left,api.build(1,true).value)),legacy ? old : 'invalid');
    expect(reads,4);
  }
}
