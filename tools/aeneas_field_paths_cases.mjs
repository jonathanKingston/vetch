export const names = ['choose', 'plus', 'nested', 'from_right'];
const max = 0xffffffff;

function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('field arithmetic ' + String(actual) + ' / ' + String(expected));
}

function call(fn, token) {
  try { return fn(); } catch (e) {
    if (token && e === token) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === RangeError && e.message === 'Expected a Rust u32') return 'range';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    throw e;
  }
}

// A getter on the selected field may change the receiver or throw.
// No additional read of the opposite branch is allowed.
function choiceHistory(api, left, cut) {
  const trace = ['?x','x','x','x','?y','y','y','y',left ? 'x' : 'y'];
  const log = [], token = {};
  function mark(key) {
    log.push(key);
    if (log.length === cut) throw token;
  }
  const p = new Proxy({x:11,y:23}, {
    getOwnPropertyDescriptor(t,key) {
      mark('?' + key);
      return Reflect.getOwnPropertyDescriptor(t,key);
    },
    get(t,key,receiver) {
      expect(receiver,p);
      mark(key);
      if (log.length === trace.length) t[key] = api.plus(t[key]);
      return t[key];
    }
  });
  expect(call(() => api.choose(p,left),token), cut ? 'stopped' : left ? 12 : 24);
  expect(log.join(','),trace.slice(0,cut || trace.length).join(','));
  return trace.length;
}

function nestedHistory(api, name, alias, cut) {
  const log = [], token = {}, reverse = name === 'from_right';
  const record = key => {
    log.push(key);
    if (log.length === cut) throw token;
  };
  const branch = (key, id) => {
    const field = k => [key, id + '?' + k, ...Array(3).fill([key, id + k]).flat()];
    return ['?' + key, key, key, key, ...field('x'), ...field('y')];
  };
  const right = alias ? 'a' : 'b';
  const trace = [...branch('a', 'a'), ...branch('b', right),
    ...(reverse ? ['b', right + 'y', 'a', 'newx'] : ['a', 'ax', 'b', 'newx'])];
  const parent = {};
  function observe(id, target) {
    const proxy = new Proxy(target, {
      getOwnPropertyDescriptor(t, key) {
        record(id + '?' + key);
        return Reflect.getOwnPropertyDescriptor(t, key);
      },
      get(t, key, receiver) {
        expect(receiver, proxy);
        record(id + key);
        if (log.length === 42) {
          parent[reverse ? 'a' : 'b'] = observe('new', {x: api.plus(3), y: 0});
        }
        return t[key];
      }
    });
    return proxy;
  }
  parent.a = observe('a', {x: 11, y: 23});
  parent.b = alias ? parent.a : observe('b', {x: 19, y: 27});
  const result = call(() => api[name](observe('', parent)), token);
  expect(log.join(','), trace.slice(0, cut || trace.length).join(','));
  expect(result, cut ? 'stopped' : reverse ? (alias ? 19 : 23) : 15);
  return trace.length;
}

export function check(api, rows) {
  const actual = [], words = [0, 1, 17, max - 1, max];
  for (const x of words) {
    actual.push(call(() => api.plus(x)));
    for (const y of words) {
      actual.push(api.choose({x,y},true),api.choose({x,y},false));
      const p = {a:{x,y},b:{x:y,y:(x+1)>>>0}};
      actual.push(call(() => api.nested(p)),call(() => api.from_right(p)));
    }
  }
  expect(actual.join('\n'),rows.trim());
  let invalid = 0, histories = 0, cuts = 0;
  for (const bad of [null,{},[],{x:0},{x:-1,y:4},{x:0,y:2**32},Object.create({x:1,y:2})]) {
    expect(call(() => api.choose(bad,true)),'invalid');
    expect(call(() => api.nested({a:bad,b:{x:1,y:2}})),'invalid');
    expect(call(() => api.from_right({a:{x:1,y:2},b:bad})),'invalid');
    invalid += 3;
  }
  for (const b of [true,false]) {
    for (const trace of [
      cut => choiceHistory(api,b,cut),
      cut => nestedHistory(api,'nested',b,cut),
      cut => nestedHistory(api,'from_right',b,cut),
    ]) {
      const length=trace(0);
      histories++;
      for(let cut=1;cut<=length;cut++) { trace(cut); cuts++; }
    }
  }
  return {valid:actual.length,invalid,histories,cuts};
}
