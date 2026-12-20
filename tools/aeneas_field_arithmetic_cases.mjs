export const names = ['difference', 'plus', 'across', 'offset', 'sum'];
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

// A guard reads each u32 three times. A later projection can observe a new
// value, reenter another exported function or stop at that exact access.
function history(api, name, alias, cut) {
  const log = [], token = {};
  const mark = entry => {
    log.push(entry);
    if (log.length === cut) throw token;
  };
  const pair = name === 'across';
  const guard = id => ['own:x', 'x', 'x', 'x', 'own:y', 'y', 'y', 'y'].map(k => id + k);
  const second = alias ? 'a' : 'b';
  const expected = [...guard('a'), ...(pair ? guard(second) : []),
    ...(pair ? ['ax', second + 'x'] : name === 'offset' ? ['ay'] : ['ax', 'ay'])];
  const a = {x: 17, y: 11}, b = {x: 13, y: 19};
  function observe(id, target) {
    const proxy = new Proxy(target, {
      getOwnPropertyDescriptor(t, key) {
        mark(id + 'own:' + key);
        return Reflect.getOwnPropertyDescriptor(t, key);
      },
      get(t, key, receiver) {
        expect(proxy, receiver);
        mark(id + key);
        const value = Reflect.get(t, key, receiver);
        if (log.length === (pair ? 17 : 9) && key === 'x') {
          const updated = api.plus(3);
          if (pair) (alias ? a : b).x = updated;
          else a.y = updated;
        }
        return value;
      }
    });
    return proxy;
  }
  const left = observe('a', a);
  const right = alias ? left : observe('b', b);
  const result = call(() => pair ? api.across(left, right)
    : name === 'offset' ? api.offset(left, 3) : api[name](left), token);
  expect(log.join(','), expected.slice(0, cut || expected.length).join(','));
  expect(result, cut ? 'stopped' : {sum: 21, difference: 13, across: 13, offset: 14}[name]);
  return expected.length;
}

export function check(api, rows) {
  const actual = [], add = fn => actual.push(call(fn));
  for (const x of [0, 1, 17, max - 1, max]) {
    add(() => api.plus(x));
    for (const y of [0, 1, 17, max - 1, max]) {
      add(() => api.difference({x, y}));
      add(() => api.across({x, y}, {x: y, y: x}));
      add(() => api.offset({x, y}, x));
      add(() => api.sum({x, y}));
    }
  }
  expect(actual.join('\n'), rows.trim());
  let invalid = 0, histories = 0, cuts = 0;
  for (const name of ['difference', 'across', 'offset', 'sum']) {
    for (const value of [null, 0, [], {}, Object.create({x: 1, y: 2}),
                         {x: -1, y: 1}, {x: 1, y: 2 ** 32}, {x: 1, y: 1n}]) {
      expect(call(() => api[name](value, 0)), 'invalid');
      invalid++;
    }
    for (const alias of name === 'across' ? [false, true] : [false]) {
      const length = history(api, name, alias, 0);
      histories++;
      for (let cut = 1; cut <= length; ++cut) {
        history(api, name, alias, cut);
        cuts++;
      }
    }
  }
  expect(call(() => api.offset({x: 2, y: 3}, -1)), 'range');
  expect(call(() => api.across({x: 1, y: 2}, {})), 'invalid');
  return {valid: actual.length, invalid: invalid + 2, histories, cuts};
}

// Document this intentional difference separately from the Rust-value rows.
export function lateInvalid(api, legacy) {
  for (const [value, previous] of [[null, 1], [-1, 0], [2 ** 32, 'panic']]) {
    let reads = 0;
    const argument = {get x() { return ++reads <= 3 ? 7 : value; }, y: 1};
    expect(call(() => api.sum(argument)), legacy ? previous : 'invalid');
    expect(reads, 4);
  }
}
