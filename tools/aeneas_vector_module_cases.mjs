export const names = ['lookup', 'at', 'shared', 'drop_item', 'transfer', 'put', 'bit', 'nested', 'take', 'source'];
const max = 0xffffffff;
function same(actual, expected) {
  if (!Object.is(actual, expected)) throw new Error('vector observation ' + actual + ' vs ' + expected);
}
function equal(actual, expected) {
  same(JSON.stringify(actual), JSON.stringify(expected));
}
function rejects(call, type, message) {
  try { call(); } catch (error) {
    same(error.constructor, type);
    same(error.message, message);
    return;
  }
  throw new Error('expected ' + message);
}

// Inject the very same object at each observable operation. No subsequent
// reads may occur, and writes completed before the exception must survive.
function history(order, run) {
  for (let stop = 0; stop <= order.length; ++stop) {
    const log = [], token = {};
    const see = key => {
      log.push(key);
      if (log.length === stop) throw token;
    };
    let threw = false;
    try { run(see); } catch (e) {
      same(e, token);
      threw = true;
    }
    same(threw, stop !== 0);
    equal(log, stop ? order.slice(0, stop) : order);
  }
  return order.length;
}

function exercise(api) {
  let cuts = 0, histories = 0;
  function trace(keys, run) {
    cuts += history(keys.split(' '), run);
    ++histories;
  }
  for (const name of ['lookup', 'at']) {
    trace('length 0 length length 4294967295', see => {
      let n = 0;
      const v = new Proxy([4], {get(target, k) {
        see(k);
        if (k === 'length' && ++n === 3) return max + 1;
        return k === String(max) ? 19 : target[k];
      }});
      same(api[name](v, max), 19);
    });
    trace('length 0 length length', see => {
      let n = 0;
      const v = new Proxy([4], {get(target, k) {
        see(k);
        return k === 'length' && ++n === 3 ? 0 : target[k];
      }});
      // A throw from the proxy must not be confused with a Rust panic.
      try { api[name](v, 0); } catch (e) {
        if (e?.constructor === Error && e.message === 'Rust panic') return;
        throw e;
      }
      throw new Error('expected bounds failure');
    });
  }
  trace('length 0 a.length a.0 a.length length length 0 b.length b.0', see => {
    let reads = 0;
    const row = (label, word) => new Proxy([word], {get(target, k) {
      see(label + '.' + k);
      return target[k];
    }});
    const v = new Proxy([row('a', 5)], {get(target, k) {
      see(k);
      return k === '0' && ++reads === 2 ? row('b', 7) : target[k];
    }});
    same(api.nested(v), 7);
  });
  for (const name of ['drop_item', 'take']) {
    trace('length 0 length 1 length length splice write after', see => {
      const original = [3, 8];
      let changed = false;
      const v = new Proxy(original, {get(target, k) {
        see(k);
        if (k !== 'splice') return target[k];
        return function(i, count) {
          same(this, v);
          same(i, 0);
          same(count, 1);
          see('write');
          const result = target.splice(i, count);
          changed = true;
          see('after');
          return result;
        };
      }});
      try { same(api[name](v), 3); }
      finally { equal(original, changed ? [8] : [3, 8]); }
    });
  }
  trace('length 0 length push reenter after', see => {
    const original = [true];
    let changed = false;
    const v = new Proxy(original, {get(target, k) {
      see(k);
      if (k !== 'push') return target[k];
      return function(bit) {
        same(this, v);
        see('reenter');
        same(api.bit(target), true);
        target.push(bit);
        changed = true;
        see('after');
      };
    }});
    try { same(api.put(v, false), undefined); }
    finally { equal(original, changed ? [true, false] : [true]); }
  });
  return {histories, cuts};
}

export function check(api, rows) {
  equal(Object.keys(api).sort(), [...names].sort());
  const expected = rows.trim().split('\n').map(line => JSON.parse(line));
  same(expected.length, 4);
  let valid = 0;
  for (const [i, [x, y]] of [[0, max], [17, 9], [max, 0], [1, 1]].entries()) {
    const v = [x, y], b = [x < y], u = [y, x], t = [x, y];
    same(api.put(b, y < x), undefined);
    const moved = api.transfer(u);
    same(moved, u);
    const fresh = api.source(x, y);
    same(fresh === api.source(x, y), false);
    const actual = [api.lookup([x, y], 1), api.at([x, y], 0), api.shared([y]),
      api.drop_item(v), v, moved, b, api.bit(b), api.nested([[y, x]]), api.take(t), fresh];
    equal(actual, expected[i]);
    equal(t, [y]);
    valid += names.length;
  }
  const malformed = [
    ['lookup', null, -1], ['lookup', [0, -1], 0], ['at', [max + 1], 0],
    ['at', new Uint32Array([1]), 0], ['shared', Array(1)], ['transfer', [1n]],
    ['drop_item', [0, NaN]], ['put', [1], false], ['bit', [0]],
    ['nested', [2]], ['nested', [[1], [null]]], ['take', [0, 1.5]],
  ];
  for (const [name, ...args] of malformed)
    rejects(() => api[name](...args), TypeError, 'Invalid Rust value');
  const b = [false];
  rejects(() => api.put(b, 0), TypeError, 'Expected a Rust bool');
  equal(b, [false]);
  const selectors = [['lookup', [1], 1n], ['at', [2], max + 1], ['source', 1, -1], ['source', 0.5, 2]];
  for (const [name, ...args] of selectors)
    rejects(() => api[name](...args), RangeError, 'Expected a Rust u32');
  const failures = [['lookup', [], 0], ['at', [1], max], ['shared', []], ['take', []],
    ['drop_item', []], ['bit', []], ['nested', []], ['nested', [[]]]];
  for (const [name, ...args] of failures) rejects(() => api[name](...args), Error, 'Rust panic');
  return {valid, invalid: malformed.length + selectors.length + 1, panics: failures.length, ...exercise(api)};
}

// Legacy returns an invalid value if an accessor changes type after entry.
// The shared routes reject it on the second access, even after a splice.
export function lateInvalid(api, legacy) {
  for (const name of ['shared', 'bit', 'take']) {
    let reads = 0;
    const v = [name === 'bit' ? false : 3];
    Object.defineProperty(v, 0, {configurable: true, get() {
      return ++reads === 1 ? (name === 'bit' ? false : 3) : null;
    }});
    if (legacy) same(api[name](v), null);
    else rejects(() => api[name](v), TypeError, 'Invalid Rust value');
    same(reads, 2);
    same(v.length, name === 'take' ? 0 : 1);
  }
}
