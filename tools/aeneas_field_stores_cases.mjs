export const names = ['exchange', 'plus', 'put', 'flip', 'copy_tag', 'reverse', 'reload'];

function expect(a, b) {
  if (!Object.is(a, b)) throw Error('store ' + String(a) + ' / ' + String(b));
}

function invoke(fn, token) {
  try { return fn(); } catch (e) {
    if (token && e === token) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    if (e.constructor === RangeError && e.message === 'Expected a Rust u32') return 'range';
    throw e;
  }
}

function nativeRows(api) {
  const actual = [];
  const values = [0, 1, 63, 0xffffffff];
  for (const x of values) {
    actual.push(invoke(() => api.plus(x)));
    for (const y of values) {
      const p = {x, y};
      for (const name of ['exchange', 'reverse', 'put']) {
        expect(name === 'put' ? api.put(p, y) : api[name](p), undefined);
        actual.push([p.x, p.y]);
      }
      const input = {x, y};
      actual.push(api.reload(input, y));
      expect(input.x, y);
      expect(input.y, y);
      for (const active of [true, false]) {
        const a = {tag: x, active}, b = {tag: y, active};
        expect(api.flip(a), undefined);
        actual.push([a.tag, a.active]);
        expect(api.copy_tag(a, b), undefined);
        actual.push([a.tag, a.active, b.tag, b.active]);
      }
    }
  }
  return actual;
}

// Both swap orders reconstruct the same Aeneas value. Check each store
// and its surviving prefix against the actual Rust order, including a
// setter that commits a write and then throws the original exception.
function history(api, name, alias, cut) {
  const a = {x: 3, y: 7, tag: 5, active: false}, b = {tag: 23, active: true};
  const token = {}, log = [];
  const destination = 'd', source = alias ? destination : 's';
  const guard = id => ['?tag', 'tag', 'tag', 'tag', '?active', 'active'].map(k => id + k);
  const pixel = ['d?x', 'dx', 'dx', 'dx', 'd?y', 'dy', 'dy', 'dy'];
  const schedule = {
    exchange: [...pixel, 'dx', 'dy', 'd=x:7', 'd=y:3'],
    reverse: [...pixel, 'dy', 'dx', 'd=y:3', 'd=x:7'],
    put: [...pixel, 'd=x:41'],
    reload: [...pixel, 'd=x:41', 'dx'],
    flip: [...guard(destination), 'dactive', 'd=active:true'],
    copy_tag: [...guard(destination), ...guard(source), source + 'tag', 'd=tag:29'],
  }[name];
  const expected = schedule.slice(0, cut || schedule.length);
  const state = {...a};
  const record = key => {
    log.push(key);
    if (log.length === cut) throw token;
  };
  function observe(id, target) {
    const proxy = new Proxy(target, {
      getOwnPropertyDescriptor(t, key) {
        record(id + '?' + key);
        return Reflect.getOwnPropertyDescriptor(t, key);
      },
      get(t, key, receiver) {
        expect(receiver, proxy);
        record(id + key);
        if (name === 'copy_tag' && log.length === 13) return api.plus(28);
        if (name === 'reload' && log.length === 10) return api.plus(t[key]);
        return t[key];
      },
      set(t, key, value, receiver) {
        expect(receiver, proxy);
        t[key] = value;
        record(id + '=' + key + ':' + value);
        return true;
      }
    });
    return proxy;
  }
  const left = observe(destination, a), right = alias ? left : observe(source, b);
  const result = invoke(() => name === 'copy_tag' ? api.copy_tag(left, right)
    : name === 'put' || name === 'reload' ? api[name](left, 41) : api[name](left), token);
  expect(result, cut ? 'stopped' : name === 'reload' ? 42 : undefined);
  expect(log.join(','), expected.join(','));
  for (const entry of expected) {
    if (!entry.startsWith('d=')) continue;
    const [field, value] = entry.slice(2).split(':');
    state[field] = JSON.parse(value);
  }
  expect(JSON.stringify(a), JSON.stringify(state));
  expect(b.tag, 23);
  return schedule.length;
}

export function check(api, rows) {
  const actual = nativeRows(api);
  expect(actual.join('\n'), rows.trim());
  let histories = 0, cuts = 0, invalid = 0;
  for (const name of ['exchange', 'reverse', 'put', 'flip', 'copy_tag', 'reload']) {
    for (const value of [null, [], {}, {x: 3}, {x: 3, y: -1}, {tag: 3, active: 1}]) {
      expect(invoke(() => api[name](value, 0)), 'invalid');
      invalid++;
    }
    for (const alias of name === 'copy_tag' ? [false, true] : [false]) {
      const length = history(api, name, alias, 0);
      histories++;
      for (let cut = 1; cut <= length; ++cut) {
        history(api, name, alias, cut);
        cuts++;
      }
    }
  }
  const p = {x: 3, y: 7}, dst = {tag: 3, active: false};
  expect(invoke(() => api.put(p, -1)), 'range');
  expect(invoke(() => api.reload(p, -1)), 'range');
  expect(p.x, 3);
  expect(invoke(() => api.copy_tag(dst, {})), 'invalid');
  expect(dst.tag, 3);
  return {valid: actual.length, invalid: invalid + 3, histories, cuts};
}

export function lateInvalid(api, legacy) {
  for (const value of [null, -1, 2 ** 32]) {
    let reads = 0;
    const dst = {tag: 17, active: false};
    const src = {get tag() { return ++reads <= 3 ? 7 : value; }, active: true};
    expect(invoke(() => api.copy_tag(dst, src)), legacy ? undefined : 'range');
    expect(dst.tag, legacy ? value : 17);
    expect(reads, 4);
  }
}

// A by-value pass-through, fresh construction and an unused receiver never write back.
// Check every short prefix, including the late reads that build the new row.
export function byValue(api, name) {
  const keys = ['?x','x','x','x','?y','y','y','y'];
  if (name === 'fresh') keys.push('y','x');
  else if (name !== 'identity') expect(name, 'ignore');
  for (let cut = 0; cut <= keys.length; cut++) {
    const log = [], token = {}, data = {x: 3, y: 7};
    function observe(key) {
      log.push(key);
      if (log.length === cut) throw token;
    }
    const value = new Proxy(data, {
      getOwnPropertyDescriptor(o, k) { observe('?' + k); return Reflect.getOwnPropertyDescriptor(o, k); },
      get(o, k) { observe(k); return o[k] + log.length; },
      set() { throw Error('unexpected write through a by-value return'); },
    });
    const actual = invoke(() => name === 'ignore' ? api.ignore(value, 42) : api[name](value), token);
    expect(log.join(','), keys.slice(0, cut || keys.length).join(','));
    if (cut) expect(actual, 'stopped');
    else if (name === 'fresh') {
      expect(actual === value, false);
      expect(actual.x, 16);
      expect(actual.y, 13);
    } else if (name === 'identity') expect(actual, value);
    else expect(actual, 42);
    expect(data.x, 3);
    expect(data.y, 7);
  }
  expect(invoke(() => api[name]({x: 1}, 1)), 'invalid');
  if (name === 'ignore') expect(invoke(() => api.ignore({x: 1, y: 2}, -1)), 'range');
  return keys.length;
}
