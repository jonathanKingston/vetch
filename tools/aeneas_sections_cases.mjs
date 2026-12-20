export const names = ['flip', 'one', 'put', 'difference'];

function equal(a, b) {
  if (!Object.is(a, b)) throw Error('section ' + String(a) + ' / ' + String(b));
}

function invoke(call, token) {
  try { return call(); } catch (e) {
    if (token && e === token) return 'stop';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    throw e;
  }
}

function history(api, name, alias, cut) {
  const left = {tag: 30, active: false}, right = {tag: 3, active: true};
  const id = alias ? 'a' : 'b';
  const guard = x => ['?tag', 'tag', 'tag', 'tag', '?active', 'active'].map(k => x + k);
  const arithmetic = name === 'one' || name === 'difference';
  const seq = arithmetic
    ? [...guard('a'), ...guard(id), 'atag', ...guard(id), id + '=tag', id + 'tag']
    : name === 'flip' ? [...guard('a'), 'aactive', 'a=active'] : [...guard('a'), 'a=tag'];
  const events = [], token = {};
  function observe(value) {
    events.push(value);
    if (events.length === cut) throw token;
  }
  function wrap(label, target) {
    const proxy = new Proxy(target, {
      getOwnPropertyDescriptor(t, k) {
        observe(label + '?' + k);
        return Reflect.getOwnPropertyDescriptor(t, k);
      },
      get(t, k, r) {
        equal(r, proxy);
        const value = t[k];
        observe(label + k);
        // Reenter the other section only on the first post-guard read.
        // Capture the left word before changing the right one, even on alias.
        if (arithmetic && events.length === 13) equal(api.put(b, 23), undefined);
        return value;
      },
      set(t, k, v, r) {
        equal(r, proxy);
        t[k] = v;
        observe(label + '=' + k);
        return true;
      }
    });
    return proxy;
  }
  const a = wrap('a', left), b = alias ? a : wrap('b', right);
  const result = invoke(() => arithmetic ? api[name](a, b)
    : name === 'put' ? api.put(a, 23) : api.flip(a), token);
  const expected = seq.slice(0, cut || seq.length);
  equal(events.join(','), expected.join(','));
  equal(result, cut ? 'stop' : name === 'one' ? 53 : name === 'difference' ? 7 : undefined);
  equal(left.tag, expected.includes('a=tag') ? 23 : 30);
  equal(right.tag, expected.includes('b=tag') ? 23 : 3);
  equal(left.active, expected.includes('a=active'));
  equal(right.active, true);
  return seq.length;
}

export function check(api, rows) {
  const actual = [], values = [0, 1, 31, 0xffffffff];
  for (const a of values) {
    for (const b of values) {
      const x = {tag: a, active: false}, y = {tag: b, active: false};
      equal(api.flip(x), undefined);
      actual.push([x.tag, x.active], invoke(() => api.one(x, y)), invoke(() => api.difference(x, y)));
      equal(api.put(x, b), undefined);
      actual.push([x.tag, x.active]);
    }
  }
  equal(actual.join('\n'), rows.trim());
  let histories = 0, cuts = 0, invalid = 0;
  for (const name of names) {
    const binary = name === 'one' || name === 'difference';
    for (const bad of [null, [], {}, {tag: -1, active: true}, {tag: 1, active: 1}]) {
      const x = {tag: 0, active: true};
      equal(invoke(() => api[name](bad, binary ? x : 0)), 'invalid');
      invalid++;
      if (binary) {
        equal(invoke(() => api[name](x, bad)), 'invalid');
        invalid++;
      }
    }
    for (const alias of binary ? [false, true] : [false]) {
      const length = history(api, name, alias, 0);
      histories++;
      for (let i = 1; i <= length; i++) history(api, name, alias, i);
      cuts += length;
    }
  }
  return {valid: actual.length, invalid, histories, cuts};
}
