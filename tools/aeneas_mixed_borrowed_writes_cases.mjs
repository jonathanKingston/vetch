export const names = ['put', 'addr'];
export const expected = {valid: 42, invalid: 27, histories: 4, cuts: 42};

function same(a, b) {
  if (!Object.is(a, b)) throw Error('borrowed writes mismatch ' + String(a) + ' / ' + String(b));
}
function call(run, token) {
  try { return run(); } catch (e) {
    if (token && e === token) return 'stopped';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    if (e.constructor === TypeError && e.message === 'Expected a Rust bool') return 'bool';
    if (e.constructor === RangeError && e.message === 'Expected a Rust u32') return 'range';
    throw e;
  }
}

// Each prefix includes the operation that threw. A setter can commit
// before it throws, and an aliased input still observes both guards.
function history(api, mode, cut) {
  const token = {}, log = [], row = {tag: 5, active: false}, v = [false];
  const record = text => {
    log.push(text);
    if (log.length === cut) throw token;
  };
  let keys, run;
  if (mode === 'wide' || mode === 'push') {
    let lengths = 0;
    const p = new Proxy(v, {
      get(t, k) {
        record(k);
        if (k === 'push') {
          same(api.addr(row, {tag: 7, active: true}), undefined);
          same(row.tag, 7);
        }
        if (k === 'length' && ++lengths === 1 && mode === 'wide') return 2 ** 32;
        return t[k];
      },
      set(t, k, value) {
        t[k] = value;
        record(k + '=' + value);
        return true;
      },
    });
    keys = ['length', '0', 'length', 'push', 'length', '1=true', 'length=2'];
    run = () => api.put(p, true);
  } else {
    const observe = (id, item) => new Proxy(item, {
      getOwnPropertyDescriptor(t, k) {
        record(id + '?' + k);
        return Reflect.getOwnPropertyDescriptor(t, k);
      },
      get(t, k) {
        record(id + k);
        if (log.length === 13) {
          same(api.put(v, true), undefined);
          return -0;
        }
        return t[k];
      },
      set(t, k, value) {
        t[k] = value;
        record(id + '=' + k);
        return true;
      },
    });
    const alias = mode === 'alias', id = alias ? 'x' : 'y';
    const x = observe('x', row), y = alias ? x : observe('y', {tag: 9, active: true});
    const guard = name => ['?tag', 'tag', 'tag', 'tag', '?active', 'active'].map(k => name + k);
    keys = [...guard('x'), ...guard(id), id + 'tag', 'x=tag'];
    run = () => api.addr(x, y);
  }
  same(call(run, token), cut ? 'stopped' : undefined);
  same(log.join(), keys.slice(0, cut || keys.length).join());
  const copying = keys.length === 14;
  const pushed = copying ? !cut || cut > 13 : log.includes('1=true');
  same(v.join(), pushed ? 'false,true' : 'false');
  same(row.tag, copying ? (log.includes('x=tag') ? -0 : 5) : (!cut || cut > 4 ? 7 : 5));
  same(row.active, false);
  return keys.length;
}

export function check(api, native) {
  const rows = native.trim().split('\n').map(s => JSON.stringify(JSON.parse(s)));
  let valid = 0, invalid = 0, histories = 0, cuts = 0;
  for (const seed of [[], [false], [true], [false, true], [true, false]]) {
    for (const n of [false, true]) {
      const v = seed.slice();
      same(api.put(v, n), undefined);
      same(JSON.stringify(v), rows[valid++]);
    }
  }
  const tags = [0, 1, 63, 0xffffffff];
  for (const tag of tags) for (const active of [false, true]) for (const source of tags) {
    const x = {tag, active}, y = {tag: source, active: !active};
    same(api.addr(x, y), undefined);
    same(JSON.stringify([x.tag, x.active, y.tag, y.active]), rows[valid++]);
  }
  same(rows.length, valid);
  for (const bad of [null, [], {}, {tag: 0}, {tag: 1, active: 0}, {tag: -1, active: true},
    {tag: 2 ** 32, active: true}, Object.create({tag: 1, active: false})]) {
    const x = {tag: 12, active: false};
    same(call(() => api.addr(x, bad)), 'invalid');
    same(call(() => api.addr(bad, x)), 'invalid');
    same(x.tag, 12);
    invalid += 2;
  }
  for (const bad of [null, {}, true, [1], [null], [false, undefined]]) {
    same(call(() => api.put(bad, null)), 'invalid');
    invalid++;
  }
  for (const bad of [null, 0, 1, {}, new Boolean(true)]) {
    const v = [true];
    same(call(() => api.put(v, bad)), 'bool');
    same(v.join(), 'true');
    invalid++;
  }
  for (const mode of ['copy', 'alias', 'wide', 'push']) {
    const n = history(api, mode, 0);
    histories++;
    for (let cut = 1; cut <= n; cut++) {
      history(api, mode, cut);
      cuts++;
    }
  }
  return {valid, invalid, histories, cuts};
}

// The shared paths validate the final reread before it reaches the store.
export function lateInvalid(api, legacy) {
  for (const value of [null, -1, 2 ** 32]) {
    let reads = 0;
    const dst = {tag: 17, active: false};
    const src = {get tag() { return ++reads <= 3 ? 7 : value; }, active: true};
    same(call(() => api.addr(dst, src)), legacy ? undefined : 'range');
    same(dst.tag, legacy ? value : 17);
    same(reads, 4);
  }
}
