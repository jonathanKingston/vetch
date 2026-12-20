export const names = ['lookup', 'plus', 'at', 'minus'];
const max = 0xffffffff;

function expect(x, y) {
  if (!Object.is(x, y)) throw Error('mixed export ' + String(x) + ' / ' + String(y));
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

// A second export reenters the module after validation. Its input aliases
// the outer vector. The final read must observe the subsequent write.
function nested(api, name) {
  const receiver = [3];
  let reads = 0;
  const proxy = new Proxy(receiver, {get(a, key) {
    if (key === 'length' && ++reads === 3) {
      const other = name === 'lookup' ? 'at' : 'lookup';
      a[0] = api.plus(api[other](receiver, 0));
    }
    return a[key];
  }});
  expect(api[name](proxy, 0), 4);
  expect(reads, 3);
  expect(api[name]([-0], -0), -0);
}

export function live(fn, mode, cut) {
  const log = [], token = {};
  const v = new Proxy([7], {get(a, key) {
    log.push(key);
    if (log.length === cut) throw token;
    if (log.length <= 3) return a[key];
    if (key === 'length') return mode === 'read' ? 2 ** 32 : max;
    return 32;
  }});
  const trace = ['length', '0', 'length'];
  if (mode !== 'invalid') trace.push('length');
  if (mode === 'read') trace.push(String(max));
  const result = call(() => fn(v, mode === 'invalid' ? 1n : max), token);
  expect(log.join(','), trace.slice(0, cut).join(','));
  expect(result, cut ? 'stopped' : mode === 'read' ? 32 : mode === 'invalid' ? 'range' : 'panic');
  return trace.length;
}

export function check(api, native) {
  let valid = 0, invalid = 0, histories = 0;
  const rows = native.trim().split('\n');
  function compare(run) {
    const row = rows[valid++];
    expect(call(run), row === 'panic' ? row : Number(row));
  }
  for (const v of [[], [4], [max, 0], [5, 8, 13]])
    for (const i of [0, 1, 2, max])
      for (const name of ['lookup', 'at']) compare(() => api[name](v, i));
  for (const n of [0, 1, 2, max - 1, max]) {
    compare(() => api.plus(n));
    compare(() => api.minus(n));
  }
  expect(rows.length, valid);
  for (const name of ['lookup', 'at']) {
    nested(api, name);
    histories++;
    for (const mode of ['read', 'shrink', 'invalid']) {
      const length = live(api[name], mode);
      histories++;
      for (let i = 1; i <= length; i++) {
        live(api[name], mode, i);
        histories++;
      }
    }
  }
  for (const v of [1n, null, -1, max + 1, 2.5, {valueOf() { throw Error('coerced'); }}]) {
    for (const name of ['lookup', 'at']) {
      expect(call(() => api[name]([null], v)), 'invalid');
      expect(call(() => api[name]([], v)), 'range');
      invalid += 2;
    }
    for (const name of ['plus', 'minus']) {
      expect(call(() => api[name](v)), 'range');
      invalid++;
    }
  }
  return {valid, invalid, histories};
}
