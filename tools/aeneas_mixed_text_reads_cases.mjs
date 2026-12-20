export const names = ['norm', 'bit'];
export const expected = {valid: 24, panics: 1, invalid: 18, histories: 3, cuts: 14};

function same(actual, value) {
  if (actual !== value) throw Error('mixed text and vector mismatch ' + actual + ' / ' + value);
}

function call(run, token) {
  try { return run(); } catch (e) {
    if (token && token === e) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    throw e;
  }
}

// Re-enter both exports at the bounds read. The selected array is
// still the same object, and the last index read observes the mutation.
function history(api, mode, cut) {
  const log = [], token = {};
  const proxy = new Proxy([false], {get(v, k) {
    log.push(k);
    if (log.length === cut) throw token;
    if (log.length === 4) {
      same(api.bit(v), false);
      v[0] = api.norm('\u0085x\u3000') === 'x';
      if (mode === 'shrink') v.length = 0;
      if (mode === 'wide') return 2 ** 32;
    }
    return v[k];
  }});
  const keys = ['length', '0', 'length', 'length'];
  if (mode !== 'shrink') keys.push('0');
  same(call(() => api.bit(proxy), token), cut ? 'stopped' : mode === 'shrink' ? 'panic' : true);
  same(log.join(), keys.slice(0, cut).join());
  return keys.length;
}

export function check(api, native) {
  const rows = native.trim().split('\n');
  same(rows.length, 24);
  const decoder = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
  let valid = 0, panics = 0, invalid = 0, histories = 0, cuts = 0;
  for (const line of rows.slice(0, 19)) {
    const [input, result] = JSON.parse(line).map(bytes => decoder.decode(Uint8Array.from(bytes)));
    same(api.norm(input), result);
    valid++;
  }
  for (const v of [[], [false], [true], [false, true], [true, false]]) {
    const actual = call(() => api.bit(v));
    if (actual === 'panic') panics++;
    same(String(actual), rows[valid++]);
  }
  const hostile = new Proxy({}, {get() { throw Error('unexpected coercion'); }});
  for (const value of [null, undefined, [], hostile, 1, false, new String('x'), '\ud800', '\udc00', 'x\ud800z']) {
    same(call(() => api.norm(value)), 'invalid');
    invalid++;
  }
  for (const value of [null, false, hostile, 'x', [1], [null], [true, undefined], [new Boolean(true)]]) {
    same(call(() => api.bit(value)), 'invalid');
    invalid++;
  }
  for (const mode of ['read', 'shrink', 'wide']) {
    const n = history(api, mode);
    histories++;
    for (let i = 1; i <= n; i++) {
      history(api, mode, i);
      cuts++;
    }
  }
  return {valid, panics, invalid, histories, cuts};
}
