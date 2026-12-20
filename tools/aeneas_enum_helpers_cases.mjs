// Keep the unchanged enum and its discriminants private. Compare each
// public result with the independent native invocation, including panics.
export const names = ['register', 'respond', 'respond_remapped', 'respond_checked'];

function raises(call, type, message) {
  try { call(); } catch (error) {
    if (error.constructor === type && error.message === message) return;
    throw error;
  }
  throw Error('expected ' + message);
}

export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('unexpected enum exports');
  const rows = native.trim().split('\n').map(line => JSON.parse(line));
  const seen = new Set();
  let panics = 0, invalid = 0;
  for (const [name, args, expected] of rows) {
    const key = JSON.stringify([name, args]);
    if (!names.includes(name) || seen.has(key)) throw Error('unexpected enum row ' + key);
    seen.add(key);
    if (expected === 'panic') {
      raises(() => api[name](...args), Error, 'Rust panic');
      panics++;
    } else if (!Number.isInteger(expected) || !Object.is(api[name](...args), expected)) {
      throw Error('enum mismatch ' + key);
    }
  }
  // The addition overflows even when its result is discarded on the
  // Pause and Stop arms. An unrecognised tag exits before that addition.
  for (const code of [8, 2, 0xffffffff]) {
    raises(() => api.respond_checked(code, 0xffffffff), Error, 'Rust panic');
  }
  if (api.respond_checked(0, 0xffffffff) !== 17 || api.respond_checked(-0, 0xffffffff) !== 17 ||
      api.register(false) !== 8 || api.register(true) !== 0xffffffff) throw Error('wrong enum path');
  for (const x of [0, 1, undefined, null, 'false', 0n, {}, []]) {
    raises(() => api.register(x), TypeError, 'Expected a Rust bool');
    invalid++;
  }
  for (const x of [-1, 2 ** 32, 1.5, NaN, Infinity, undefined, null, '8', 8n, true, {}]) {
    for (const [name, args] of [['respond', [x]], ['respond_remapped', [x]],
      ['respond_checked', [x, 1]], ['respond_checked', [0, x]], ['respond_checked', [8, x]]]) {
      raises(() => api[name](...args), RangeError, 'Expected a Rust u32');
      invalid++;
    }
  }
  if (seen.size !== 56 || panics !== 3 || invalid !== 63) throw Error('incomplete numeric enum history');
  return {valid: rows.length, panics, invalid};
}
