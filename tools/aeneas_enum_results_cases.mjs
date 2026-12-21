// Exercise two distinct conversions with overlapping discriminants.
// The original Rust fixture determines both constructor selection and panic order.
export const names = ['classify', 'remapped'];

function raises(call, type, message) {
  try { call(); } catch (error) {
    if (error.constructor === type && error.message === message) return;
    throw error;
  }
  throw Error('expected ' + message);
}

export function check(api, native) {
  if (Object.keys(api).sort().join() !== names.join()) throw Error('unexpected enum Result exports');
  const seen = new Set();
  let panics = 0, invalid = 0;
  for (const row of native.trim().split('\n')) {
    const [name, code, expected] = JSON.parse(row);
    const key = name + '/' + code;
    if (!names.includes(name) || seen.has(key)) throw Error('unexpected conversion row ' + key);
    seen.add(key);
    if (expected === 'panic') {
      if (key !== 'remapped/99') throw Error('unexpected panic ' + key);
      raises(() => api[name](code), Error, 'Rust panic');
      panics++;
    } else if (!Number.isInteger(expected) || !Object.is(api[name](code), expected)) {
      throw Error('enum Result mismatch ' + key);
    }
  }
  for (const name of names) {
    for (const code of [0, 1, 7, 8, 9, 98, 99, 100, 2147483648, 0xfffffffe, 0xffffffff]) {
      if (!seen.has(name + '/' + code)) throw Error('missing conversion ' + code);
    }
    for (const bad of [-1, 2 ** 32, 1.5, NaN, Infinity, undefined, null, '8', 8n, true, {}]) {
      raises(() => api[name](bad), RangeError, 'Expected a Rust u32');
      invalid++;
    }
  }
  if (api.classify(-0) !== 200 || api.remapped(-0) !== 100 ||
      api.classify(8) !== 100 || api.remapped(8) !== 200 ||
      api.classify(99) !== 17 || api.remapped(100) !== 17 ||
      seen.size !== 22 || panics !== 1 || invalid !== 22) throw Error('wrong conversion history');
  return {valid: seen.size, panics, invalid};
}
