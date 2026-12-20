// The wrapper evaluates both public arguments before constructing the product.
export const names = ['swapped_left', 'swapped_flag'];

function invalid(call, type) {
  try { call(); } catch (error) {
    if (error.constructor === (type === 'bool' ? TypeError : RangeError) &&
        error.message === 'Expected a Rust ' + type) return;
    throw error;
  }
  throw Error('unchecked projection argument');
}

export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('unexpected projection exports');
  const rows = native.trim().split('\n').map(line => JSON.parse(line));
  const seen = new Set();
  for (const [name, a, b, result] of rows) {
    const key = JSON.stringify([name, a, b]);
    if (!names.includes(name) || seen.has(key) || !Object.is(api[name](a, b), result))
      throw Error('projection differs from native Rust ' + key);
    seen.add(key);
  }
  let malformed = 0;
  for (const name of names) {
    const word = name === 'swapped_left';
    const type = word ? 'u32' : 'bool';
    const valid = word ? 1 : true;
    const wrong = word ? [-1, 4294967296, NaN, Infinity, 0.5, '1', 1n, true, undefined, null, {}]
      : [0, 1, 'true', 1n, undefined, null, {}];
    for (const value of wrong) {
      invalid(() => api[name](value, valid), type);
      invalid(() => api[name](valid, value), type);
      malformed += 2;
    }
  }
  for (const [a, b] of [[-0, 0], [0, -0]])
    if (!Object.is(api.swapped_left(a, b), b)) throw Error('projection changed zero');
  if (rows.length !== 29 || malformed !== 36) throw Error('incomplete projection replay');
  return {valid: rows.length, malformed, signedZero: 2};
}
