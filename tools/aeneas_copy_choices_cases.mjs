// Both arms are public Rust inputs, including the unselected one.
export const names = ['pick_u32', 'pick_bool', 'pick_i32'];

function invalid(call, type) {
  try { call(); } catch (error) {
    if (error.constructor === (type === 'bool' ? TypeError : RangeError) &&
        error.message === 'Expected a Rust ' + type) return;
    throw error;
  }
  throw Error('invalid input reached choice');
}

export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('unexpected generic exports');
  const rows = native.trim().split('\n').map(line => JSON.parse(line));
  const seen = new Set();
  for (const [name, first, x, y, result] of rows) {
    const key = JSON.stringify([name, first, x, y]);
    if (!names.includes(name) || seen.has(key) || !Object.is(api[name](first, x, y), result))
      throw Error('generic choice mismatch ' + key);
    seen.add(key);
  }
  let malformed = 0, signedZero = 0;
  const wrongBool = [0, 1, 0n, 'true', null, undefined, {}];
  for (const name of names) {
    const type = name.slice(5);
    const fn = api[name], value = type === 'bool' ? false : 1;
    const bad = type === 'bool' ? wrongBool :
      [NaN, Infinity, 0.5, '1', 0n, true, null, undefined, {},
       ...(type === 'i32' ? [-2147483649, 2147483648] : [-1, 4294967296])];
    for (const arg of wrongBool) {
      invalid(() => fn(arg, null, null), 'bool');
      malformed++;
    }
    for (const flag of [false, true]) {
      for (const arg of bad) {
        invalid(() => fn(flag, arg, value), type);
        invalid(() => fn(flag, value, arg), type);
        malformed += 2;
      }
      if (type !== 'bool') {
        for (const [x, y] of [[-0, 0], [0, -0]]) {
          // Signed inputs reject -0 even in the unselected argument.
          if (type === 'i32') invalid(() => fn(flag, x, y), type);
          else if (!Object.is(fn(flag, x, y), flag ? x : y)) throw Error('choice changed zero');
          signedZero++;
        }
      }
    }
  }
  if (seen.size !== 108 || malformed !== 137 || signedZero !== 8) throw Error('incomplete choice replay');
  return {valid: seen.size, malformed, signedZero};
}
