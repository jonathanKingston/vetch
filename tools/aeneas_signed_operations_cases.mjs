// One input stream for the unchanged native driver, Node and Chromium.
export const names = ['add_i32', 'sub_i32', 'mul_i32', 'div_i32', 'neg_i32',
  'less_i32', 'at_most_i32', 'equal_i32', 'offset'];
const min = -2147483648, max = 2147483647;
const unary = name => name === 'offset' || name === 'neg_i32';

export function samples() {
  // For offset, subtraction can fail first or only the addition can fail.
  // Include both sides of the signed multiplication overflow threshold.
  const words = [min, min + 1, min + 3, min + 9, min + 10, -46341, -46340,
    -3, -2, -1, 0, 1, 2, 3, 46340, 46341, max - 1, max];
  return names.flatMap(name => words.flatMap(x => unary(name)
    ? [[name, x]] : words.map(y => [name, x, y])));
}

function expected(name, x, y) {
  // Exact products can exceed Number's safe integer range.
  const a = BigInt(x), b = BigInt(y ?? 0);
  const checked = n => n < min || n > max ? 'panic' : String(n);
  switch (name) {
    case 'add_i32': return checked(a + b);
    case 'sub_i32': return checked(a - b);
    case 'mul_i32': return checked(a * b);
    case 'div_i32': return b === 0n ? 'panic' : checked(a / b);
    case 'neg_i32': return checked(-a);
    case 'less_i32': return String(a < b);
    case 'at_most_i32': return String(a <= b);
    case 'equal_i32': return String(a === b);
    case 'offset': return checked(a - 3n) === 'panic' ? 'panic' : checked(a - 3n - 7n);
    default: throw Error('unknown operation ' + name);
  }
}

export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('signed exports');
  const rows = samples(), results = native.trim().split('\n');
  if (results.length !== rows.length) throw Error('incomplete native results');
  let panics = 0, invalid = 0, signedZero = 0;
  for (const [i, [name, ...args]] of rows.entries()) {
    const result = results[i];
    if (result !== expected(name, ...args)) throw Error('native mismatch ' + rows[i]);
    if (result === 'panic') {
      try { api[name](...args); }
      catch (e) {
        if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
        panics++;
        continue;
      }
      throw Error('missed signed panic ' + rows[i]);
    }
    if (!Object.is(api[name](...args), JSON.parse(result))) throw Error('signed mismatch ' + rows[i]);
  }
  for (const name of names) {
    const opaque = {valueOf() { throw Error('coercion'); }};
    const args = unary(name) ? [min] : [min, 0];
    for (let i = 0; i < args.length; i++) {
      for (const value of [-0, min - 1, max + 1, 0.5, NaN, Infinity, -Infinity, 1n, '0', true, null, undefined, opaque]) {
        const inputs = args.slice();
        inputs[i] = value;
        try { api[name](...inputs); }
        catch (e) {
          if (e.constructor !== RangeError || e.message !== 'Expected a Rust i32') throw e;
          if (Object.is(value, -0)) signedZero++;
          else invalid++;
          continue;
        }
        throw Error('invalid i32 at ' + name + ' argument ' + i);
      }
    }
  }
  return {valid: rows.length, panics, invalid, signedZero};
}

// Native integers have no negative zero. Exercise each JavaScript guard
// directly in addition to replaying the native observations.
const castNames = ['i32_to_u32', 'u32_to_i32'];
function castSamples() {
  const inputs = [[min, min + 1, -65536, -1, 0, 1, 65536, max - 1, max],
    [0, 1, 255, 65536, max - 1, max, max + 1, max + 2, 4294967294, 4294967295]];
  return inputs.flatMap((values, i) => values.map(n => [castNames[i], n]));
}
function checkCasts(api, native) {
  if (Object.keys(api).sort().join() !== castNames.join()) throw Error('cast exports');
  const rows = castSamples(), results = native.trim().split('\n');
  if (results.length !== rows.length) throw Error('incomplete native casts');
  for (const [i, [name, n]] of rows.entries()) {
    const value = name === 'i32_to_u32'
      ? (n < 0 ? n + 4294967296 : n)
      : (n > max ? n - 4294967296 : n);
    if (results[i] !== String(value) || !Object.is(api[name](n), value)) throw Error('cast mismatch ' + rows[i]);
  }
  let invalid = 0;
  for (const name of castNames) {
    const ty = name.slice(0, 3);
    const range = ty === 'i32' ? [min - 1, max + 1, -0] : [-1, 4294967296];
    const opaque = {valueOf() { throw Error('coercion'); }};
    for (const input of [...range, 0.5, NaN, Infinity, -Infinity, '0', 1n, true, null, undefined, opaque]) {
      try { api[name](input); }
      catch (e) {
        if (e.constructor !== RangeError || e.message !== 'Expected a Rust ' + ty) throw e;
        invalid++;
        continue;
      }
      throw Error('accepted invalid ' + ty);
    }
  }
  if (!Object.is(api.u32_to_i32(-0), 0)) throw Error('signed cast must produce positive zero');
  return {valid: rows.length, invalid, unsignedZero: 1};
}
export const casts = {names: castNames, samples: castSamples, check: checkCasts};
