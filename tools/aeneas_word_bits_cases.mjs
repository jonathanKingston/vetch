// One deterministic input stream for native Rust, Node and Chromium.
const checkedShifts = {
  shl_u32: ['u32', 'u32'], shr_u32: ['u32', 'u32'],
  shl_i32: ['i32', 'u32'], shr_i32: ['i32', 'u32'],
  shr_by_i32: ['u32', 'i32'],
};
const checkedNames = ['u32', 'i32'].flatMap(ty =>
  ['and', 'or', 'xor', 'not'].map(op => op + '_' + ty)).concat(Object.keys(checkedShifts),
    ['mul_u32', 'div_u32', 'rem_u32', 'low_byte', 'pack', 'even']);
const wrappingNames = ['u32', 'i32'].flatMap(ty =>
  ['add', 'sub', 'mul', 'shl', 'shr'].map(op => 'wrapping_' + op + '_' + ty));
const wrappingShifts = Object.fromEntries(wrappingNames.filter(n => n.startsWith('wrapping_sh'))
  .map(n => [n, [n.slice(-3), 'u32']]));

function wordCases(names, shifts, checkedCounts) {
  function types(name) {
    if (name === 'low_byte' || name === 'even') return ['u32'];
    if (name === 'pack') return ['u32', 'u32'];
    if (name === 'checked_twice') return ['i32', 'i32'];
    if (name === 'sneg' || name === 'explicit_if') return ['i32'];
    return shifts[name] ?? Array(name.startsWith('not_') ? 1 : 2).fill(name.slice(-3));
  }

  function samples(includeNegativeZero = false) {
    const rows = [];
    for (const name of names) {
      const words = [0, -0, 1, 2, 0x55555555, 0xaaaaaaaa, 0x7fffffff,
        0x80000000, 0x80000001, 0xfffffffe, 0xffffffff];
      // Rust's integer input stream cannot distinguish -0. The i32 ABI
      // rejects it while u32 accepts it, so retain all such pairs separately.
      const counts = [0, -0, 1, 2, 15, 30, 31, 32, 33, 63, 64, 0x7fffffff, 0x80000000, 0xffffffff];
      const as = (list, ty) => ty === 'u32' ? list :
        list.map(n => Object.is(n, -0) ? (includeNegativeZero ? n : 0x60000001) : n | 0);
      const [value, count] = types(name);
      for (const a of as(words, value)) {
        if (!count) rows.push([name, a]);
        else for (const b of as(shifts[name] ? counts : words, count)) rows.push([name, a, b]);
      }
    }
    if (names.includes('mul_u32')) {
      // Exactly u32::MAX, the first failing product, quotient and remainder
      // near the limit, and both halves of a packed word.
      rows.push(['mul_u32', 65535, 65537], ['mul_u32', 65536, 65536],
        ['div_u32', 0xffffffff, 65536], ['rem_u32', 0xffffffff, 65536],
        ['pack', 0x12345678, 0xabcdef01]);
    }
    if (names.includes('checked_mul_u32')) {
      rows.push(['checked_mul_u32', 65535, 65537], ['checked_mul_u32', 65536, 65536],
        ['checked_mul_i32', 46340, 46340], ['checked_mul_i32', 46341, 46341]);
    }
    if (names.includes('checked_twice')) {
      // Overflow in the first operation, only in the second, and two successes.
      rows.push(['checked_twice', 2147483647, 1], ['checked_twice', 50000, 1],
        ['checked_twice', 2, 3], ['checked_twice', -2, 3]);
    }
    return rows;
  }

  function check(api, native) {
    const rows = samples();
    const results = native.trim().split('\n');
    if (results.length !== rows.length || !results.every(r => /^(?:-?\d+|panic|true|false)$/.test(r)))
      throw Error('incomplete native word inventory');
    let panics = 0, negativeResults = 0;
    for (const [i, [name, ...args]] of rows.entries()) {
      const badCount = checkedCounts && Boolean(shifts[name]) && (args[1] < 0 || args[1] >= 32);
      const overflow = name === 'mul_u32' && BigInt(args[0]) * BigInt(args[1]) > 0xffffffffn;
      const zero = (name === 'div_u32' || name === 'rem_u32') && args[1] === 0;
      const negation = (name === 'sneg' || name === 'neg_shift') && args[0] === -2147483648;
      const failed = badCount || overflow || zero || negation || (name === 'explicit_if' && args[0] === 0);
      if ((results[i] === 'panic') !== failed) throw Error('unexpected native result ' + i);
      if (failed) {
        try { api[name](...args); } catch (e) {
          if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
          panics++;
          continue;
        }
        throw Error('missed checked failure ' + i);
      }
      const bool = results[i] === 'true' || results[i] === 'false';
      if (bool !== (name === 'even' || name === 'checked_neg_i32' || name === 'checked_sub_i32')) throw Error('wrong native result type ' + i);
      const expected = bool ? results[i] === 'true' : Number(results[i]);
      // The integer oracle cannot encode the sign of a JS zero. The
      // established u32 ABI preserves a negative zero dividend, and
      // products have the sign of the operands' exclusive-or.
      const leftNegative = Object.is(args[0], -0);
      const negative = name === 'mul_u32' ? leftNegative !== Object.is(args[1], -0)
        : (name === 'div_u32' || name === 'rem_u32' ||
           name === 'checked_div_u32' || name === 'checked_rem_u32') && args[1] !== 0 && leftNegative;
      const actual = api[name](...args);
      if (actual !== expected) throw Error('native word mismatch ' + i);
      if (!Object.is(actual, negative ? -0 : expected)) throw Error('word result sign mismatch ' + i);
      if (negative) negativeResults++;
    }
    let invalid = 0;
    for (const name of names) {
      const signature = types(name);
      const args = signature.map(() => 0);
      const opaque = {valueOf() { throw Error('coercion'); }};
      for (const [i, ty] of signature.entries()) {
        const range = ty === 'u32' ? [-1, 4294967296] : [-2147483649, 2147483648];
        for (const value of [...range, NaN, Infinity, 0.5, 1n, '0', true, undefined, null, opaque]) {
          const input = args.slice();
          input[i] = value;
          try { api[name](...input); } catch (e) {
            if (!(e instanceof RangeError) || e.message !== 'Expected a Rust ' + ty) throw e;
            invalid++;
            continue;
          }
          throw Error('missing boundary refusal ' + name);
        }
      }
    }
    let signedZero = 0;
    for (const [name, ...args] of samples(true)) {
      if (!types(name).some((ty, i) => ty === 'i32' && Object.is(args[i], -0))) continue;
      try { api[name](...args); } catch (e) {
        if (!(e instanceof RangeError) || e.message !== 'Expected a Rust i32') throw e;
        signedZero++;
        continue;
      }
      throw Error('accepted signed negative zero ' + name);
    }
    return {valid: rows.length, panics, invalid, signedZero, negativeResults};
  }
  return {names, samples, check};
}

export const {names, samples, check} = wordCases(checkedNames, checkedShifts, true);
export const wrapping = wordCases(wrappingNames, wrappingShifts, false);

const methods = ['u32', 'i32'].flatMap(ty =>
  ['add', 'sub', 'mul', 'div', 'rem'].filter(op => ty !== 'i32' || op !== 'rem')
    .map(op => 'checked_' + op + '_' + ty));
export const checked = wordCases(methods, {}, false);
export const chain = wordCases(['checked_twice'], {}, false);
export const negation = wordCases(['sneg', 'neg_shift', 'explicit_if'], {neg_shift: ['i32', 'u32']}, true);
export const checkedNeg = wordCases(['checked_neg_i32'], {checked_neg_i32:['i32']}, false);
export const wrappingNeg = wordCases(['wrapping_neg_u32', 'wrapping_neg_i32'],
  {wrapping_neg_u32:['u32'], wrapping_neg_i32:['i32']}, false);

// The complete public surface of wrapping_checked.rs in source order.
// Preserve the signed remainder and its MIN / -1 fallback in this group.
const together = ['u32', 'i32'].flatMap(ty =>
  ['add', 'sub', 'mul', 'neg', 'shl', 'shr'].map(op => 'wrapping_' + op + '_' + ty))
  .concat(methods, 'checked_rem_i32', 'checked_neg_i32');
export const wordMethods = wordCases(together, {...wrappingShifts,
  wrapping_neg_u32: ['u32'], wrapping_neg_i32: ['i32'], checked_neg_i32: ['i32']}, false);
