// The public result preserves field order and allocation identity. Both signed inputs reject negative zero.
export const names = ['make_pair'];
export const expected = {valid: 49, invalid: 24, negativeZeroRefusals: 2};

function same(actual, want) {
  if (!Object.is(actual, want)) throw Error('signed pair mismatch ' + actual + ' / ' + want);
}

function record(row, left, right) {
  same(Object.getPrototypeOf(row), Object.prototype);
  same(Reflect.ownKeys(row).join(), 'left,right');
  same(row.left, left);
  same(row.right, right);
}

export function check(api, native) {
  same(Object.keys(api).join(), names.join());
  const rows = native.trimEnd().split('\n').map(line => JSON.parse(line));
  same(rows.length, expected.valid);
  for (const [x, y, left, right] of rows) {
    const a = api.make_pair(x, y);
    record(a, left, right);
    a.left = a.right = 9;
    const b = api.make_pair(x, y);
    same(a === b, false);
    record(b, left, right);
  }
  let invalid = 0, negativeZeroRefusals = 0;
  for (const bad of [-0, -2147483649, 2147483648, NaN, Infinity, 1.25, true, '0', 0n, null, undefined, [], {}]) {
    for (const args of [[bad, 0], [0, bad]]) {
      try { api.make_pair(...args); } catch (e) {
        if (e.constructor !== RangeError || e.message !== 'Expected a Rust i32') throw e;
        if (Object.is(bad, -0)) negativeZeroRefusals++;
        else invalid++;
        continue;
      }
      throw Error('invalid signed pair argument accepted');
    }
  }
  return {valid: rows.length, invalid, negativeZeroRefusals};
}
