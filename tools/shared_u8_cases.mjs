// Exercise the actual generated entry points in Node and Chromium.
export function checkBytes(reference, candidates) {
  const signatures = {
    id_u8: 1, widen_u8: 1, narrow_u32: 1, less_u8: 2, at_most_u8: 2,
    same_u8: 2, larger_u8: 2, add_u8: 2, sub_u8: 2, spread_u8: 3,
    mul_u8: 2, div_u8: 2, rem_u8: 2,
  };
  const keys = Object.keys(signatures).sort().join(',');
  for (const api of [reference, ...candidates]) {
    if (Object.keys(api).sort().join(',') !== keys) throw new Error('missing or extra byte exports');
  }
  let rows = 0;
  function compare(name, args, error, message) {
    let expected;
    for (const api of [reference, ...candidates]) {
      let value;
      try {
        value = api[name](...args);
      } catch (e) {
        if (!error || e.constructor !== error || e.message !== message) throw e;
        continue;
      }
      if (error) throw new Error(name + ' accepted an invalid input');
      if (api === reference) expected = value;
      else if (!Object.is(value, expected)) throw new Error(name + ' changed value or signed zero');
    }
    rows++;
  }
  const panic = [Error, 'Rust panic'];
  for (let x = 0; x <= 255; x++) {
    compare('id_u8', [x]);
    compare('widen_u8', [x]);
    compare('narrow_u32', [0xffffff00 + x]);
    compare('add_u8', [x, 255 - x]);
    if (x > 0) compare('add_u8', [x, 256 - x], ...panic);
    compare('sub_u8', [x, x]);
    if (x < 255) compare('sub_u8', [x, x + 1], ...panic);
    compare('mul_u8', [x, 1]);
    if (x > 0) compare('mul_u8', [x, Math.floor(255 / x)]);
    if (x > 1) compare('mul_u8', [x, Math.floor(255 / x) + 1], ...panic);
    for (const y of [0,1,2,3,255]) {
      const expected = y === 0 ? panic : [];
      compare('div_u8', [x,y], ...expected);
      compare('rem_u8', [x,y], ...expected);
    }
    compare('spread_u8', [x, 255, x]);
    if (x < 255) compare('spread_u8', [x, 255, x + 1], ...panic);
  }
  let touches = 0;
  const poison = {[Symbol.toPrimitive]() { touches++; throw new Error('coerced argument'); }};
  for (const [name, arity] of Object.entries(signatures)) {
    const word = name === 'narrow_u32';
    for (let i = 0; i < arity; i++) {
      const args = Array(arity).fill(0);
      const quotient = name === 'div_u8' || name === 'rem_u8';
      if (quotient && i === 0) args[1] = 3;
      args[i] = -0;
      compare(name, args, ...(quotient && i === 1 ? panic : []));
      for (const bad of [poison, undefined, null, NaN, -1, 0.25, Infinity, true, 1n, '1', word ? 2 ** 32 : 256]) {
        args[i] = bad;
        compare(name, args, RangeError, word ? 'Expected a Rust u32' : 'Expected a Rust u8');
      }
    }
  }
  compare('add_u8', [-0, -0]);
  compare('spread_u8', [1, 0, 256], RangeError, 'Expected a Rust u8');
  if (touches !== 0) throw new Error('byte guards must not coerce objects');
  return rows;
}
