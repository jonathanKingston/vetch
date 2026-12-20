export const names = ['select_signed'];
export const unsigned = {names: ['sign'], check: (api, native) => checkSwitch(api, native, unsigned.names)};
export function check(api, native) {
  return checkSwitch(api, native, names);
}
function checkSwitch(api, native, names) {
  if (Object.keys(api).join() !== names[0]) throw Error('unexpected signed match exports');
  const fn = api[names[0]], seen = new Set();
  for (const line of native.trim().split('\n')) {
    const [input, output] = JSON.parse(line);
    if (seen.has(input) || !Object.is(fn(input), output)) throw Error('signed mismatch ' + line);
    seen.add(input);
  }
  for (const x of [-2147483648, -2, -1, 0, 1, 2, 2147483647]) {
    if (!seen.has(x)) throw Error('missing signed case ' + x);
  }
  let invalid = 0, signedZero = 0;
  for (const input of [-0, 2147483648, -2147483649, 4294967295, 0.5, NaN, Infinity, -Infinity,
      '0', -1n, true, null, undefined, {}]) {
    try { fn(input); }
    catch (error) {
      if (error.constructor !== RangeError || error.message !== 'Expected a Rust i32') throw error;
      if (Object.is(input, -0)) signedZero++;
      else invalid++;
      continue;
    }
    throw Error('invalid signed input accepted');
  }
  return {valid: seen.size, invalid, signedZero};
}
