export const names = ['observe'];
export function check(api, native) {
  if (Object.keys(api).join() !== 'observe' || native.trim() !== '23\n23')
    throw Error('unexpected private vector observations');
  const values = native.trim().split('\n').map(Number);
  for (const enabled of [false, true, true, false])
    if (api.observe(enabled) !== values[Number(enabled)]) throw Error('private vector mismatch');
  const invalid = [0, 1, 0n, null, undefined, 'false', {}, [], new Boolean(true), NaN, Symbol('flag')];
  for (const value of invalid) {
    try { api.observe(value); } catch (e) {
      if (e instanceof TypeError) continue;
      throw e;
    }
    throw Error('accepted a non-boolean flag');
  }
  return {valid: 4, invalid: invalid.length};
}
