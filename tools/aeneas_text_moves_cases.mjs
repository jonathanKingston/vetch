export const names = ['keep', 'plus', 'minus'];
const decoder = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
const decode = bytes => decoder.decode(Uint8Array.from(bytes));

export function rows(native) {
  const lines = native.trim().split('\n');
  if (lines.length !== 19) throw Error('missing Rust String move rows');
  const data = lines.splice(0, 9).map(row => {
    const [input, output] = JSON.parse(row);
    return [0, decode(input), decode(output)];
  });
  for (const n of [0, 1, 2, 0xfffffffe, 0xffffffff]) {
    for (const id of [1, 2]) {
      const result = lines.shift();
      data.push([id, n, result === 'panic' ? result : Number(result)]);
    }
  }
  return data;
}

export function check(api, native) {
  let valid = 0, invalid = 0;
  for (const [id, input, expected] of rows(native)) {
    let observed;
    try {
      observed = api[names[id]](input);
    } catch (e) {
      if (!id || e.constructor !== Error || e.message !== 'Rust panic') throw e;
      observed = 'panic';
    }
    if (!Object.is(observed, expected)) throw Error('String move or arithmetic changed');
    valid++;
  }
  const values = [undefined, null, false, 0, 0n, new String('x'), {}, [], '\ud800', 'x\udc00',
    {toString() { throw Error('coerced'); }}];
  for (const value of values) {
    try { api.keep(value); } catch (e) {
      if (e.constructor !== TypeError || e.message !== 'Invalid Rust value') throw e;
      invalid++;
      continue;
    }
    throw Error('accepted a malformed String');
  }
  return {valid, invalid};
}
