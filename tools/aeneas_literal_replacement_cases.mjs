export const names = ['pass', 'norm', 'change', 'insert', 'dollar'];
const decoder = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
export function rows(native) {
  const lines = native.trim().split('\n').map(line => JSON.parse(line));
  if (lines.length !== 19 || lines.some(row => row.length !== names.length))
    throw Error('incomplete returned_views oracle');
  return lines.map(row => row.map(bytes => decoder.decode(Uint8Array.from(bytes))));
}

export function check(api, native) {
  let valid = 0, invalid = 0;
  for (const row of rows(native)) {
    for (const [i, name] of names.entries()) {
      if (api[name](row[0]) !== row[i]) throw Error('replacement mismatch in ' + name);
      valid++;
    }
  }
  const guarded = new Proxy({}, {get() { throw Error('unexpected coercion'); }});
  for (const value of [null, undefined, [], guarded, 0, false, new String('old'), '\ud800', '\udc00', 'x\ud800y']) {
    for (const name of names) {
      try { api[name](value); }
      catch (error) {
        if (!(error instanceof TypeError) || error.message !== 'Invalid Rust value') throw error;
        invalid++;
        continue;
      }
      throw Error('invalid input accepted by ' + name);
    }
  }
  return {valid, invalid};
}
