export const names = ['pass', 'norm'];
const decoder = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
export function rows(native) {
  const data = native.trim().split('\n').map(row => JSON.parse(row));
  if (data.length !== 19 || data.some(row => row.length !== 5))
    throw Error('incomplete returned_views native observations');
  // Rust pass returns the unmodified input bytes.
  return data.map(row => row.slice(0, 2).map(bytes => decoder.decode(Uint8Array.from(bytes))));
}
export function check(api, native) {
  let valid = 0, invalid = 0;
  for (const row of rows(native)) {
    for (const [i, name] of names.entries()) {
      if (api[name](row[0]) !== row[i]) throw Error('borrowed content mismatch at ' + name);
      valid++;
    }
  }
  const guarded = new Proxy({}, {get() { throw Error('unexpected coercion'); }});
  for (const value of [null, undefined, [], guarded, 1, false, new String('foo'), '\ud800', '\udc00', 'x\ud800z']) {
    for (const name of names) {
      try { api[name](value); }
      catch (error) {
        if (!(error instanceof TypeError) || error.message !== 'Invalid Rust value') throw error;
        invalid++;
        continue;
      }
      throw Error('invalid text accepted');
    }
  }
  return {valid, invalid};
}

export function checkOffset(api, name, native) {
  if (Object.keys(api).sort().join() !== [name, 'plus'].sort().join()) throw Error('mixed view exports');
  const i = names.indexOf(name);
  if (i < 0) throw Error('wrong view');
  for (const row of rows(native)) {
    if (api[name](row[0]) !== row[i]) throw Error('mixed view content');
  }
  for (const n of [-0, 0, 1, 0xfffffffe]) {
    if (api.plus(n) !== n + 1) throw Error('mixed view offset');
  }
  try { api.plus(0xffffffff); } catch (error) {
    if (error.constructor === Error && error.message === 'Rust panic') return;
    throw error;
  }
  throw Error('missing checked overflow');
}
