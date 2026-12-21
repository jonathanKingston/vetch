// Both Node and Chromium replay the rows produced by the unchanged Rust
// module. A failed shift or addition traps.
const decoder = new TextDecoder('utf-8', {fatal:true, ignoreBOM:true});
function verify(name, api, native) {
  if (Object.keys(api).sort().join() !== [name, 'plus'].sort().join())
    throw Error('wrong companion exports');
  const seen = new Set();
  let traps = 0, errors = 0;
  for (const line of native.trim().split('\n')) {
    const [root, args, tag, value] = JSON.parse(line);
    const key = JSON.stringify([root,args]);
    if (seen.has(key) || ![name,'plus'].includes(root)) throw Error('invalid row ' + key);
    seen.add(key);
    if (tag === 'panic') {
      try { api[root](...args); } catch (e) {
        if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
        traps++;
        continue;
      }
      throw Error('missing panic ' + key);
    }
    if (root === 'is_empty') args[0] = decoder.decode(Uint8Array.from(args[0]));
    const actual = api[root](...args);
    if (root === 'fun') {
      if (!['ok','err'].includes(tag) || Reflect.ownKeys(actual).join() !== tag ||
          !Object.is(actual[tag], tag === 'ok' ? undefined : value))
        throw Error('mismatched Rust Result ' + key);
      if (tag === 'err') errors++;
      continue;
    }
    if (root === 'source') {
      if (tag !== 'vector' || !Array.isArray(actual) || actual.length !== value.length ||
          value.some((v, i) => !Object.is(v, actual[i]))) throw Error('wrong fresh vector');
      actual[0] ^= 1;
      const next = api.source(...args);
      if (next === actual || next[0] !== value[0]) throw Error('reused vector output');
      continue;
    }
    if (tag !== 'value' || !Object.is(actual, value)) {
      throw Error('mismatched arithmetic ' + key);
    }
  }
  let invalid = 0;
  const typed = name === 'fun' ? ['bool'] : name === 'neg' ? ['i32'] : name === 'is_empty' ? ['str'] :
    [name === 'shift' ? 'i32' : 'u32','u32'];
  for (const [root, types] of [[name, typed], ['plus', ['u32']]]) {
    for (const [position, ty] of types.entries()) {
      const text = ty === 'str', flag = ty === 'bool';
      const invalids = text ? [null, undefined, {}, 0n, new String('x'), '\ud800', '\udc00', 'x\udc00'] :
        [null, undefined, {}, 0n, '0', flag ? 1 : 0.5, flag ? 0 : 2**32];
      for (const bad of invalids) {
        const args = types.map(t => t === 'bool' ? true : 1);
        args[position] = bad;
        try { api[root](...args); } catch (e) {
          const message = text ? 'Invalid Rust value' : 'Expected a Rust ' + ty;
          if (e.constructor !== (text || flag ? TypeError : RangeError) || e.message !== message) throw e;
          invalid++;
          continue;
        }
        throw Error('invalid argument accepted by ' + root);
      }
    }
  }
  if (name === 'fun' && errors !== 1) throw Error('missing Err result');
  return {native:seen.size, traps, invalid};
}

export const companions = [
  ['signed', 'shift', 42, 19, 21],
  ['signed', 'uns', 42, 1, 21],
  ['signed', 'fun', 8, 1, 14],
  ['signed', 'neg', 12, 1, 14],
  ['text', 'is_empty', 14, 1, 15],
  ['words', 'source', 10, 1, 21],
].map(([family, name, native, traps, invalid]) => ({
  family, name, directory:'aeneas-companion-' + name, names:[name,'plus'],
  check:(api, rows) => verify(name, api, rows),
  expected:{native, traps, invalid}
}));
