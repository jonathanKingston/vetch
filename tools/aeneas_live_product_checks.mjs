// Shared browser and Node checks. Keep the guard and the later live reads
// distinct. A Rust value is stable, while a JS accessor can change or throw.
export function checkLiveProducts(legacy, candidate) {
  const ensure = (test, msg) => { if (!test) throw Error(msg); };
  let histories = 0, cuts = 0, invalid = 0;
  for (const [name, guard, field, initial, later] of [
    ['both', 'a', 'b', false, true],
    ['value', 'enabled', 'count', 1, 0xffffffff],
  ]) {
    const reads = name === 'both' ? 1 : 3;
    const invoke = (api, take, at, end) => {
      const trace = [], failure = {};
      let g = 0, f = 0;
      const mark = key => {
        trace.push(key);
        if (trace.length === at) throw failure;
      };
      const object = new Proxy({[guard]: true, [field]: initial}, {
        getOwnPropertyDescriptor(target, key) {
          mark('own:' + key);
          return Reflect.getOwnPropertyDescriptor(target, key);
        },
        get(target, key, receiver) {
          ensure(receiver === object, 'changed getter receiver');
          mark(key);
          return key === guard ? (g++ === 0 ? !take : take) : (++f <= reads ? initial : end);
        }
      });
      try {
        return {trace, result: api[name](object)};
      } catch (e) {
        if (e === failure) return {trace, stopped: true};
        if (e instanceof TypeError && e.message === 'Invalid Rust value') return {trace, refused: true};
        throw e;
      }
    };
    for (const take of [true, false]) {
      const trace = ['own:' + guard, guard, 'own:' + field, ...Array(reads).fill(field), guard];
      if (take) trace.push(field);
      for (let at = 0; at <= trace.length; at++) {
        const expected = at ? {trace: trace.slice(0, at), stopped: true}
          : {trace, result: take ? later : (name === 'both' ? false : 0)};
        for (const api of [legacy, candidate]) {
          const actual = invoke(api, take, at, later);
          ensure(JSON.stringify(actual) === JSON.stringify(expected), name + ' history at ' + at);
        }
        if (at) cuts++; else histories++;
      }
    }
    for (const value of [null, 3, [], {}, Object.create({[guard]: true, [field]: initial}),
                         {[guard]: 1, [field]: initial}, {[guard]: true, [field]: {}}]) {
      for (const api of [legacy, candidate]) {
        let error;
        try { api[name](value); } catch (e) { error = e; }
        ensure(error instanceof TypeError && error.message === 'Invalid Rust value', name + ' guard');
      }
      invalid++;
    }
    // A deliberately non-Rust value on a later getter is a stricter refusal.
    ensure(invoke(legacy, true, 0, null).result === null, 'changed legacy malformed control');
    ensure(invoke(candidate, true, 0, null).refused, 'late malformed value escaped');
  }
  return {histories, cuts, invalid};
}

// Rust i32 needs four guard reads and a separate live observation. The
// guard for a companion field still runs before the selected field is read.
export function checkSignedProducts(legacy, candidate) {
  const ensure = (ok, message) => { if (!ok) throw Error(message); };
  for (const [name, first, last] of [['read', 'x', 'y'], ['second', 'first', 'second']]) {
    const signed = name === 'read' ? first : last;
    const path = ['own:' + first, ...Array(4).fill(first), 'own:' + last,
      ...Array(name === 'read' ? 1 : 4).fill(last), signed];
    for (const api of [legacy, candidate]) {
      for (let i = 0; i <= path.length; i++) {
        let involved = 0;
        const seen = [], failure = {};
        function note(key) {
          seen.push(key);
          if (i === seen.length) throw failure;
        }
        const row = new Proxy({[first]: 1, [last]: true}, {
          getOwnPropertyDescriptor(t, key) {
            note('own:' + key);
            return Reflect.getOwnPropertyDescriptor(t, key);
          },
          get(t, key, receiver) {
            ensure(receiver === row, 'receiver changed');
            note(key);
            if (key !== signed) return name === 'read' ? true : 42;
            return ++involved === 5 ? -2147483648 : 2147483647;
          }
        });
        let stopped = false;
        try { ensure(api[name](row) === -2147483648, 'stale signed projection'); }
        catch (err) { if (err !== failure) throw err; stopped = true; }
        ensure(stopped === (i > 0), 'incorrect signed throw');
        ensure(JSON.stringify(seen) === JSON.stringify(i ? path.slice(0, i) : path), 'signed property order');
      }
      for (const x of [-2147483649, 2147483648, -0, 1.5, Infinity, NaN, true, 1n]) {
        let error;
        const row = name === 'read' ? {x, y:true} : {first:0, second:x};
        try { api[name](row); } catch (e) { error = e; }
        ensure(error instanceof TypeError && error.message === 'Invalid Rust value', 'invalid signed value');
      }
    }
  }
  const late = () => {
    let i = 0;
    return {get x() { return ++i === 5 ? -0 : 1; }, y:true};
  };
  ensure(Object.is(legacy.read(late()), -0), 'changed signed late control');
  let failure;
  try { candidate.read(late()); } catch (e) { failure = e; }
  ensure(failure instanceof TypeError && failure.message === 'Invalid Rust value', 'late negative zero');
}

export function checkSignedCast(...modules) {
  const valid=[-2147483648,-2147483647,-65537,-256,-1,0,1,255,65536,2147483647];
  const invalid=[-2147483649,2147483648,-0,0.25,NaN,Infinity,-Infinity,1n,'-1',null,undefined,false,
    {valueOf(){throw Error('unexpected coercion')}}];
  for (const api of modules) {
    for (const x of valid) {
      const expected=x<0?x+4294967296:x;
      if(!Object.is(api.cast(x),expected))throw Error('incorrect signed cast');
    }
    for (const x of invalid) {
      try {api.cast(x)}
      catch (e) {
        if(e instanceof RangeError && e.message==='Expected a Rust i32')continue;
        throw e;
      }
      throw Error('invalid signed argument accepted');
    }
  }
  return {valid:valid.length,invalid:invalid.length};
}
