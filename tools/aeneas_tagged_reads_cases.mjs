// One public match, both directly and behind a shared borrow. Use the same
// observations in Node and Chromium, including every throwing prefix.
const words = [0, 1, 2, 37, 0x7fffffff, 0x80000000, 0xffffffff];
const inputs = words.map(a => [0,a,0]).concat(words.flatMap(a => words.map(b => [1,a,b])), [[2,0,0]]);
function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('payload read ' + String(actual) + ' / ' + String(expected));
}
function call(fn, input, token) {
  try { return fn(input); } catch (e) {
    if (token && token === e) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    throw e;
  }
}

function fixture(name, tags, left, right) {
  const pick = name === 'classify';
  const mapping = name === 'reshape';
  const show = value => mapping && typeof value === 'object' ? JSON.stringify(value) : value;
  const fields = [['_0'], [left, right], []];
  const make = (kind,a,b) => ({$tag:tags[kind],...kind === 0 ? {_0:a} : kind === 1 ? {[left]:a,[right]:b} : {}});
  function history(fn, first, second, cut) {
    const log = [], token = {};
    const trace = ['?$tag','$tag',...fields[first].flatMap(k => ['?'+k,k,k,k]),
      '*','?$tag',...fields[first].map(k => '?'+k),'$tag',...fields[second]];
    function mark(k) {
      log.push(k);
      if (log.length === cut) throw token;
    }
    let matched = false, tagsRead = 0;
    const value = new Proxy(make(first,1,2), {
      ownKeys(t) {
        mark('*');
        return Reflect.ownKeys(t);
      },
      getOwnPropertyDescriptor(t,k) {
        mark('?' + k);
        return Reflect.getOwnPropertyDescriptor(t,k);
      },
      get(t,k,r) {
        expect(r,value);
        mark(k);
        if (k === '$tag' && ++tagsRead === 2) {
          // After validation the same object can expose a new variant.
          for (const old of fields[first]) delete t[old];
          Object.assign(t, make(second,8,9));
          matched = true;
        }
        if (matched && k === left) t[right] = 13;
        return t[k];
      },
    });
    const wanted = mapping ? show([make(1,8,8),make(0,21),make(2)][second]) : [pick ? 8 : 16,21,0][second];
    expect(show(call(fn,value,token)),cut ? 'stopped' : wanted);
    expect(log.join(),trace.slice(0,cut || trace.length).join());
    return trace.length;
  }
  function check(api, native) {
    expect(Object.keys(api).join(),name);
    const fn = api[name];
    const results = inputs.map(row => {
      const arg = make(...row), result = call(fn,arg);
      if (mapping && result !== 'panic') {
        const repeat = fn(arg);
        expect(result === arg || repeat === arg || result === repeat,false);
        expect(show(arg), show(make(...row)));
        expect(show(repeat), show(result));
      }
      return show(result);
    });
    expect(results.join('\n'),native.trimEnd());
    const circle = fn(make(0,-0,0)), rect = fn(make(1,-0,-0));
    if (mapping) {
      expect(circle.w,-0);
      expect(circle.h,-0);
      expect(rect._0,-0);
    } else {
      expect(circle,-0);
      expect(rect,-0);
    }
    const bad = [null,{},[],Object.create(make(0,2,3)),{$tag:'other'},{$tag:tags[0]},
      {...make(2,0,0),extra:0},{$tag:tags[1],[left]:1}];
    for (const x of [-1,2**32,1.5,NaN,Infinity,'0',false,0n,null,undefined,{},[]])
      bad.push(make(0,x,0),make(1,x,1),make(1,2,x));
    for (const x of bad) expect(call(fn,x),'invalid');
    let histories = 0, cuts = 0;
    for (const i of fields.keys()) for (const j of fields.keys()) {
      const n = history(fn,i,j,0);
      histories++;
      for (let k = 1; k <= n; k++) {
        history(fn,i,j,k);
        cuts++;
      }
    }
    return {valid: results.length, panics: results.filter(v => v === 'panic').length,
      signedZero: mapping ? 3 : 2, invalid: bad.length, histories, cuts};
  }
  // These changes violate the input contract after validation. Preserve the
  // stricter shared refusal and record the old unchecked behavior separately.
  function lateInvalid(api, legacy) {
    for (const [kind,wrong,expected] of [[0,null,pick ? 3 : 6],[0,'bad',pick ? 'bad' : 'badbad'],[1,-1,-2]]) {
      let count = 0;
      const input = new Proxy(make(kind,3,4), {
        get(t,k) {
          if (k === '$tag') return ++count === 2 && wrong === null ? 'unknown' : t[k];
          return count === 2 && wrong !== null ? wrong : t[k];
        }
      });
      const unchecked = mapping ? show(kind ? make(0,-2) :
        wrong === null ? make(1,3,3) : make(1,wrong,wrong)) : expected;
      expect(show(call(api[name],input)),legacy ? unchecked : 'invalid');
      expect(count,2);
    }
  }
  return {names:[name],inputs,check,lateInvalid,
    expected:{valid:57,panics:pick || mapping ? 12 : 14,signedZero:mapping ? 3 : 2,
      invalid:44,histories:9,cuts:99}};
}

export const borrowed = fixture('perimeter',['Circle','Rect','Empty'],'w','h');
export const direct = fixture('classify',['One','Two','Neither'],'left','right');
export const mapped = fixture('reshape',['Circle','Rect','Empty'],'w','h');
