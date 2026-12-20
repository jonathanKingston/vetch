// Public two-argument match. A validation read, a selected read and a
// later rematch on the same identity are separately observable events.
const tags = ['Circle','Rect','Empty'];
const keys = [['_0'],['w','h'],[]];
const make = (i,a,b) => ({$tag:tags[i], ...i === 0 ? {_0:a} : i === 1 ? {w:a,h:b} : {}});
const samples = [0,1,2,37,0x7fffffff,0x80000000,0xffffffff]
  .map(a => [0,a,0]).concat([[1,0,31],[1,0,0xffffffff],[1,2,0],[2,0,0]]);
export const names = ['pair'];
export const inputs = samples.flatMap(a => samples.map(b => [...a,...b]));
function assertSame(value, expected) {
  if (!Object.is(value,expected)) throw Error('pair result ' + String(value) + ' / ' + String(expected));
}
function call(fn,x,y,token) {
  try { return fn(x,y); } catch (e) {
    if (token && e === token) return 'stopped';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    throw e;
  }
}
function validation(id,i) {
  return ['?$tag','$tag',...keys[i].flatMap(k => ['?'+k,k,k,k]),
    '*','?$tag',...keys[i].map(k => '?'+k)].map(k => id+k);
}

function trace(fn,{left,right,next=right,zero=false,alias=false},cut) {
  const token = {}, log = [];
  function mark(k) {
    log.push(k);
    if (log.length === cut) throw token;
  }
  const leftRow = make(left,zero ? 0 : 5,13), rightRow = make(right,3,7);
  let secondTags = 0, aliasReads = 0;
  function observe(id,row) {
    const proxy = new Proxy(row,{
      ownKeys(t) {
        mark(id+'*');
        return Reflect.ownKeys(t);
      },
      getOwnPropertyDescriptor(t,k) {
        mark(id+'?'+k);
        return Reflect.getOwnPropertyDescriptor(t,k);
      },
      get(t,k,receiver) {
        assertSame(receiver,proxy);
        mark(id+k);
        if (id==='y' && k==='$tag' && ++secondTags===3) {
          // The first failed pattern cannot be revisited. Only the
          // fallthrough match inspects this replacement variant.
          for (const old of keys[right]) delete t[old];
          Object.assign(t,make(next,23,29));
        }
        if (alias && k==='_0') return ++aliasReads;
        // Changing another argument during the selected left read must
        // affect the right read. No selected read happens during validation.
        if (!alias && id==='x' && k==='_0' && secondTags===2) rightRow._0=19;
        return t[k];
      },
    });
    return proxy;
  }
  const x = observe('x',leftRow), y = alias ? x : observe('y',rightRow);
  const second = alias ? 'x' : 'y';
  const wanted = [...validation('x',left),...validation(second,right),'x$tag'];
  let result;
  if (left===0) wanted.push(second+'$tag');
  if (left===1) wanted.push('xw');
  if (left===1 && zero) {
    wanted.push('xh');
    result = 13;
  } else if (left===0 && right===0) {
    wanted.push('x_0',second+'_0');
    result = alias ? 7+8 : 5+19;
  } else {
    wanted.push(second+'$tag');
    result = (left===0 ? next : right)===2 ? 1 : 2;
  }
  assertSame(call(fn,x,y,token),cut ? 'stopped' : result);
  assertSame(log.join(),wanted.slice(0,cut || wanted.length).join());
  return wanted.length;
}

export function check(api, native) {
  assertSame(Object.keys(api).join(),'pair');
  const {pair} = api;
  const results = inputs.map(([i,a,b,j,c,d]) => call(pair,make(i,a,b),make(j,c,d)));
  assertSame(results.join('\n'),native.trimEnd());
  assertSame(pair(make(0,-0,0),make(0,-0,0)),-0);
  assertSame(pair(make(1,-0,-0),make(2,0,0)),-0);
  const bad = [null,{},[],Object.create(make(0,2,3)),{$tag:'other'},{$tag:'Circle'},
    {...make(2,0,0),extra:0},{$tag:'Rect',w:1}];
  for (const x of [-1,2**32,1.5,NaN,Infinity,'0',false,0n,null,undefined,{},[]])
    bad.push(make(0,x,0),make(1,x,1),make(1,2,x));
  for (const x of bad) {
    assertSame(call(pair,x,make(2,0,0)),'invalid');
    // Even an unselected second argument must have been validated.
    assertSame(call(pair,make(1,0,13),x),'invalid');
  }
  const histories = [{left:0,right:0,alias:true}];
  for (const left of keys.keys()) for (const right of keys.keys()) {
    histories.push({left,right});
    if (left===1) histories.push({left,right,zero:true});
    if (left===0 && right!==0) {
      for (const next of keys.keys()) if (next!==right) histories.push({left,right,next});
    }
  }
  let cuts=0;
  for (const scenario of histories) {
    const n=trace(pair,scenario,0);
    for (let i=1;i<=n;i++) {
      trace(pair,scenario,i);
      cuts++;
    }
  }
  return {valid:results.length, panics:results.filter(v=>v==='panic').length,
    signedZero:2, invalid:bad.length*2, histories:histories.length, cuts};
}

export function lateInvalid({pair}, legacy) {
  // Old unchecked behavior for invalid post-validation values stays visible.
  for (const [operand,wrong,out] of [[0,-1,2],[1,-2,1],[1,'bad','3bad']]) {
    let reads=0;
    const value = new Proxy(make(0,3,0),{
      get(t,k) {
        if (k==='_0' && ++reads===4) return wrong;
        return t[k];
      },
    });
    const good=make(0,3,0);
    const result=operand ? call(pair,good,value) : call(pair,value,good);
    assertSame(result,legacy ? out : 'invalid');
    assertSame(reads,4);
  }
}

export const expected = {valid:121,panics:12,signedZero:2,invalid:88,histories:17,cuts:371};
