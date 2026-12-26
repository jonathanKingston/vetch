// Shared by Chromium and Node. File access and proof construction stay in the Node driver.
// Compare against exact integers. Check Object.is to catch a JS -0 result.
export const minimum = -(2**31);
const words=[minimum,minimum+1,-65536,-23,-6,-3,-1,0,1,2,3,7,65536,2**31-1];
export const inputs=words.flatMap(x=>words.map(y=>[x,y]));
export function expected(x,y,checked=false) {
  if (checked && (y===0 || (x===minimum && y===-1))) return 7;
  if (y===0) return 'trap:DivisionByZero';
  if (x===minimum && y===-1) return 'trap:Overflow';
  return Number(BigInt(x)%BigInt(y));
}
export function checkRemainder(rem,checked=false) {
  function throws(run,kind,message) {
    try {run();} catch(e) {
      if (e.constructor===kind && e.message===message) return;
      throw e;
    }
    throw Error('missing signed remainder rejection');
  }
  let panics=0;
  for(const [x,y] of inputs) {
    const result=expected(x,y,checked);
    if (typeof result==='string') {
      throws(()=>rem(x,y),Error,'Rust panic');
      panics++;
    } else if (!Object.is(rem(x,y),result)) throw Error('wrong signed remainder '+x+' % '+y);
  }
  const poison={[Symbol.toPrimitive](){throw Error('unexpected argument conversion');}};
  const bad=[-0,minimum-1,2**31,0.5,Infinity,-Infinity,NaN,1n,true,'3',null,undefined,poison];
  for(const value of bad) {
    throws(()=>rem(value,0),RangeError,'Expected a Rust i32');
    throws(()=>rem(42,value),RangeError,'Expected a Rust i32');
  }
  return {cases:inputs.length,panics,invalid:bad.length*2};
}
