import assert from 'node:assert/strict';
import {join} from 'node:path';
import {moduleAt,read,root,save} from './cli_parity/checks.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';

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

// Parse each complete shared file in the kernel. The changed guard must
// return a concrete wrong value, without relying on refusal or timeout.
export async function sharedEdges(file,symbol,checked,guard) {
  const changed=replaceUnique(read(file('compact.mjs')),'=== -1','=== -3','signed remainder guard');
  const js=save(file('changed-guard.mjs'),changed);
  const rem=(await moduleAt(js))[symbol];
  assert(Object.is(rem(minimum,-1),0));
  if(checked) assert.equal(rem(minimum,-3),7);
  else assert.throws(()=>rem(minimum,-3),{name:'Error',message:'Rust panic'});

  const template=name=>read(join(root,'tools/direct_checks',name+'.lean.in'));
  const modules={Llbc:'llbc.mjs',Ordinary:'ordinary.mjs',Compact:'compact.mjs',Changed:'changed-guard.mjs'};
  const parsed=Object.entries(modules).map(([name,path])=>
    template('Parsed').replaceAll('@module@',name).replace('@filename@',path));
  const proof=read(join(root,'tools/signed_words/GuardedRem.lean.in')).replace('@quote@',template('Quote'))
    .replace('@parsed@',parsed.join('\n')).replaceAll('@symbol@',symbol)
    .replace('@guard@',guard).replaceAll('@failure@',checked?'.ok (.num 7)':'.error .thrown');
  const claims=[...Object.keys(modules).map(name=>name+'.parsed'),'sharedEdges','changedGuard'];
  return {proof,names:claims.map(name=>'RemEdges.'+name)};
}
