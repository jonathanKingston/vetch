// Fresh source→LLBC→Core→Oxc observations against independent native Rust.
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
const [module,rows]=process.argv.slice(2);
const m=await import(pathToFileURL(module));
// Cold calls expose intermediate block frames that warm-up can hide.
// This depth is a regression probe, not a host-independent stack bound.
assert.equal(m.triangular(3072), 4720128);
assert.equal(m.even(3073), false);
assert.equal(m.odd(3073), true);
for(const row of readFileSync(rows,'utf8').trim().split('\n')) {
  const [name,expected,...args]=row.split(' ');
  if(expected==='panic') assert.throws(()=>m[name](...args.map(Number)),e=>e.constructor===Error&&e.message==='Rust panic',row);
  else assert.equal(String(m[name](...args.map(Number))),expected,row);
}
assert.deepEqual(Object.keys(m).sort(),['calculate','even','odd','triangular']);
let touched=0;
const hostile={valueOf(){touched++;return 1}};
for(const x of [hostile,1n,undefined,null,NaN,Infinity,-1,4294967296]) assert.throws(()=>m.calculate(x,1),RangeError);
assert.equal(touched,0);
assert.equal(m.calculate(1,2,hostile),1);
assert(Object.is(m.calculate(0,-0),-0));
assert(Object.is(m.calculate(-0,0),0));
assert(Object.is(m.calculate(-0,-0),0));
console.log('Source calls matched 95 native Rust observations and public boundary checks.');
