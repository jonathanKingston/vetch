import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
const {instance:{exports:k}}=await WebAssembly.instantiate(fs.readFileSync('traffic.wasm'));
const view=(ty,fn)=>new ty(k.memory.buffer,k[fn](),280);
const road=view(Uint8Array,'roads'),signal=view(Uint8Array,'signals'),car=view(Uint8Array,'cars'),age=view(Uint16Array,'waits');
const actual=[];let maxExit=0,maxWait=0;
for(let v=0;v<6;v++){
 k.reset();let prior=0;
 for(let i=0;i<280;i++){
  const x=i%20,y=i/20|0,a=[3,6,10].includes(y)&&!(v%2===1&&x===8&&y===6),b=[5,10,15].includes(x);
  road[i]=(a?(y%4<3?2:8):0)|(b?(x%4<2?4:1):0);signal[i]=a&&b&&v>0?1+(x+y)%2:0;
 }
 for(let i=0;i<220;i++){
  const p=4+(Math.floor(i/30)+v*6)%29,g=1+Math.floor(i/20)%p,d=(v*16+Math.floor(i/50)*3)%101;
  const waiting=k.step(p,g,d);let hash=2166136261;
  for(let j=0;j<280;j++){assert(car[j]<=4);assert(!car[j]||road[j]);hash=Math.imul(hash^(car[j]+age[j]*8),16777619);}
  const exits=k.crossed();assert(exits>=prior);prior=exits;
  assert.equal(age.filter(Boolean).length,waiting);
  actual.push(`${v}:${i}:${waiting}:${k.clock()}:${exits}:${hash>>>0}`);
  maxExit=Math.max(maxExit,exits);maxWait=Math.max(maxWait,waiting);
 }
}
assert(maxExit>20&&maxWait>0);
assert.deepEqual(actual,execFileSync('./native-test',{encoding:'utf8'}).trim().split('\n'));
console.log(actual.length,'native/Wasm full-state hashes matched; maxima',maxExit,'exits /',maxWait,'waiting');
