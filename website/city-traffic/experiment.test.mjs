import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {test} from 'node:test';
import {compareSignals} from './experiment.mjs';
const wasm=await WebAssembly.compile(await readFile(new URL('./traffic.wasm',import.meta.url)));
const instance=async()=> (await WebAssembly.instantiate(wasm)).exports;
test('isolated deterministic traffic trials share demand, not simulation state',async()=>{
 const road=new Uint8Array(280),lights=new Uint8Array(280);
 for(let i=0;i<280;i++){
  if([3,6,10].includes(Math.floor(i/20)))road[i]|=2;
  if([5,10,15].includes(i%20))road[i]|=4;
  if(road[i]===6)lights[i]=1;
 }
 const live=await instance();
 live.step(12,6,80);
 const before=[road.slice(),lights.slice()];
 const sample=await compareSignals(instance,road,lights,[12,6,80]);
 assert.deepEqual(sample,await compareSignals(instance,road,lights,[12,6,80]));
 assert.notDeepEqual(...sample);
 assert(sample.every(x=>x.exited>0 && x.peak>=x.mean && x.mean>0));
 assert.equal(live.clock(),1);
 assert.deepEqual([road,lights],before);
 assert.deepEqual(await compareSignals(instance,road,lights,[12,6,0]),[{exited:0,peak:0,mean:0},{exited:0,peak:0,mean:0}]);
});
