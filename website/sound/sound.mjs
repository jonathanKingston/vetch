import {mountSound} from './player.mjs';
const ref=(x,state,k)=>state+k*(x-state);
await mountSound({
  defaultMode:'emitted',param:'engine',
  async loadEngine(mode){
    if(mode==='emitted')return (await import('./filter64.mjs')).low_pass;
    if(mode==='js')return ref;
    const response=await fetch('./filter64.wasm');
    if(!response.ok)throw Error();
    return (await WebAssembly.instantiate(await response.arrayBuffer())).instance.exports.low_pass;
  },
  apply(signal,filter,amount){
    let state=0;
    return signal.map(x=>state=filter(x,state,amount));
  },
});
