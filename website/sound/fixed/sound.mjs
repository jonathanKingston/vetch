import {mountSound} from '../player.mjs';
async function download(name) {
  const response=await fetch(name);
  if(!response.ok)throw Error();
  return response.arrayBuffer();
}
await mountSound({
  defaultMode:'wasm',param:'mode',
  async loadEngine(mode){
    if(mode==='wasm')return (await WebAssembly.instantiate(await download('fixed.wasm'))).instance.exports.render;
    if(mode==='js')return (await import('./emitted.mjs')).low_pass;
    const wasm=mode==='wasm-vm';
    const [{createRuntime},bytes,module]=await Promise.all([
      wasm?import('./wasmvm.mjs'):import('./jsvm.mjs'),
      download('fixed-vm.bin'),
      wasm?download('interpreter.wasm').then(x=>WebAssembly.compile(x)):undefined,
    ]);
    const step=createRuntime(module).load(new Uint8Array(bytes)).exports.stream;
    const empty=new Uint8Array();
    return (...args)=>step(empty,...args);
  },
  apply(signal,filter,amount){
    let state=32768;
    const coefficient=Math.round(4096*amount);
    return signal.map(x=>{
      state=filter(Math.round(x*32767)+32768,state,coefficient);
      return (state-32768)/32767;
    });
  },
});
