const empty=new Uint8Array();
const get=async file=>{const r=await fetch(new URL(file,import.meta.url));if(!r.ok)throw Error('Could not load '+file);return r.arrayBuffer();};
export async function loadClock(mode){
 if(mode==='emitted')return (await import('./emitted.mjs')).step_micros;
 if(mode==='wasm')return (await WebAssembly.instantiate(await get('clock.wasm'))).instance.exports.step_micros;
 if(mode!=='js-vm'&&mode!=='wasm-vm')throw new TypeError('Unknown clock build');
 const [binary,runtime,module]=await Promise.all([get('clock.bin'),mode==='js-vm'?import('./jsvm.mjs'):import('./wasmvm.mjs'),mode==='wasm-vm'?get('interpreter.wasm').then(x=>WebAssembly.compile(x)):null]);
 const fn=runtime.createRuntime(module).load(new Uint8Array(binary)).exports.stream;
 return (base,delta,phase)=>fn(empty,base,delta,phase);
}
