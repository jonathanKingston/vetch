export const labels={js:'Emitted JavaScript',wasm:'Direct Rust to Wasm','js-vm':'Bytecode in JavaScript VM','wasm-vm':'Bytecode in Wasm VM'};
const makers={
  js:async()=>({call:(await import('./emitted.mjs')).ink_bits}),
  wasm:async()=>{const {instance:{exports:e}}=await WebAssembly.instantiateStreaming(fetch(new URL('./dither.wasm',import.meta.url)));return {prepare(row){new Uint8Array(e.memory.buffer,e.row_ptr(),row.length).set(row)},call:(row,y,s,n)=>e.print_bits(row.length,y,s,n)}},
  'js-vm':async()=>({call:await(await import('./js-vm.mjs')).load()}),
  'wasm-vm':async()=>({call:await(await import('./wasm-vm.mjs')).load()})
};
const cache=new Map;
export function loadEngine(mode){if(!Object.hasOwn(makers,mode))throw RangeError('Unknown print engine');if(!cache.has(mode))cache.set(mode,makers[mode]().catch(e=>{cache.delete(mode);throw e}));return cache.get(mode)}
export function inkMask(engine,data,w,h){
  if(!(data instanceof Uint8Array)||!Number.isInteger(w)||!Number.isInteger(h)||w<1||w>384||h<1||h>384||data.length!==w*h)throw RangeError('Expected luminance of 1–384 pixels per side');
  const out=new Uint8Array(w*h);
  for(let y=0;y<h;y++){
    const row=data.subarray(y*w,(y+1)*w);engine.prepare?.(row);
    for(let x=0;x<w;x+=16){
      const n=Math.min(16,w-x);let bits=engine.call(row,y,x,n);
      for(let j=0;j<n;j++){out[y*w+x+j]=bits&1;bits>>>=1}
    }
  }
  return out;
}
