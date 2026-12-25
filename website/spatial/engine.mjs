export const labels={js:'Emitted JavaScript',wasm:'Direct Rust Wasm','js-vm':'Bytecode in JavaScript VM','wasm-vm':'Bytecode in Wasm VM',handwritten:'Handwritten JS scan',kdbush:'KDBush point index'};
export function seededPoints(n,seed=3946907){
  let s=seed>>>0;const a=new Uint8Array(n*2);
  for(let i=0;i<a.length;i++){s^=s<<13;s^=s>>>17;s^=s<<5;a[i]=s>>>24}
  if(n>=4)a.set([0,0,255,255,63,154,63,154]);
  return a;
}
export function validBox(l,t,r,b){
  if(![l,t,r,b].every(v=>Number.isInteger(v)&&v>=0&&v<=255)||l>r||t>b)throw RangeError('Expected inclusive coordinates 0–255: left ≤ right, top ≤ bottom');
}
export async function openMode(mode){
 if(mode==='handwritten')return import('./handwritten.mjs');
 if(mode==='kdbush'){
    const {default:KDBush}=await import('./kdbush.mjs');
    return {setup:points=>{
      // Version 4 accepts a positive point count only.
      if(!points.length)return {query:()=>[],indexBytes:0};
      const index=new KDBush(points.length/2,64,Uint8Array);
      for(let i=0;i<points.length;i+=2)index.add(points[i],points[i+1]);
      index.finish();
      return {query:(l,t,r,b)=>index.range(l,t,r,b),indexBytes:index.data.byteLength};
    }};
 }
 if(mode==='wasm'){
    const {module}=await WebAssembly.instantiateStreaming(fetch(new URL('./brush.wasm',import.meta.url)));
    return {setup:points=>{
      const {exports:e}=new WebAssembly.Instance(module);
      new Uint8Array(e.memory.buffer,e.points_ptr(),points.length).set(points);
      const n=points.length/2;
      return {query(l,t,r,b){
        const ids=[];
        for(let i=0;i<n;i+=16)unpack(e.select_chunk(n,i,Math.min(n-i,16),l,t,r,b),i,ids);
        return ids;
      }};
    }};
 }
 let call;
 if(mode==='js')call=(await import('./emitted.mjs')).select_bits;
 else if(mode==='js-vm')call=await(await import('./js-vm.mjs')).load();
 else if(mode==='wasm-vm')call=await(await import('./wasm-vm.mjs')).load();
 else throw RangeError('Unknown brush engine');
 return {setup:points=>{
   // Shared scalar bridge; no writable output slice is required from the compiler.
   const chunks=[];
   for(let i=0;i<points.length;i+=32)chunks.push(points.subarray(i,i+32));
   return {query(l,t,r,b){
      const ids=[];
      for(let i=0;i<chunks.length;i++)unpack(call(chunks[i],chunks[i].length/2,l,t,r,b),i*16,ids);
      return ids;
   }};
 }};
}
function unpack(bits,start,out){
 while(bits){
   const low=bits&-bits,j=31-Math.clz32(low);
   out.push(start+j);bits^=low;
 }
}
// Public factory. Setup owns the supplied cloud snapshot after caller validation;
// callers must not mutate the input while a brush engine is in use.
export function forPoints(engine,points){
 if(!(points instanceof Uint8Array)||points.length%2||points.length>65536)throw RangeError('Expected at most 32,768 packed x/y point pairs');
 const ready=engine.setup(points);
 return {indexBytes:ready.indexBytes,query(l,t,r,b){validBox(l,t,r,b);return ready.query(l,t,r,b)}};
}
