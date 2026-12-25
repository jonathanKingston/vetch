export const labels={js:'Emitted JavaScript',wasm:'Direct Rust to Wasm','js-vm':'JavaScript bytecode VM','wasm-vm':'Wasm bytecode VM'};
const makers={
 js:async()=>({call:(await import('./emitted.mjs')).next_bits}),
 wasm:async()=>{const {instance:{exports:e}}=await WebAssembly.instantiateStreaming(fetch(new URL('./life.wasm',import.meta.url)));return {prepare(board){new Uint8Array(e.memory.buffer,e.board_ptr(),board.length).set(board)},call:(board,w,h,s,n)=>e.step_bits(board.length,w,h,s,n)}},
 'js-vm':async()=>({call:await (await import('./js-vm.mjs')).load()}),
 'wasm-vm':async()=>({call:await (await import('./wasm-vm.mjs')).load()})
};
export function loadEngine(mode){if(!Object.hasOwn(makers,mode))throw RangeError('Unknown Life engine');return makers[mode]()}
export function evolve(engine,board,out,w,h){
 if(!(board instanceof Uint8Array)||!(out instanceof Uint8Array)||!Number.isInteger(w)||!Number.isInteger(h)||w<1||w>96||h<1||h>96||board.length!==w*h||out.length!==board.length||board.buffer===out.buffer)throw RangeError('Life requires distinct buffers matching a bounded board');
 engine.prepare?.(board);
 for(let start=0;start<board.length;start+=16){
  const n=Math.min(16,board.length-start);let bits=engine.call(board,w,h,start,n);
  for(let j=0;j<n;j++){out[start+j]=bits&1;bits>>>=1;}
 }
}
export function draw(ctx,board,w,h,cursor){
 ctx.fillStyle='#fff9eb';ctx.fillRect(0,0,w*12,h*12);
 ctx.strokeStyle='#ded6c0';ctx.lineWidth=0.55;ctx.beginPath();
 for(let x=1;x<w;x++){ctx.moveTo(x*12,0);ctx.lineTo(x*12,h*12)}
 for(let y=1;y<h;y++){ctx.moveTo(0,y*12);ctx.lineTo(w*12,y*12)}
 ctx.stroke();ctx.fillStyle='#33584a';
 for(let i=0;i<board.length;i++)if(board[i])ctx.fillRect((i%w)*12+1,Math.floor(i/w)*12+1,10,10);
 if(cursor){ctx.strokeStyle='#744365';ctx.lineWidth=2;ctx.strokeRect(cursor[0]*12+1,cursor[1]*12+1,10,10)}
}
