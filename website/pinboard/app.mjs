const el=id=>document.getElementById(id), status=el('status'), canvas=el('board'),ctx=canvas.getContext('2d');
let last=0,total=0;
try {
  const bytes=await (await fetch('./physics.wasm')).arrayBuffer();
  const {instance:{exports:w}}=await WebAssembly.instantiate(bytes);
  el('size').textContent=bytes.byteLength.toLocaleString()+' B';
  const setCount=n=>{if(n!==total||status.textContent==='Loading physics…'){status.textContent=n+' balls · Direct Wasm';total=n;}};
  const circle=(x,y,r)=>{ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();};
  const extra=matchMedia('(prefers-reduced-motion: reduce)').matches;
  function draw(n){
    ctx.fillStyle='#f9f3e8';ctx.fillRect(0,0,800,600);
    ctx.strokeStyle='#b8aa9877';ctx.lineWidth=1;
    for(let j=1;j<16;j++){ctx.beginPath();ctx.moveTo(j*50,0);ctx.lineTo(j*50,600);ctx.stroke();}
    ctx.fillStyle='#2f5246';ctx.fillRect(2,593,796,4);
    for(let j=1;j<16;j++)ctx.fillRect(j*50-2,532,4,63);
    for(let row=0;row<9;row++)for(let col=0;col<row+3;col++)
      circle(400+(col-(row+2)/2)*59.5,145+row*35.5,5.75);
    const xy=new Float32Array(w.memory.buffer,w.positions(),n*2);
    for(let i=0;i<n;i++){ctx.fillStyle=['#633b52','#a45f35','#2f5246'][i%3];circle(xy[i*2]*50,xy[i*2+1]*50,7.6);}
  }
  function drop(x){
    w.drop_balls(x,12);
    if(extra){let n=0;for(let i=0;i<280;i++)n=w.tick(Number(el('tilt').value));draw(n);setCount(n);}
  }
  function reset(){w.reset();draw(0);setCount(0);}
  reset();
  el('drop').disabled=el('reset').disabled=false;
  el('drop').onclick=()=>drop(8);
  el('reset').onclick=reset;
  canvas.onclick=e=>{const r=canvas.getBoundingClientRect();drop((e.clientX-r.left)*16/r.width);};
  if(!extra)requestAnimationFrame(function tick(t){if(t-last>14){const n=w.tick(Number(el('tilt').value));draw(n);setCount(n);last=t;}requestAnimationFrame(tick);});
} catch(e){
  status.textContent='Could not load the physics build.';
  console.error(e);
}
