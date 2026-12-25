// One spectrum from the post-fader mix, including mute, solo and trim.
const reduce=matchMedia('(prefers-reduced-motion: reduce)');
export function createLiveStage(canvas){
 const ctx=canvas.getContext('2d');
 let analyser, bands=new Uint8Array(512), raf, last=-1;
 function paint(now){
  if(!ctx)return;
  const rect=canvas.getBoundingClientRect(),dpr=Math.min(2,devicePixelRatio||1),w=rect.width,h=rect.height;
  if(!w||!h)return;
  if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);
  // Update the static orientation less frequently when reduced motion is set.
  if(analyser&&(!reduce.matches||now-last>=125)){analyser.getByteFrequencyData(bands);last=now;}
  if(!analyser)bands.fill(0);
  canvas.dataset.signal=String(Math.max(...bands));
  const cx=w*.5,cy=h*.5,R=Math.min(h*.39,w*.405),rim=R*.78;
  ctx.lineWidth=1;ctx.strokeStyle='#416256';
  for(const scale of [.36,.67,1.15]){ctx.beginPath();ctx.arc(cx,cy,rim*scale,0,Math.PI*2);ctx.stroke();}
  ctx.strokeStyle='#32443e';ctx.beginPath();ctx.moveTo(18,cy);ctx.lineTo(w-18,cy);ctx.moveTo(cx,16);ctx.lineTo(cx,h-16);ctx.stroke();
  const gradient=ctx.createLinearGradient(cx-R,cy-R,cx+R,cy+R);
  gradient.addColorStop(0,'#a8e6bc');gradient.addColorStop(.51,'#f8d69d');gradient.addColorStop(1,'#e7afd6');
  const shade=ctx.createRadialGradient(cx,cy,R*.2,cx,cy,R*1.4);
  shade.addColorStop(0,'#1a2f26');shade.addColorStop(1,'#38685b');
  const N=192;
  ctx.beginPath();
  for(let k=0;k<=N;k++){
   const phase=(k===N?0:k)/N,angle=phase*Math.PI*2-Math.PI/2;
   // Cover the audible range on an approximately logarithmic axis.
   const bin=2**(phase*8.55)-1, lo=Math.floor(bin), fraction=bin-lo;
   const energy=(bands[lo]*(1-fraction)+bands[lo+1]*fraction)/255;
   const taper=Math.min(1,phase/.026,(1-phase)/.026);
   const radius=rim+Math.sin(phase*Math.PI*32)*R*.014+taper*energy*R*(reduce.matches?.22:.40);
   const x=cx+Math.cos(angle)*radius,y=cy+Math.sin(angle)*radius;
   if(k===0)ctx.moveTo(x,y);else ctx.lineTo(x,y);
  }
  ctx.closePath();ctx.fillStyle=shade;ctx.fill();ctx.lineWidth=w>480?3:2;ctx.strokeStyle=gradient;ctx.stroke();
 }
 function redraw(){cancelAnimationFrame(raf);raf=requestAnimationFrame(paint);}
 new ResizeObserver(redraw).observe(canvas);reduce.addEventListener('change',redraw);
 return {update(node,on){analyser=on?node:null;redraw();}};
}
