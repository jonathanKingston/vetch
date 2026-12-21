import {compareSignals} from './experiment.mjs';
const by=id=>document.getElementById(id);
const c=by('city'),ctx=c.getContext('2d'), W=20,H=14,N=W*H,S=40;
const palettes=['#d3e8ee','#9fd7cf','#c8daea','#e0d8eb'];
let focus=6*W+5, active=false, running=false, timer, drag=null, last=-1, waiting=0;
const open=new Uint8Array(N);
const adj=(i,d)=>d===0?(i>=W?i-W:N):d===1?(i%W<W-1?i+1:N):d===2?(i<N-W?i+W:N):(i%W?i-1:N);
function controls(){
 const period=Number(by('cycle').value), percent=Number(by('green').value);
 by('flow-label').value=by('flow').value+'%';by('cycle-label').value=period+' ticks';by('green-label').value=percent+'%';
 return [period,Math.round(period*percent/100),Number(by('flow').value)];
}
try {
const res=await fetch('./traffic.wasm');if(!res.ok)throw Error('Wasm unavailable');
const bytes=await res.arrayBuffer();by('size').textContent=bytes.byteLength.toLocaleString()+' bytes raw';
const module=await WebAssembly.compile(bytes);
const {exports:k}=await WebAssembly.instantiate(module);
const road=new Uint8Array(k.memory.buffer,k.roads(),N), car=new Uint8Array(k.memory.buffer,k.cars(),N);
const signal=new Uint8Array(k.memory.buffer,k.signals(),N), age=new Uint16Array(k.memory.buffer,k.waits(),N);
const block=(x,y)=>y*W+x;
function mask(){
 for(let i=0;i<N;i++){
  let bits=0;
  if(open[i]){
   const east=(Math.floor(i/W)%4)<3, south=(i%W)%4<2;
   for(const d of [east?1:3,south?2:0]){
    const j=adj(i,d);
    // A boundary road may exit only in its permitted direction.
    if(j===N||open[j])bits|=1<<d;
   }
  }
  road[i]=bits;
 }
}
function initial(){
 open.fill(0);signal.fill(0);k.reset();waiting=0;
 for(const y of [3,6,10])for(let x=0;x<W;x++)open[block(x,y)]=1;
 for(const x of [5,10,15])for(let y=0;y<H;y++)open[block(x,y)]=1;
 for(const [x,y] of [[5,3],[10,3],[10,6],[15,6],[5,10],[15,10]])signal[block(x,y)]=1+((x+y)%2);
 mapDirty=true; mask(); render(); announce();
}
function announce(){by('cell').textContent=active?`Column ${focus%W+1}, row ${Math.floor(focus/W)+1}: ${open[focus]?'road':'block'}${signal[focus]?', signal '+signal[focus]:''}.`:''}
const base=document.createElement('canvas');base.width=c.width;base.height=c.height;
const ink=base.getContext('2d');
const roads='#3a5359', junction='#334b50', sidewalk='#577071';
const street=[0,1,2,3];
const noise=(x,y)=>((Math.imul(x+41,1597334677)^Math.imul(y+33,3812015801))>>>0)%97;
let mapDirty=true;
function mark(draw,x,y,w,h,r){draw.beginPath();draw.roundRect(x,y,w,h,r);draw.fill();}
function paintCity(){
 ink.fillStyle='#26383a';ink.fillRect(0,0,c.width,c.height);
 for(let i=0;i<N;i++){
  const col=i%W,row=Math.floor(i/W),x=col*S,y=row*S,seed=noise(col,row);
  if(open[i])continue;
  const river=col===16||col===17&&row>6||col===18&&row>10;
  const park=col>=1&&col<=4&&row>=7&&row<=9||col>=11&&col<=14&&row>=0&&row<=2;
  if(river){
   ink.fillStyle='#22414e';ink.fillRect(x,y,S,S);ink.fillStyle='#40616b';
   for(let n=0;n<3;n++)ink.fillRect(x+4+(seed+n*17)%24,y+9+n*10,7+(seed+n)%7,1);
   continue;
  }
  if(park){
   ink.fillStyle='#294741';ink.fillRect(x,y,S,S);ink.fillStyle='#456658';ink.fillRect(x+1,y+20,S-2,1);ink.fillRect(x+20,y+1,1,S-2);
   for(let n=0;n<5;n++){
    ink.fillStyle=['#36574d','#557466','#43675a'][n%3];ink.beginPath();
    ink.arc(x+5+(seed+n*19)%29,y+5+(seed+n*13)%29,2+(n+seed)%4,0,Math.PI*2);ink.fill();
   }
   continue;
  }
  ink.fillStyle=col>16?'#394b47':'#303f40';ink.fillRect(x+1,y+1,S-2,S-2);
  for(let n=0;n<3;n++){
   const bx=x+4+n*11,by=y+5+(seed+n*11)%10,bw=6+(seed+n)%4,bh=15+(seed+n*19)%14;
   ink.fillStyle='#202e31';ink.fillRect(bx+2,by+2,bw,bh);
   ink.fillStyle=['#52615b','#666b5d','#4a5b5d','#746d58'][(seed+n)%4];
   ink.fillRect(bx,by,bw,bh);
   ink.fillStyle='#87907a';ink.fillRect(bx+1,by+1,bw-2,1);
   for(let f=0;f<5;f++){
    ink.fillStyle=(seed+n*3+f)%4===0?'#f1c483':(seed+n*3+f)%3===0?'#aa9367':'#647678';
    ink.fillRect(bx+2,by+5+f*2,2,1);
   }
  }
 }
 for(let i=0;i<N;i++){
  if(!open[i])continue;
  const x=i%W*S,y=Math.floor(i/W)*S;
  for(const d of street){
   if(!open[adj(i,d)]&&!(road[i]&(1<<d)))continue;
   ink.fillStyle=sidewalk;
   if(d===0)ink.fillRect(x+11,y,18,20);if(d===1)ink.fillRect(x+20,y+11,20,18);
   if(d===2)ink.fillRect(x+11,y+20,18,20);if(d===3)ink.fillRect(x,y+11,20,18);
   ink.fillStyle=roads;
   if(d===0)ink.fillRect(x+12,y,16,20);if(d===1)ink.fillRect(x+20,y+12,20,16);
   if(d===2)ink.fillRect(x+12,y+20,16,20);if(d===3)ink.fillRect(x,y+12,20,16);
  }
  ink.fillStyle=junction;ink.fillRect(x+12,y+12,16,16);
  // Arrow remains below the car and separate from the signal marker.
  for(const d of street)if(road[i]&(1<<d)){
   const xx=x+[20,32,20,8][d],yy=y+[8,20,32,20][d];
   ink.save();ink.translate(xx,yy);ink.rotate(d*Math.PI/2);
   ink.strokeStyle='#a2b1a8';ink.lineWidth=1.25;ink.beginPath();
   ink.moveTo(-3,2);ink.lineTo(0,-2);ink.lineTo(3,2);ink.stroke();ink.restore();
  }
 }
 mapDirty=false;
}
function render(){
 const [p,g]=controls(), tick=k.clock();
 if(mapDirty)paintCity();
 ctx.drawImage(base,0,0);
 for(let i=0;i<N;i++){
  if(!open[i])continue;
  const x=i%W*S,y=Math.floor(i/W)*S;
  if(signal[i]){
   const ew=(tick+(signal[i]===2?Math.floor(p/2):0))%p<Math.max(1,Math.min(p-1,g));
   ctx.fillStyle='#142329';mark(ctx,x+25,y+3,12,12,2);
   ctx.fillStyle='#6af0ab';if(ew)ctx.fillRect(x+27,y+8,8,3);else ctx.fillRect(x+29,y+5,3,8);
  }
  if(car[i]){
   const ew=car[i]%2===0;
   const color=age[i]?'#ffc170':palettes[(i+car[i])%4];
   ctx.fillStyle='#132328';mark(ctx,x+(ew?11:15),y+(ew?15:11),ew?18:10,ew?10:18,3);
   ctx.fillStyle=color;mark(ctx,x+(ew?12:16),y+(ew?16:12),ew?16:8,ew?8:16,2);
   ctx.fillStyle='#f9f2d9';
   const d=car[i]-1;
   ctx.fillRect(x+[17,25,17,13][d],y+[13,17,25,17][d],ew?2:6,ew?6:2);
  }
 }
 if(active){
  ctx.strokeStyle='#0c1c20';ctx.lineWidth=5;ctx.strokeRect(focus%W*S+3,Math.floor(focus/W)*S+3,S-6,S-6);
  ctx.strokeStyle='#ffe3a9';ctx.lineWidth=2.5;ctx.strokeRect(focus%W*S+3,Math.floor(focus/W)*S+3,S-6,S-6);
 }
 by('tick').value=tick;by('count').value=car.reduce((sum,x)=>sum+Number(!!x),0);by('waiting').value=waiting;by('exits').value=k.crossed();
}
function tick(){waiting=k.step(...controls());render();}
function stop(){running=false;clearInterval(timer);by('play').textContent='Play';}
function update(i,tool){
 if(tool==='road')open[i]=1;
 else if(tool==='erase'){open[i]=0;signal[i]=0;car[i]=0;age[i]=0;}
 else if(open[i])signal[i]=(signal[i]+1)%3;
 mapDirty=true;mask();focus=i;active=true;render();announce();
}
function cell(e){
 const r=c.getBoundingClientRect();
 return block(Math.min(W-1,Math.max(0,Math.floor((e.clientX-r.left)*W/r.width))),
              Math.min(H-1,Math.max(0,Math.floor((e.clientY-r.top)*H/r.height))));
}
c.addEventListener('pointerdown',e=>{
 if(e.button!==0)return;
 c.setPointerCapture(e.pointerId);
 const tool=by('tool').value;drag=tool==='signal'?null:tool;last=cell(e);update(last,tool);
});
c.addEventListener('pointermove',e=>{if(drag!==null&&cell(e)!==last){last=cell(e);update(last,drag);}});
for(const event of ['pointerup','pointercancel','lostpointercapture'])c.addEventListener(event,()=>{drag=null;});
c.addEventListener('focus',()=>{active=true;render();announce();});
c.addEventListener('blur',()=>{active=false;render();announce();});
c.addEventListener('keydown',e=>{
 const moves={ArrowUp:0,ArrowRight:1,ArrowDown:2,ArrowLeft:3};
 if(e.key==='Enter'||e.key===' '){e.preventDefault();update(focus,by('tool').value);}
 else if(Object.hasOwn(moves,e.key)){e.preventDefault();const next=adj(focus,moves[e.key]);if(next<N){focus=next;render();announce();}}
});
for(const id of ['flow','cycle','green'])by(id).addEventListener('input',render);
by('step').onclick=()=>{stop();tick();};
by('reset').onclick=()=>{stop();initial();};
by('play').onclick=()=>{if(running){stop();return;}running=true;by('play').textContent='Pause';tick();timer=setInterval(tick,220);};
let comparisonEpoch=0;
function invalidateComparison(){
 comparisonEpoch++;by('comparison').hidden=true;by('comparison-status').textContent='';
}
for(const id of ['flow','cycle','green'])by(id).addEventListener('input',invalidateComparison);
c.addEventListener('pointerdown',invalidateComparison);
c.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' ')invalidateComparison();});
by('reset').addEventListener('click',invalidateComparison);
by('compare').onclick=async()=>{
 const epoch=++comparisonEpoch;
 const demand=controls(), roads=road.slice(), lights=signal.slice();
 by('comparison-status').textContent='Comparing…';
 try{
  const results=await compareSignals(async()=> (await WebAssembly.instantiate(module)).exports,roads,lights,demand);
  if(epoch!==comparisonEpoch)return;
  for(const [i,key] of ['sync','offset'].entries()){
   by(key+'-exits').textContent=results[i].exited;
   by(key+'-peak').textContent=results[i].peak;
   by(key+'-mean').textContent=results[i].mean.toFixed(1);
  }
  by('comparison').hidden=false;
  by('comparison-status').textContent='Comparison complete. Your simulation is unchanged.';
 }catch{
  if(epoch===comparisonEpoch)by('comparison-status').textContent='Could not run the comparison.';
 }
};
initial();for(const id of ['play','step','reset','compare'])by(id).disabled=false;by('status').textContent='';
}catch(error){by('status').textContent='Could not start the simulation.';throw error;}
