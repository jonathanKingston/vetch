import {forPoints,labels,openMode,seededPoints,validBox} from './engine.mjs';
const $=id=>document.getElementById(id), mode=$('engine'), size=$('size'), status=$('status'), canvas=$('cloud'), cx=canvas.getContext('2d');
const fields=['left','top','right','bottom'].map($),initial=[54,61,135,143];
let points,ready,revision=0,rect=[...initial],anchor=null,raf=0;
const requested=new URL(location.href).searchParams;
for(const [id,label] of Object.entries(labels))mode.add(new Option(label,id));
if(Object.hasOwn(labels,requested.get('engine')))mode.value=requested.get('engine');
if(Array.from(size.options).some(v=>v.value===requested.get('points')))size.value=requested.get('points');
function fieldsFromRect(){rect.forEach((v,i)=>fields[i].value=v)}
function point(event){
 const a=canvas.getBoundingClientRect(),step=(v,start,len)=>Math.max(0,Math.min(255,Math.floor((v-start)/len*256)));
 return [step(event.clientX,a.left,a.width),step(event.clientY,a.top,a.height)];
}
function draw(ids){
 const selected=new Uint8Array(points.length/2);
 for(const i of ids)selected[i]=1;
 cx.fillStyle='#faf5e6';cx.fillRect(0,0,512,512);
 cx.fillStyle='#a8997e';
 for(let i=0;i<selected.length;i++)if(!selected[i])cx.fillRect(2*points[i*2],2*points[i*2+1],2,2);
 const [l,t,r,b]=rect;
 cx.fillStyle='#70435b20';cx.fillRect(2*l,2*t,2*(r-l+1),2*(b-t+1));
 cx.strokeStyle='#70435b';cx.lineWidth=2;cx.strokeRect(2*l+1,2*t+1,2*(r-l+1)-2,2*(b-t+1)-2);
 cx.fillStyle='#24443e';
 for(const i of ids)cx.fillRect(2*points[i*2],2*points[i*2+1],2,2);
}
function render(){
 if(!ready)return;
 const start=performance.now(),ids=ready.query(...rect),ms=performance.now()-start;
 draw(ids);
 status.textContent=`${ids.length.toLocaleString('en-GB')} of ${(points.length/2).toLocaleString('en-GB')} points selected · ${ms<0.1?'<0.1':ms.toFixed(1)} ms query`;
}
function schedule(){
 if(!raf)raf=requestAnimationFrame(()=>{raf=0;render()});
}
function updatePointer(event){
 const [x,y]=point(event);
 rect=[Math.min(anchor[0],x),Math.min(anchor[1],y),Math.max(anchor[0],x),Math.max(anchor[1],y)];
 fieldsFromRect();schedule();
}
canvas.addEventListener('pointerdown',e=>{if(anchor||e.button!==0)return;anchor=point(e);canvas.setPointerCapture(e.pointerId);updatePointer(e)});
canvas.addEventListener('pointermove',e=>{if(anchor&&canvas.hasPointerCapture(e.pointerId))updatePointer(e)});
canvas.addEventListener('pointerup',e=>{if(anchor&&canvas.hasPointerCapture(e.pointerId)){updatePointer(e);anchor=null}});
canvas.addEventListener('lostpointercapture',()=>{anchor=null});
$('rect').addEventListener('submit',event=>{
 event.preventDefault();
 const next=fields.map(field=>field.valueAsNumber);
 try{validBox(...next);rect=next;render()}catch(err){status.textContent=err.message}
});
$('reset').addEventListener('click',()=>{rect=[...initial];fieldsFromRect();render()});
const cache=new Map;
async function switchEngine(){
 const ticket=++revision, k=mode.value,n=Number(size.value);
 const url=new URL(location.href);url.searchParams.set('engine',k);url.searchParams.set('points',n);history.replaceState(null,'',url);
 ready=null;status.textContent='Preparing points…';
 try{
   if(!cache.has(k))cache.set(k,openMode(k).catch(err=>{cache.delete(k);throw err}));
   const engine=await cache.get(k);if(ticket!==revision)return;
   points=seededPoints(n);ready=forPoints(engine,points);render();
 }catch(err){if(ticket===revision)status.textContent=`Could not run this engine: ${err.message}`}
}
mode.addEventListener('change',switchEngine);size.addEventListener('change',switchEngine);fieldsFromRect();switchEngine();
