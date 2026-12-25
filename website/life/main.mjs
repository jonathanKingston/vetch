import {labels,loadEngine,evolve,draw} from './engine.mjs';
const $=id=>document.getElementById(id);
const board=$('board'),ctx=board.getContext('2d'), mode=$('mode'), size=$('size'), pattern=$('pattern'), seed=$('seed'), status=$('status'), run=$('run'), step=$('step');
const cells={glider:[[1,0],[2,1],[0,2],[1,2],[2,2]],blinker:[[0,1],[1,1],[2,1]],block:[[0,0],[1,0],[0,1],[1,1]],empty:[]};
let w,h,front,back,generation,kernel,timer,request=0,focus=null;
const engines=Object.create(null);
function render(){
 draw(ctx,front,w,h,focus);
 $('generation').value=generation;
 let n=0;for(const c of front)n+=c;$('population').value=n;
 $('cursor').textContent=focus?'Cell '+(focus[0]+1)+', '+(focus[1]+1)+': '+(front[focus[1]*w+focus[0]]?'live':'dead'):'';
}
function pause(){clearInterval(timer);timer=undefined;run.textContent='Run'}
function reset(){
 pause();[w,h]=size.value.split('x').map(Number);board.width=w*12;board.height=h*12;
 front=new Uint8Array(w*h);back=new Uint8Array(w*h);generation=0;focus=null;
 if(pattern.value==='random'){
  let n=((Number(seed.value)||0)>>>0);seed.value=n;
  for(let i=0;i<front.length;i++){n=(Math.imul(n,1664525)+1013904223)>>>0;front[i]=(n>>>24)<76?1:0;}
 }else{
  const at=Math.floor(w/2)-1+(Math.floor(h/2)-1)*w;for(const [x,y] of cells[pattern.value])front[at+x+y*w]=1;
 }
 render();
}
function advance(){
 if(!kernel)return;
 try{evolve(kernel,front,back,w,h)}catch{pause();run.disabled=step.disabled=true;status.textContent='The engine stopped without advancing the board. Choose an engine to continue.';kernel=null;return}
 [front,back]=[back,front];generation++;render();
}
function start(){if(!kernel)return;run.textContent='Pause';timer=setInterval(advance,Number($('speed').value));}
async function choose(){
 const current=++request,key=mode.value,wasRunning=Boolean(timer);pause();kernel=null;run.disabled=step.disabled=true;status.textContent='Loading '+labels[key]+'…';
 const url=new URL(location.href);if(key==='js')url.searchParams.delete('mode');else url.searchParams.set('mode',key);history.replaceState(null,'',url);
 const pending=engines[key]??=loadEngine(key);
 try{
  const picked=await pending;if(current!==request)return;
  kernel=picked;run.disabled=step.disabled=false;status.textContent=labels[key]+' ready.';
  if(wasRunning)start();
 }catch{if(engines[key]===pending)delete engines[key];if(current===request)status.textContent='Could not load this engine. Choose another engine to keep the board.'}
}
function toggle(x,y){const i=y*w+x;front[i]^=1;render();}
board.addEventListener('click',e=>{
 const r=board.getBoundingClientRect();const x=Math.floor((e.clientX-r.left)*w/r.width),y=Math.floor((e.clientY-r.top)*h/r.height);
 if(x>=0&&x<w&&y>=0&&y<h){focus=[x,y];toggle(x,y);}
});
board.addEventListener('focus',()=>{focus??=[0,0];render()});
board.addEventListener('blur',()=>{focus=null;render()});
board.addEventListener('keydown',e=>{
 const move={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key];
 if(!(move||e.key===' '||e.key==='Enter'))return;e.preventDefault();focus??=[0,0];
 if(move){focus=[Math.min(w-1,Math.max(0,focus[0]+move[0])),Math.min(h-1,Math.max(0,focus[1]+move[1]))];render()}
 else toggle(...focus);
});
run.addEventListener('click',()=>timer?pause():start());
step.addEventListener('click',()=>{pause();advance()});
$('reset').addEventListener('click',reset);
$('clear').addEventListener('click',()=>{pattern.value='empty';reset()});
for(const el of [pattern,size,seed])el.addEventListener('change',reset);
$('speed').addEventListener('change',()=>{if(timer){pause();start()}});
mode.addEventListener('change',choose);reset();
const key=new URL(location.href).searchParams.get('mode');if(Object.hasOwn(labels,key))mode.value=key;choose();
