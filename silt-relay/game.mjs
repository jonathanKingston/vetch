// SPDX-License-Identifier: AGPL-3.0-or-later
const el=id=>document.getElementById(id);
const view=el('view'), ctx=view.getContext('2d',{alpha:false}), map=el('map'), mx=map.getContext('2d'), keys=new Set();
const fov=Math.PI/2.7, objects=[
 {x:2.5,y:2.5,name:'NORTH INTAKE',id:1},
 {x:6.5,y:8.5,name:'PUMP ROOM',id:2},
 {x:14.5,y:10.5,name:'TIDE GAUGE',id:3},
 {x:15.5,y:2.5,name:'SERVICE LIFT',id:4},
];
let core,cells=[], angle=-Math.PI/2, last=0, phase='title', tuning=0, tuneStart=0, needle=.5, message='', messageUntil=0, showMap=true, enabled=false, audio, clock='', shownHint='', shownMask=-1, lastFrame=0, lastWater=-1, lastAir=-1;
const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches;
const keep=(n,a,b)=>Math.max(a,Math.min(n,b));
const pattern=document.createElement('canvas');
const patternContext=pattern.getContext('2d',{alpha:false});
const fw=384;pattern.width=fw;pattern.height=176;
const pixels=patternContext.createImageData(fw,pattern.height);
const tileGrain=Float32Array.from({length:4096},(_,n)=>noise(n%64,(n/64)|0));
const format=s=>String(Math.floor(s/60)).padStart(2,'0')+':'+String(Math.floor(s%60)).padStart(2,'0');
function noise(x,y){let h=Math.imul(x+79,797381969)^Math.imul(y+117,13384949);h=Math.imul(h^(h>>>13),1597334677);return (h>>>0)/4294967295;}
const wall=(x,y)=>cells[y]?.[x]===35 || cells[y]?.[x]===undefined;
function ray(px,py,dir){
 const vx=Math.cos(dir),vy=Math.sin(dir);let x=Math.floor(px),y=Math.floor(py),hit=0,side=0;
 const sx=vx<0?-1:1,sy=vy<0?-1:1;
 const dx=Math.abs(1/vx),dy=Math.abs(1/vy);
 let a=(vx<0?px-x:x+1-px)*dx,b=(vy<0?py-y:y+1-py)*dy;
 for(let i=0;i<55;i++){
  if(a<b){hit=a;a+=dx;x+=sx;side=0;}else{hit=b;b+=dy;y+=sy;side=1;}
  if(wall(x,y))break;
 }
 const u=side?px+vx*hit:py+vy*hit;
 return {x,y,hit,side,u:u-Math.floor(u)};
}
function resize(){
 const r=view.getBoundingClientRect(), dpr=Math.min(devicePixelRatio||1,1.75);
 const w=Math.min(1560,Math.round(r.width*dpr)),h=Math.max(1,Math.round(w*r.height/r.width));
 if(w>0&&(view.width!==w||view.height!==h)){view.width=w;view.height=h;}
}
new ResizeObserver(resize).observe(view);
function sound(notes, dur=.2){
 if(!enabled)return;
 try{
 audio??=new AudioContext();audio.resume().catch(()=>{});
 notes.forEach((hz,i)=>{const o=audio.createOscillator(),g=audio.createGain();const t=audio.currentTime+i*.09;o.type=i?'sine':'triangle';o.frequency.value=hz;g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(.055,t+.022);g.gain.exponentialRampToValueAtTime(.0001,t+dur);o.connect(g).connect(audio.destination);o.start(t);o.stop(t+dur+.02);});
 }catch{}
}
function floorPaint(w,h,px,py,camera,horizon,focal,t,flood){
 const ph=pattern.height,col=pixels.data,co=Math.cos(camera),si=Math.sin(camera);
 const clock=reduce?0:t*.0012;
 const stamp=Math.round(flood*100);
 if(stamp!==displayedDepth){displayedDepth=stamp;depthCells=cells.map((row,y)=>row.map((_,x)=>core.depth(x,y)));}
 for(let j=0;j<ph;j++){
  const sy=horizon+(j+.5)*(h-horizon)/ph;
  const dist=.43*focal/Math.max(1,sy-horizon);
  const spread=dist*w/focal, sx=px+co*dist+si*spread*.5, sy0=py+si*dist-co*spread*.5;
  const ddx=-si*spread/fw,ddy=co*spread/fw;
  let x=sx,y=sy0;
  const darkness=keep(1.11/(1+dist*.26),.15,.9);
  for(let i=0;i<fw;i++,x+=ddx,y+=ddy){
   const q=(j*fw+i)*4,mx0=Math.floor(x),my0=Math.floor(y),u=x-mx0,v=y-my0;
   const hasCell=x>=0&&y>=0&&x<17&&y<15;
   const high=hasCell&&raisedCells[my0]?.[mx0];
   const wet=high?0:keep((depthCells[my0]?.[mx0]??0)+(my0%5===1?.18:.05),0,1);
   const grout=dist<10&&(u<.025||v<.025), line=dist<10&&(u>.94||v>.94);
   const grain=tileGrain[(((Math.floor(u*64)&63)+(Math.floor(v*64)&63)*64))]-.5;
   const checker=(mx0+my0)&1;
   const rail=high && (u<.11||v<.10||u>.89||v>.90) && dist<12;
   const puddle=wet*Math.max(0,Math.sin(x*3.4+y*17+clock)*.54+Math.sin(y*22-x*4-clock*1.5)*.27-.36);
   const ink=(grout?-.20:line?.087:0)+(checker?.055:-.04)+grain*.22;
   let rr=(64+48*ink)*darkness,gg=(52+45*ink)*darkness,bb=(59+58*ink)*darkness;
   rr+=wet*(9+95*puddle);gg+=wet*(15+125*puddle);bb+=wet*(29+140*puddle);
   if(rail){const stripe=(Math.floor((x+y)*12)&1)?1:.28;rr+=124*stripe*darkness;gg+=82*stripe*darkness;bb+=30*stripe*darkness;}
   col[q]=rr;col[q+1]=gg;col[q+2]=bb;col[q+3]=255;
  }
 }
 patternContext.putImageData(pixels,0,0);
 ctx.imageSmoothingEnabled=true;ctx.drawImage(pattern,0,horizon,w,h-horizon);
}
let raisedCells=[],depthCells=[],displayedDepth=-1;
function draw(t){
 const px=core.camera_x(),py=core.camera_y(),camera=phase==='title'?-2.39:angle;const w=view.width,h=view.height, horizon=h*.47, focal=w/(2*Math.tan(fov/2)), step=w>1000?3:2;
 if(!cells.length)return;
 const flood=core.flood();
 const sky=ctx.createLinearGradient(0,0,0,horizon);
 sky.addColorStop(0,'#130d1e');sky.addColorStop(.85,'#41293e');sky.addColorStop(1,'#4e3c4d');ctx.fillStyle=sky;ctx.fillRect(0,0,w,horizon);
 floorPaint(w,h,px,py,camera,horizon,focal,t,flood);
 const depths=[];
 for(let x=0;x<w;x+=step){
   const shift=Math.atan((x-w/2)/focal),o=ray(px,py,camera+shift);const z=Math.max(.045,o.hit*Math.cos(shift));depths.push(z);
   const high=Math.min(h*3,focal/z),top=horizon-high*.57;
   const light=Math.min(1,.23+1.65/(z*z+.8));
   const trim=o.u<.029||o.u>.977,grit=(noise(Math.floor(o.u*39)+o.x,o.y)-.5)*.10;
   const v=keep((light+grit)*(o.side?.75:1)*(trim?.53:1),0,1);
   const ribs=Math.max(.02, .10*Math.pow(Math.sin(o.u*Math.PI),2)), baseR=43+104*v,baseG=32+85*v,baseB=51+89*v;
   ctx.fillStyle='rgb('+[baseR,baseG,baseB].map(Math.floor).join(',')+')';ctx.fillRect(x,top,step+1,high);
   ctx.fillStyle='rgba(6,15,19,.56)';ctx.fillRect(x,top+high*.12,step+1,Math.max(1,high*.048));ctx.fillRect(x,top+high*.79,step+1,Math.max(1,high*.09));
   ctx.fillStyle='rgba(203,221,199,'+ribs+')';ctx.fillRect(x,top+high*.17,step+1,Math.max(1,high*.015));
   ctx.fillStyle='rgba(1,10,16,.37)';ctx.fillRect(x,top+high*.96,step+1,high*.045);
   const strip=(Math.floor(o.u*27)&1);
   if(strip){ctx.fillStyle='rgba(49,24,55,.14)';ctx.fillRect(x,top+high*.23,step+1,high*.53);}
   if(flood>.03){
     const f=top+high*(.98-flood*.49);
     ctx.fillStyle='rgba(43,87,108,'+(.18+flood*.21)+')';ctx.fillRect(x,f,step+1,high*.49*flood);
     ctx.fillStyle='rgba(165,196,191,'+(.20+flood*.23)+')';ctx.fillRect(x,f,step+1,Math.max(1,high*.0035));
   }
   if((o.x+o.y*3)%8===2 && o.u>.11 && o.u<.89){ctx.fillStyle='rgba(218,161,98,.23)';ctx.fillRect(x,top+high*.84,step+1,high*.04);}
   if((o.x*3+o.y)%7===0 && o.u>.18&&o.u<.82){
    ctx.fillStyle='rgba(235,179,98,'+Math.max(.07,v*.68)+')';ctx.fillRect(x,top+high*.26,step+1,Math.max(2,high*.026));
   }
 }
 const mask=core.relays();
 const sprites=objects.map(o=>{const dx=o.x-px,dy=o.y-py;return {...o,z:dx*Math.cos(camera)+dy*Math.sin(camera),l:-dx*Math.sin(camera)+dy*Math.cos(camera)};}).filter(o=>o.z>.10).sort((a,b)=>b.z-a.z);
 for(const o of sprites){
  const cx=w/2+focal*o.l/o.z, scale=Math.min(h*1.6,focal/o.z), sy=horizon+scale*.09;
  if(cx<-scale||cx>w+scale||o.z>(depths[Math.floor(keep(cx,0,w-1)/step)]??0)+.12)continue;
  const size=scale*(o.id===4?.30:.20), active=o.id===4?mask===7:(mask&(1<<(o.id-1)))!==0, pulse=reduce?0:.06*Math.sin(t*.003+o.id);
  const glow=ctx.createRadialGradient(cx,sy-size*.18,0,cx,sy-size*.18,size*1.64);
  glow.addColorStop(0,active?'rgba(132,227,177,.5)':'rgba(255,183,83,'+(.49+pulse)+')');glow.addColorStop(1,'transparent');
  ctx.fillStyle=glow;ctx.fillRect(cx-size*1.7,sy-size*1.9,size*3.4,size*3.4);
  const ripple=sy+size*.90;
  for(let k=0;k<6;k++){
   const f=k/5, shift=(reduce?0:Math.sin(t*.0017+k*1.27))*size*.08;
   ctx.fillStyle=active?'rgba(134,226,176,'+(.13-f*.10)+')':'rgba(247,174,99,'+(.15-f*.12)+')';
   ctx.fillRect(cx-size*(.30+f*.60)+shift,ripple+size*f*.40,size*(.60+f*1.2),Math.max(1,size*.018));
  }
  const ww=size*.9, hh=size*1.18, lx=cx-ww/2, ty=sy-hh*.56;
  const bevel=size*.12, color=active?'#b6f0d5':'#ffd18b';
  ctx.fillStyle='#0a0811';ctx.fillRect(lx+bevel,ty+bevel,ww,hh);
  const cabinet=ctx.createLinearGradient(lx,ty,lx+ww,ty+hh);
  cabinet.addColorStop(0,'#7e6872');cabinet.addColorStop(.28,'#483d4b');cabinet.addColorStop(.7,'#251c32');cabinet.addColorStop(1,'#2e293a');
  ctx.fillStyle=cabinet;ctx.fillRect(lx,ty,ww,hh);
  ctx.strokeStyle='#a08488';ctx.lineWidth=Math.max(1,size*.013);ctx.strokeRect(lx,ty,ww,hh);
  ctx.fillStyle='#978477';ctx.fillRect(lx+ww*.055,ty+hh*.05,ww*.89,hh*.08);
  ctx.fillStyle='#1b1025';ctx.fillRect(lx+ww*.10,ty+hh*.17,ww*.8,hh*.46);
  ctx.fillStyle='#443252';ctx.fillRect(lx+ww*.15,ty+hh*.22,ww*.7,hh*.10);
  ctx.fillStyle=color;ctx.shadowBlur=size*.11;ctx.shadowColor=color;ctx.fillRect(lx+ww*.18,ty+hh*.24,ww*.64,hh*.026);ctx.shadowBlur=0;
  const dialX=cx,dialY=ty+hh*.45,dr=size*.128;
  ctx.beginPath();ctx.arc(dialX,dialY,dr,Math.PI,0);ctx.strokeStyle='#dfbea2';ctx.lineWidth=Math.max(1,size*.015);ctx.stroke();
  for(let i=0;i<5;i++){
   const a=Math.PI+i*Math.PI/4;ctx.beginPath();ctx.moveTo(dialX+Math.cos(a)*dr*.76,dialY+Math.sin(a)*dr*.76);
   ctx.lineTo(dialX+Math.cos(a)*dr,dialY+Math.sin(a)*dr);ctx.stroke();
  }
  const hand=active?5.2:3.55+(reduce?0:.27*Math.sin(t*.003+o.id));
  ctx.beginPath();ctx.moveTo(dialX,dialY);ctx.lineTo(dialX+Math.cos(hand)*dr*.83,dialY+Math.sin(hand)*dr*.83);ctx.strokeStyle=color;ctx.stroke();
  ctx.fillStyle='#100c18';ctx.fillRect(lx+ww*.19,ty+hh*.70,ww*.62,hh*.14);
  for(let j=0;j<3;j++){ctx.fillStyle=j===0?color:'#76586a';ctx.beginPath();ctx.arc(lx+ww*(.31+j*.19),ty+hh*.77,size*.034,0,Math.PI*2);ctx.fill();}
  ctx.fillStyle='#100915';ctx.fillRect(lx+ww*.12,ty+hh,ww*.12,hh*.08);ctx.fillRect(lx+ww*.75,ty+hh,ww*.12,hh*.08);
  for(const fx of [.08,.92])for(const fy of [.09,.92]){ctx.fillStyle='#b49796';ctx.beginPath();ctx.arc(lx+ww*fx,ty+hh*fy,Math.max(.5,size*.018),0,Math.PI*2);ctx.fill();}
  if(size>24){ctx.fillStyle='#e2e9cf';ctx.font=Math.max(7,Math.floor(size*.135))+'px monospace';ctx.textAlign='center';ctx.fillText(o.name,cx,sy-size*.68);}
 }
 const fade=ctx.createRadialGradient(w*.53,h*.45,h*.07,w*.5,h*.52,w*.63);
 fade.addColorStop(0,'rgba(13,4,24,0)');fade.addColorStop(.72,'rgba(19,8,26,.23)');fade.addColorStop(1,'rgba(12,4,24,.88)');
 ctx.fillStyle=fade;ctx.fillRect(0,0,w,h);
 const depth=core.depth(Math.floor(px),Math.floor(py));
 if(depth>.25){
  const up=h*(.98-depth*.47), wash=ctx.createLinearGradient(0,up,0,h);
  wash.addColorStop(0,'rgba(84,176,191,.08)');wash.addColorStop(1,'rgba(40,97,133,'+(depth*.52)+')');
  ctx.fillStyle=wash;ctx.fillRect(0,up,w,h-up);
  ctx.beginPath();for(let x=0;x<=w;x+=14){const sy=up+Math.sin(x*.022+(reduce?0:t*.0019))*4;if(x===0)ctx.moveTo(x,sy);else ctx.lineTo(x,sy);}
  ctx.strokeStyle='rgba(184,229,216,'+(depth*.36)+')';ctx.lineWidth=1.5;ctx.stroke();
 }
 if(core.air()<.35&&phase!=='title'){ctx.fillStyle='rgba(108,34,72,'+(.35-core.air())*.45+')';ctx.fillRect(0,0,w,h);}

}
function drawMap(){
 if(!showMap||phase==='title'||phase==='won'||phase==='lost')return;
 mx.clearRect(0,0,170,150);
 for(let y=0;y<15;y++)for(let x=0;x<17;x++){
   if(wall(x,y))mx.fillStyle='#634e70';
   else if(raisedCells[y][x])mx.fillStyle='#b7996c';
   else if(core.flood()>0)mx.fillStyle='rgba(87,150,180,'+(core.depth(x,y)*.61)+')';
   else continue;
   mx.fillRect(x*10+1,y*10+1,9,9);
 }
 for(const o of objects){mx.fillStyle=o.id===4?(core.relays()===7?'#9cf2b3':'#a6afad'):core.relays()&(1<<(o.id-1))?'#9cf2b3':'#ffcb78';mx.fillRect(o.x*10-2,o.y*10-2,5,5);}
 mx.fillStyle='#f5f0de';mx.beginPath();mx.arc(core.camera_x()*10,core.camera_y()*10,3,0,Math.PI*2);mx.fill();
 mx.strokeStyle='#f5f0de';mx.beginPath();mx.moveTo(core.camera_x()*10,core.camera_y()*10);mx.lineTo(core.camera_x()*10+Math.cos(angle)*8,core.camera_y()*10+Math.sin(angle)*8);mx.stroke();
}
function toast(text){message=text;messageUntil=performance.now()+2100;}
const use=()=>{
 if(phase==='play'){
  const near=core.vicinity();if(!near){toast('Move closer to an amber relay.');return;}
  if(near===4){
   if(core.interact(4,1)!==2){toast('The lift needs all three relays.');return;}
   phase='won';el('hud').hidden=true;el('touch').hidden=true;el('finish').hidden=false;
   const time=core.elapsed();let suffix='';
   try{const old=Number(localStorage.getItem('silt-best'));if(!old||time<old){localStorage.setItem('silt-best',String(time));suffix=' · New best';}}catch{}
   el('finish-title').textContent='Above water.';el('finish-code').textContent='STATION 04 / SIGNAL RESTORED';
   el('result').textContent='All three relays restored · '+format(time)+suffix;el('again').focus();sound([220,330,440,550],.55);return;
  }
  if(core.relays()&(1<<(near-1))){toast('This relay is already online.');return;}
  tuning=near;tuneStart=performance.now();needle=0;el('needle').classList.remove('ok');el('needle').style.left='0%';phase='tune';el('tune').hidden=false;sound([270]);
 }else if(phase==='tune'){
  const easy=el('steady').checked, ok=Math.abs(needle-.5)<(easy?.13:.065);
  if(core.interact(tuning,ok?1:0)===1){phase='play';el('tune').hidden=true;toast(core.relays()===7?'All relays online. Find the service lift.':objects[tuning-1].name+' online.');sound([330,495,660],.4);}
  else{toast('Missed. Try the next pass.');sound([135],.17);}
 }
};
function toggleMap(){showMap=!showMap;el('map-toggle').setAttribute('aria-pressed',String(showMap));map.hidden=!showMap;el('map-key').hidden=!showMap;}
function start(){
 if(!core)return;core.reset();angle=-Math.PI/2;phase='play';shownMask=-1;lastWater=-1;lastAir=-1;message='';messageUntil=0;keys.clear();
 el('finish').hidden=true;el('start').hidden=true;el('tune').hidden=true;el('hud').hidden=false;el('touch').hidden=!matchMedia('(any-pointer: coarse)').matches;
 view.focus({preventScroll:true});sound([165,220],.4);
}
window.addEventListener('blur',()=>keys.clear());
document.addEventListener('keydown',e=>{
 const k=e.key.toLowerCase();
 if((phase==='play'||phase==='tune')&& !['BUTTON','INPUT'].includes(e.target.tagName)){
  if(['w','a','s','d','arrowleft','arrowright','arrowup','arrowdown','e','m','escape'].includes(k))e.preventDefault();
  keys.add(k);
  if(!e.repeat&&k==='e')use();if(!e.repeat&&k==='m')toggleMap();
  if(!e.repeat&&k==='escape'&&phase==='tune'){phase='play';el('tune').hidden=true;}
 }
});
document.addEventListener('keyup',e=>keys.delete(e.key.toLowerCase()));
let drag=null;
view.addEventListener('pointerdown',e=>{if(phase!=='play')return;drag=e.clientX;view.setPointerCapture(e.pointerId);});
view.addEventListener('pointermove',e=>{if(drag===null||phase!=='play')return;angle+=(e.clientX-drag)*.009;drag=e.clientX;});
for(const ev of ['pointerup','pointercancel','lostpointercapture'])view.addEventListener(ev,()=>{drag=null;});
document.querySelectorAll('[data-hold]').forEach(b=>{
 b.addEventListener('pointerdown',e=>{e.preventDefault();b.setPointerCapture(e.pointerId);keys.add(b.dataset.hold);});
 for(const ev of ['pointerup','pointercancel','lostpointercapture'])b.addEventListener(ev,()=>keys.delete(b.dataset.hold));
});
el('enter').addEventListener('click',start);el('again').addEventListener('click',start);el('use').addEventListener('click',use);el('map-toggle').addEventListener('click',toggleMap);
el('sound').addEventListener('click',()=>{enabled=!enabled;el('sound').setAttribute('aria-pressed',String(enabled));el('sound').textContent=enabled?'Sound on':'Sound off';if(enabled)sound([180,240]);});
function frame(now){
 requestAnimationFrame(frame);
 if(now-lastFrame<1000/45)return;lastFrame=now;
 const dt=keep((now-(last||now))/1000,0,.05);last=now;
 if(phase==='play'||phase==='tune'){
  if(phase==='play'){
   angle+=((keys.has('arrowright')?1:0)-(keys.has('arrowleft')?1:0))*dt*2.05;
   let f=Number(keys.has('w')||keys.has('arrowup'))-Number(keys.has('s')||keys.has('arrowdown'));
   let l=Number(keys.has('d'))-Number(keys.has('a'));const len=Math.hypot(f,l)||1;f/=len;l/=len;
   core.step(f*Math.cos(angle)-l*Math.sin(angle),f*Math.sin(angle)+l*Math.cos(angle),dt);
  }else{
   core.step(0,0,dt);
   const speed=el('steady').checked?2400:1510;
   needle=.5+.49*Math.sin((now-tuneStart)/speed*Math.PI*2-Math.PI/2);
   el('needle').style.left=(needle*100).toFixed(2)+'%';
   el('tune').querySelector('.track').classList.toggle('easy',el('steady').checked);
   el('needle').classList.toggle('ok',Math.abs(needle-.5)<(el('steady').checked?.13:.065));
  }
  if(core.failed()){
   phase='lost';el('hud').hidden=true;el('touch').hidden=true;el('finish').hidden=false;
   el('finish-title').textContent='Out of air.';el('finish-code').textContent='STATION 04 / CONTACT LOST';
   el('result').textContent='The lower passages flooded. Gold squares on the map mark raised ground where you can catch your breath.';
   el('again').focus();sound([152,111,82],.62);return;
  }
  const air=Math.round(core.air()*100),water=Math.round(core.flood()*100);
  if(air!==lastAir){
   el('air-readout').textContent='Air '+air+'%';el('air-meter').value=air;
   el('air-meter').parentElement.classList.toggle('warning',air<70);
   el('air-meter').parentElement.classList.toggle('danger',air<32);lastAir=air;
  }
  if(water!==lastWater){
   el('water-readout').textContent=water?'Flood '+water+'%':'Tide stable';
   if(lastWater===0&&water>0){toast('Water is rising. Gold squares mark raised ground.');sound([180,150,180],.36);}
   lastWater=water;
  }
  const time=format(core.elapsed());if(time!==clock){el('clock').textContent=time;clock=time;}
  const mask=core.relays();
  if(mask!==shownMask){
   const lights=el('relay-lights');lights.querySelectorAll('i').forEach((i,n)=>i.classList.toggle('on',Boolean(mask&(1<<n))));
   lights.setAttribute('aria-label',[1,2,4].filter(i=>mask&i).length+' of 3 relays restored');shownMask=mask;
  }
  const near=core.vicinity(), hint=now<messageUntil?message:air<40&&phase==='play'?'Low air. Reach raised ground.':phase==='tune'?'Press E or Use to confirm.':near===4?'E / Use · Call the lift':near&&!(mask&(1<<(near-1)))?'E / Use · Tune '+objects[near-1].name:mask===7?'Find the service lift.':'Find an amber relay.';
  if(shownHint!==hint){el('hint').textContent=hint;shownHint=hint;}
 }
 draw(now);drawMap();
}
try{
 const response=await fetch(new URL('relay.wasm',import.meta.url));if(!response.ok)throw Error('Cannot load game state');
 const {instance}=await WebAssembly.instantiate(await response.arrayBuffer());core=instance.exports;
 cells=Array.from({length:15},(_,y)=>Array.from({length:17},(_,x)=>core.tile(x,y)));
 raisedCells=Array.from({length:15},(_,y)=>Array.from({length:17},(_,x)=>core.raised(x,y)));
 el('load').textContent='Keyboard, drag to look, or touch controls.';el('enter').disabled=false;
 resize();requestAnimationFrame(frame);
}catch(e){el('load').textContent='The station could not load. Try refreshing.';console.error(e);}
