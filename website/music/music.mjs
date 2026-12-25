import {exampleTracks} from './example.mjs';
import {createLiveStage} from './live-stage.mjs';
import {createWaveformOverview} from './waveform-overview.mjs';
const $=s=>document.querySelector(s), tracks=[], timeline=$('#seek'), play=$('#play'), save=$('#export'), status=$('#status');
const overview=createWaveformOverview($('#overview'),{onSeek:seek});
const stage=createLiveStage($('#spectrum'));
let isExample=true;
let audio, position=0, beganAt=null, active=[], frame, mixAnalyser;
const duration=()=>Math.max(0,...tracks.map(t=>t.buffer.duration));
const seconds=()=>beganAt===null?position:normal(audio.currentTime-beganAt,duration());
const gain=t=>((tracks.some(x=>x.solo.checked)&&!t.solo.checked)||t.mute.checked)?0:10**(Number(t.gain.value)/20);
const bounds=t=>[Number(t.start.value),Number(t.end.value)];
const normal=(value,max)=>Math.max(0,Math.min(max,value));
function refresh(){
 const d=duration(), sec=seconds();
 timeline.max=d;timeline.value=sec;
 $('#time').value=sec.toFixed(2)+' / '+d.toFixed(2)+' s';
 play.disabled=timeline.disabled=save.disabled=d===0;
 overview.setPlayhead(sec);stage.update(mixAnalyser,beganAt!==null);
 $('#stage-state').textContent=beganAt!==null?'Playing':d?(isExample?'Example ready':'Mix ready'):'Add tracks';
}
function halt(){
 position=seconds();beganAt=null;
 cancelAnimationFrame(frame);
 for(const {node,amp} of active){try{node.stop()}catch{}node.disconnect();amp.disconnect();}
 mixAnalyser?.disconnect();mixAnalyser=null;
 active=[];play.textContent='Play';refresh();
}
function graph(ctx,when,offset,destination=ctx.destination){
 const nodes=[];
 for(const t of tracks){
  const [a,b]=bounds(t), start=Math.max(a,offset);
  if(start>=b)continue;
  const node=ctx.createBufferSource(),amp=ctx.createGain();
  node.buffer=t.buffer;amp.gain.value=gain(t);
  node.connect(amp);amp.connect(destination);
  node.start(when+start-offset,start,b-start);
  nodes.push({t,node,amp});
 }
 return nodes;
}
function tick(){if(seconds()>=duration())halt();else{refresh();frame=requestAnimationFrame(tick)}}
function begin(){
 if(position>=duration())position=0;
 const sync=audio.currentTime+.025;
 beganAt=sync-position;
 mixAnalyser=audio.createAnalyser();mixAnalyser.fftSize=1024;mixAnalyser.smoothingTimeConstant=.62;mixAnalyser.connect(audio.destination);
 active=graph(audio,sync,position,mixAnalyser);play.textContent='Pause';tick();
}
play.onclick=async()=>{
 if(beganAt!==null){halt();return;}
 if(!tracks.length)return;
 play.disabled=true;try{audio??=new AudioContext();await audio.resume();if(tracks.length)begin();}
 catch{status.textContent='Playback could not start.';}finally{refresh();}
};
function seek(value){const running=beganAt!==null;if(running)halt();position=normal(value,duration());if(running)begin();refresh();}
timeline.oninput=()=>seek(Number(timeline.value));
const expand=$('#expand');
expand.onclick=()=>{
 const expanded=expand.getAttribute('aria-pressed')!=='true';
 expand.setAttribute('aria-pressed',String(expanded));
 expand.textContent=expanded?'Shrink':'Expand';
 $('.music-page').classList.toggle('music-expanded',expanded);
};
function redraw(){
 overview.setLanes(tracks.map(t=>({label:t.label,buffer:t.buffer,trimStart:Number(t.start.value),trimEnd:Number(t.end.value),gain:10**(Number(t.gain.value)/20),muted:gain(t)===0})),duration());
}
function add(label,buffer){
 const el=$('#track').content.firstElementChild.cloneNode(true);
 const t={buffer,el,label,gain:el.querySelector('[data-gain]'),start:el.querySelector('[data-in]'),end:el.querySelector('[data-out]'),mute:el.querySelector('[data-mute]'),solo:el.querySelector('[data-solo]')};
 el.querySelector('h2').textContent=t.label;
 t.start.max=t.end.max=t.end.value=buffer.duration;
 [t.gain,t.mute,t.solo].forEach(input=>input.oninput=()=>{el.querySelector('output').value=t.gain.value+' dB';for(const x of active)x.amp.gain.setTargetAtTime(gain(x.t),audio.currentTime,.01);redraw();});
 const change=which=>{
  const running=beganAt!==null;if(running)halt();
  t.start.value=normal(Number(t.start.value),buffer.duration);
  t.end.value=normal(Number(t.end.value),buffer.duration);
  if(+t.start.value>+t.end.value){if(which===t.start)t.end.value=t.start.value;else t.start.value=t.end.value;}
  redraw();if(running)begin();refresh();
 };
 t.start.onchange=()=>change(t.start); t.end.onchange=()=>change(t.end);
 el.querySelector('[data-remove]').onclick=()=>{const running=beganAt!==null;if(running)halt();tracks.splice(tracks.indexOf(t),1);el.remove();position=Math.min(position,duration());if(running&&tracks.length)begin();redraw();refresh();};
 tracks.push(t);$('#tracks').append(el);
}
$('#files').onchange=async e=>{
 const files=Array.from(e.target.files);e.target.value='';if(!files.length)return;
 audio??=new AudioContext();status.textContent='Decoding audio…';
 let n=0; const failed=[];
 for(const file of files){
  if(tracks.length>=16||file.size>32*1024*1024){failed.push(file.name);continue;}
  try{const data=await audio.decodeAudioData(await file.arrayBuffer());if(data.duration>120)throw Error();if(isExample){halt();for(const t of tracks)t.el.remove();tracks.length=0;isExample=false;position=0;}
   add(file.name.replace(/\.[^.]+$/,''),data);n++;}catch{failed.push(file.name);}
 }
 redraw();refresh();status.textContent=n+' track'+(n===1?'':'s')+' added.'+(failed.length?' Could not open: '+failed.join(', '):'');
};
function encode(buffer){
 const count=buffer.numberOfChannels, length=buffer.length, raw=new ArrayBuffer(44+length*count*2), out=new DataView(raw);
 const str=(i,s)=>{for(let j=0;j<s.length;j++)out.setUint8(i+j,s.charCodeAt(j));};
 const u16=(i,v)=>out.setUint16(i,v,true), u32=(i,v)=>out.setUint32(i,v,true);
 str(0,'RIFF');u32(4,raw.byteLength-8);str(8,'WAVE');str(12,'fmt ');u32(16,16);u16(20,1);u16(22,count);u32(24,buffer.sampleRate);u32(28,buffer.sampleRate*count*2);u16(32,count*2);u16(34,16);str(36,'data');u32(40,raw.byteLength-44);
 const channel=Array.from({length:count},(_,i)=>buffer.getChannelData(i));
 let peak=0;for(const samples of channel)for(const x of samples)peak=Math.max(peak,Math.abs(x));
 const scale=Math.max(1,peak);
 for(let i=0;i<length;i++)for(let c=0;c<count;c++)out.setInt16(44+2*(i*count+c),Math.round(32767*channel[c][i]/scale),true);
 return {raw,scale};
}
save.onclick=async()=>{
 let d=duration();if(!d)return;
 save.disabled=true;
 try{
 const ctx=new OfflineAudioContext(2,Math.ceil(d*(audio?.sampleRate??48000)),audio?.sampleRate??48000);
 graph(ctx,0,0);
 const {raw,scale}=encode(await ctx.startRendering());
 const url=URL.createObjectURL(new Blob([raw],{type:'audio/wav'}));
 const a=document.createElement('a');a.href=url;a.download='remix.wav';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
 status.textContent=scale>1?'Exported WAV. Gain reduced to avoid clipping.':'Exported WAV.';
 }catch{status.textContent='Could not export the mix.';}finally{refresh();}
};
document.addEventListener('visibilitychange',()=>{if(!document.hidden && beganAt!==null && seconds()>=duration())halt();});

try{for(const [name,buffer] of exampleTracks())add(name,buffer);redraw();refresh();}catch{isExample=false;status.textContent='Example unavailable. Add audio to start.';}
