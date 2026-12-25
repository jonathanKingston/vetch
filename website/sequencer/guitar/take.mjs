// SPDX-License-Identifier: AGPL-3.0-or-later
import {createWaveformOverview} from '../../music/waveform-overview.mjs';
import {pedalCurve} from './voice.mjs';
const $=id=>document.getElementById(id);
const overview=createWaveformOverview($('take-waveform'),{onSeek:seek});
let context, buffer, loading, playhead=0, started=0, source, graph, request=0, ticket=0, dry=false;
const note=t=>$('take-status').textContent=t;
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
const val=id=>Number($(id).value);
const at=()=>source?clamp(context.currentTime-started,0,buffer.duration):playhead;
async function load(){
 context??=new AudioContext();
 await context.resume();
 if(!loading)loading=fetch('./live-take.wav').then(r=>{if(!r.ok)throw Error();return r.arrayBuffer();}).then(b=>context.decodeAudioData(b)).then(b=>{
  buffer=b;$('seek').max=b.duration;$('seek').disabled=$('restart').disabled=false;
  overview.setLanes([{label:'Continuous guitar take',buffer:b}],b.duration);
  return b;
 }).catch(e=>{loading=null;throw e;});
 return loading;
}
function build(){
 const input=context.createGain(), dryGain=context.createGain(), processed=context.createGain();
 const hp=context.createBiquadFilter(), pedal=context.createWaveShaper(), body=context.createBiquadFilter(), cab=context.createBiquadFilter();
 const out=context.createGain(), delayed=context.createDelay(.7), feedback=context.createGain(), echoGain=context.createGain(), damp=context.createBiquadFilter();
 hp.type='highpass';hp.frequency.value=98;hp.Q.value=.65;
 pedal.oversample='4x';body.type='peaking';body.frequency.value=1120;body.Q.value=.78;body.gain.value=4.3;
 cab.type='lowpass';cab.Q.value=.58;damp.type='lowpass';damp.frequency.value=2200;
 out.gain.value=.74;
 input.connect(dryGain).connect(out);
 input.connect(hp).connect(pedal).connect(body).connect(cab).connect(processed).connect(out);
 processed.connect(delayed);delayed.connect(echoGain).connect(out);delayed.connect(damp).connect(feedback).connect(delayed);
 out.connect(context.destination);
 return {input,dryGain,processed,pedal,cab,out,delayed,feedback,echoGain};
}
function apply(first=false){
 const drive=val('drive'),tone=val('tone'),echo=val('echo'),delay=val('delay');
 for(const [k,v] of Object.entries({drive,tone,echo,delay}))$(k+'-v').value=v+(k==='delay'?' ms':'%');
 if(!graph)return;
 const {dryGain,processed,pedal,cab,delayed,feedback,echoGain}=graph;
 if(graph.drive!==drive){pedal.curve=null;pedal.curve=pedalCurve(drive);graph.drive=drive;}
 const t=context.currentTime;
 const set=(p,v)=>first?p.setValueAtTime(v,t):p.setTargetAtTime(v,t,.021);
 set(dryGain.gain,dry?.97:0);set(processed.gain,dry?0:.73/(1+drive*.022));
 set(cab.frequency,1450+tone*46);set(delayed.delayTime,delay/1000);
 set(feedback.gain,dry?0:echo*.006);set(echoGain.gain,dry?0:echo*.009);
}
function paint(){
 const position=at();$('seek').value=position;
 $('position').value=position.toFixed(2)+' s';overview.setPlayhead(position);
 if(source)request=requestAnimationFrame(paint);
}
function stop(){
 if(!source)return;
 playhead=at();
 const s=source,g=graph;source=null;graph=null;
 s.onended=null;s.stop();g.out.gain.setTargetAtTime(0,context.currentTime,.004);setTimeout(()=>g.out.disconnect(),30);
 cancelAnimationFrame(request);$('play').textContent='Play';paint();
}
function start(){
 if(playhead>=buffer.duration-.015)playhead=0;
 graph=build();apply(true);source=context.createBufferSource();source.buffer=buffer;source.connect(graph.input);
 const s=source,g=graph;started=context.currentTime-playhead;
 s.onended=()=>{if(source!==s)return;source=null;graph=null;playhead=buffer.duration;g.out.gain.setTargetAtTime(0,context.currentTime,.11);setTimeout(()=>g.out.disconnect(),950);$('play').textContent='Play';paint();note('Take finished.');};
 s.start(0,playhead);$('play').textContent='Pause';note('Playing the original take.');
 paint();
}
function seek(seconds){
 if(!buffer)return;
 const running=!!source;stop();playhead=clamp(seconds,0,buffer.duration);
 if(running&&playhead<buffer.duration-.01)start();else paint();
}
$('play').onclick=async()=>{
 if(source){stop();note('Paused.');return;}
 const current=++ticket;$('play').disabled=true;
 try{await load();if(current===ticket)start();}
 catch{note('Could not load or play the guitar take. Try again.');}
 finally{$('play').disabled=false;}
};
$('restart').onclick=()=>seek(0);
$('seek').oninput=()=>seek(val('seek'));
$('dry').onclick=()=>{dry=!dry;$('dry').setAttribute('aria-pressed',String(dry));$('dry').textContent=dry?'Dry signal on':'Dry signal';apply();};
for(const k of ['drive','tone','echo','delay'])$(k).oninput=()=>apply();
