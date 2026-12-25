// SPDX-License-Identifier: AGPL-3.0-or-later
// Recorded bridge-pickup voice. Samples and attribution: ./SOURCE.txt.
const roots=[52,55,59,61,64,67], length=1.52;
const fresh=new WeakMap();
const use=new WeakMap();
const bankUrl=new URL('bridge-bank.wav',import.meta.url),takeUrl=new URL('live-take.wav',import.meta.url);
const takeCache=new WeakMap();
export function loadTake(context){
 if(!takeCache.has(context)){
  takeCache.set(context,fetch(takeUrl).then(r=>{
    if(!r.ok)throw Error('Guitar take unavailable');
    return r.arrayBuffer();
  }).then(b=>context.decodeAudioData(b)).catch(e=>{takeCache.delete(context);throw e;}));
 }
 return takeCache.get(context);
}
export function takeSpan(track,buffer){
 const begin=Math.min(buffer.duration-.03,Math.max(0,track.sampleStart??0));
 const end=Math.min(buffer.duration,Math.max(begin+.03,track.sampleEnd??buffer.duration));
 return {begin,duration:end-begin};
}
export function loadGuitar(context){
 if(!fresh.has(context)){
  const promise=fetch(bankUrl).then(r=>{
    if(!r.ok)throw Error('Recorded guitar bank unavailable');
    return r.arrayBuffer();
  }).then(b=>context.decodeAudioData(b)).catch(e=>{fresh.delete(context);throw e;});
  fresh.set(context,promise);
 }
 return fresh.get(context);
}
const curves=new Map();
export function pedalCurve(drive){
 if(!curves.has(drive)){
  const gain=1+drive*.093;
  curves.set(drive,Float32Array.from({length:1025},(_,i)=>{
   const x=(i-512)/512;
   return .81*Math.tanh(gain*(x+.13*x*x))+.12*Math.tanh(gain*.43*x);
  }));
 }
 return curves.get(drive);
}
export function guitarNote(context,buffer,track,cell,time,duration,out,{dry=false,continuous=false}={}){
 const pitch=track.pitch+cell.offset;
 const slot=roots.reduce((which,n,i)=>Math.abs(pitch-n)<Math.abs(pitch-roots[which])?i:which,0);
 const take=use.get(track)??0;use.set(track,1-take);
 const source=context.createBufferSource(),start=continuous?takeSpan(track,buffer).begin:(slot*2+take)*length;
 source.buffer=buffer;source.playbackRate.value=continuous?1:2**((pitch-roots[slot])/12);
 const flutter=dry||continuous?0:(track.warble??0)/100;
 if(flutter){
  const wobble=context.createOscillator(),depth=context.createGain();
  wobble.frequency.value=4.6;
  depth.gain.setValueAtTime(0,time);depth.gain.linearRampToValueAtTime(flutter*20,time+Math.min(duration*.52,.26));
  wobble.connect(depth).connect(source.detune);wobble.start(time);wobble.stop(time+duration+.035);
 }
 const gate=context.createGain();
 gate.gain.setValueAtTime(1,time);
 gate.gain.setValueAtTime(1,time+Math.max(.005,duration-.047));
 gate.gain.linearRampToValueAtTime(0,time+duration+(continuous?0:.025));
 const drive=Math.round(track.drive??0);
 if(dry){
   const gain=context.createGain();gain.gain.value=1.45;
   source.connect(gain).connect(gate);
 }else{
   const pickup=context.createBiquadFilter(),fuzz=context.createWaveShaper(),cab=context.createBiquadFilter(),bite=context.createBiquadFilter(),level=context.createGain();
   pickup.type='highpass';pickup.frequency.value=108;pickup.Q.value=.72;
   fuzz.oversample='4x';fuzz.curve=pedalCurve(drive);
   cab.type='lowpass';cab.frequency.value=1650+(track.tone??50)*39;cab.Q.value=.74;
   bite.type='peaking';bite.frequency.value=870+(track.buzz??0)*16;
   bite.gain.value=(track.buzz??0)*.055;bite.Q.value=.83;
   level.gain.value=1/(1+drive*.011);
   source.connect(pickup);
   if(drive>0)pickup.connect(fuzz).connect(bite);
   else pickup.connect(bite);
   bite.connect(cab).connect(level).connect(gate);
 }
 gate.connect(out);
 const limit=continuous?duration:Math.min(length-.01,(duration+.04)*source.playbackRate.value*1.016);
 source.start(time,start,limit);source.stop(time+duration+.045);
}
