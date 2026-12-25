import {loadClock as loadClockBuild} from './clock/clock-loader.mjs';
import {createWaveformOverview} from '../music/waveform-overview.mjs';
import {loadGuitar, loadTake, takeSpan, guitarNote} from './guitar/voice.mjs?v=2';
import {sampleBuffer, stashSample, restoreSample} from './samples.mjs';
const $=id=>document.getElementById(id);
const types={'guitar-take':'Continuous guitar take','guitar-di':'Recorded electric guitar',sample:'Local audio sample','string-fuzz':'Plucked string fuzz',fuzz:'Dark amp buzz',grit:'Overdriven strings',lead:'Detuned saw',bass:'Square bass',pluck:'Triangle pluck',sine:'Sine',kick:'Kick',snare:'Snare',hat:'Hi-hat'};
const percussion=new Set(['kick','snare','hat']);
const storageKey='vetch-sequencer-v1';
const mod=(x,n)=>(x%n+n)%n;
const limit=(x,min,max,fallback)=>Number.isFinite(Number(x))?Math.min(max,Math.max(min,Number(x))):fallback;
const notes=['C','C♯','D','E♭','E','F','F♯','G','G♯','A','B♭','B'];
const nameOf=n=>notes[mod(n,12)]+(Math.floor(n/12)-1);
function instrument(kind,name,pitch,level,tone,decay,pattern=[],drive=0,echo=0,delay=215,buzz=0){
  return {kind,name,pitch,level,tone,decay,drive,echo,delay,buzz,sweep:0,warble:0,steps:Array.from({length:16},(_,i)=>{
    const cell=pattern.find(x=>x[0]===i);return {on:!!cell,offset:cell?.[1]??0,accent:!!cell?.[2]};
  })};
}
function initial(){
  return {tempo:136,swing:9,tracks:[
    instrument('lead','Wire lead',69,59,71,165,[[0,0,1],[3,7],[6,5,1],[8,12],[11,10],[14,5]]),
    instrument('bass','Pulse bass',45,64,42,175,[[0,0,1],[2,0],[4,0],[6,3],[8,5,1],[10,5],[12,7],[14,3]]),
    instrument('kick','Kick',36,81,62,220,[[0,0,1],[4,0,1],[8,0,1],[12,0,1]]),
    instrument('snare','Snare',38,54,61,175,[[4,0,1],[12,0,1],[15,0]]),
    instrument('hat','Hi-hat',42,39,75,78,[[2,0],[6,0],[9,0],[10,0,1],[14,0],[15,0]]),
  ]};
}
function garage(){
  return {tempo:135,swing:5,tracks:[
    instrument('grit','Ragged guitar',52,73,53,325,[[0,0,1],[3,0],[5,3,1],[8,5,1],[11,3],[13,7,1]],78),
    instrument('grit','Feedback',67,27,66,215,[[2,0],[6,-2],[9,2],[14,-5,1]],63),
    instrument('bass','Floor bass',40,76,37,220,[[0,0,1],[2,0],[4,0],[6,3],[8,5,1],[10,5],[12,3],[14,7]],36),
    instrument('kick','Kick',36,82,44,210,[[0,0,1],[4,0],[8,0,1],[12,0]],23),
    instrument('snare','Room snare',38,65,54,220,[[4,0,1],[12,0,1],[15,0]],27),
    instrument('hat','Hi-hat',42,43,72,91,[[2,0],[6,0],[10,0,1],[14,0],[15,0]],12),
  ]};
}
function echoBuzz(){
  // Match broad timing and tone, not the reference melody or the recording.
  const fuzz=instrument('string-fuzz','Plucked echo fuzz',69,73,58,520,[[0,0,1],[3,-4],[6,-2,1],[9,-5]],58,49,410,34);
  fuzz.sweep=74;fuzz.warble=68;
  const bass=instrument('bass','Low pulse',45,25,22,555,[[0,0],[4,0],[8,0],[12,0]],9,0,410,0);
  const kick=instrument('kick','Kick',36,75,48,167,[[0,0,1],[4,0],[8,0],[12,0]]);
  const snare=instrument('snare','Snare',38,48,56,130,[[4,0],[12,0]],12);
  const hat=instrument('hat','Hi-hat',42,27,48,74,[[2,0],[6,0],[10,0],[14,0]]);
  for(const x of [kick,snare,hat])x.enter=3;
  fuzz.width=9;fuzz.damp=2140;
  return {tempo:110,swing:0,tracks:[fuzz,bass,kick,snare,hat]};
}
// Original pitches, note placements and rhythm. No imported audio.
function fuzzRoom(){
  const lead=instrument('string-fuzz','Fuzz lead',73,79,49,690,[
    [0,0,1], [5,5], [8,2,1], [13,7],
  ],77,31,297,52);
  // Leave the opening scoop audible but let the note settle before wobbling.
  lead.sweep=57;lead.warble=75;
  const answer=instrument('string-fuzz','Fuzz answer',73,59,38,410,[
    [3,-3], [10,4,1],
  ],65,23,394,46);
  answer.sweep=64;answer.warble=57;answer.enter=2;
  const bass=instrument('bass','Low drone',43,36,16,830,[
    [0,0,1], [8,0],
  ],13,0,297,0);
  const pulse=instrument('kick','Muted kick',36,37,17,180,[
    [0,0,1], [8,0],
  ]);
  const kick=instrument('kick','Live kick',36,67,33,188,[
    [0,0,1], [4,0], [8,0], [12,0], [15,0],
  ],9);
  const snare=instrument('snare','Room snare',38,45,32,149,[
    [4,0,1], [12,0,1],
  ],12);
  const hats=instrument('hat','Offbeat hats',42,28,37,105,[
    [2,0], [6,0,1], [10,0], [13,0], [14,0,1],
  ]);
  for(const track of [kick,snare,hats])track.enter=5;
  return {tempo:151,swing:3,tracks:[lead,answer,bass,pulse,kick,snare,hats]};
}

function bridgePickup(){
  // An original pattern played from individually recorded guitar notes.
  const riff=instrument('guitar-di','Recorded electric guitar',55,72,65,580,[
    [0,0,1],[4,-3],[9,4,1],[13,2],
  ],79,49,398,51);
  riff.warble=22;riff.damp=2080;riff.width=16;
  const bass=instrument('bass','Low pulse',43,31,18,420,[[0,0,1],[8,0],[12,-2]],11);
  bass.enter=2;
  const kick=instrument('kick','Kick',36,71,41,155,[[0,0,1],[6,0],[8,0,1],[12,0]],13);
  const snare=instrument('snare','Room snare',38,53,38,143,[[4,0,1],[12,0,1]],16);
  const hats=instrument('hat','Offbeat hats',42,30,42,85,[[2,0],[6,0],[10,0],[14,0],[15,0]]);
  for(const x of [kick,snare,hats])x.enter=4;
  return {tempo:148,swing:2,tracks:[riff,bass,kick,snare,hats]};
}
function guitarTakePreset(){
  const take=instrument('guitar-take','Guitar take',60,75,62,520,[[0,0]],75,40,400,44);
  take.sampleStart=0;take.sampleEnd=10.12;take.damp=2150;
  return {tempo:120,swing:0,tracks:[
    take,
    instrument('kick','Kick',36,67,52,185),
    instrument('snare','Snare',38,53,55,145),
    instrument('hat','Hi-hat',42,38,64,78),
  ]};
}
function readState(){
  try{
    const raw=JSON.parse(localStorage.getItem(storageKey));
    if(!raw?.tracks?.length||raw.tracks.length>10)return initial();
    return {tempo:Math.round(limit(raw.tempo,60,180,136)),swing:Math.round(limit(raw.swing,0,35,9)),tracks:raw.tracks.map(t=>({
      kind:Object.hasOwn(types,t.kind)?t.kind:'pluck',name:String(t.name??'Instrument').slice(0,36),
      pitch:Math.round(limit(t.pitch,24,84,60)),level:limit(t.level,0,100,45),tone:limit(t.tone,0,100,50),decay:limit(t.decay,40,1000,150),drive:limit(t.drive??0,0,100,0),
      echo:limit(t.echo??0,0,85,0),delay:limit(t.delay??215,65,600,215),buzz:limit(t.buzz??0,0,100,0),
      sweep:limit(t.sweep??0,0,100,0),warble:limit(t.warble??0,0,100,0),width:limit(t.width??74,0,100,74),damp:limit(t.damp??2350,550,7000,2350),enter:Math.round(limit(t.enter??1,1,5,1)),
      sampleId:typeof t.sampleId==='string'&&/^[a-f0-9-]{36}$/.test(t.sampleId)?t.sampleId:null,
      sampleStart:limit(t.sampleStart??0,0,89.97,0),sampleEnd:limit(t.sampleEnd??.52,.03,90,.52),
      steps:Array.from({length:16},(_,i)=>({on:!!t.steps?.[i]?.on,offset:Math.round(limit(t.steps?.[i]?.offset,-12,12,0)),accent:!!t.steps?.[i]?.accent})),
    }))};
  } catch{return initial();}
}
let project=readState(),selected=0,step=0,undo=null,viewStep=0;
let context,master,noise,strings,stringLoad,guitar,continuousTake,run=null,clock,pendingClock=0,startTicket=0;
const save=()=>{try{localStorage.setItem(storageKey,JSON.stringify(project));}catch{}};
const describe=text=>$('status').textContent=text;
const play=$('play'),entries=new Map();
const option=(label,value)=>new Option(label,value);
$('kind').replaceChildren(...Object.entries(types).map(([k,n])=>option(n,k)));
const view=createWaveformOverview($('beat-waveforms'),{onSeek(seconds){
  if(run)return;
  const total=measureDuration();
  viewStep=Math.min(15,Math.floor(16*seconds/total));
  $('play-from').value=viewStep;selectTrack(selected,viewStep);setPlayingStep(viewStep);view.setPlayhead(seconds);
}});
const measureDuration=()=>240/project.tempo;
const blankTrace=()=>new Float32Array(224);
function paintWaveforms(){
 if(run)return;
 const total=measureDuration();
 view.setLanes(project.tracks.map(t=>({label:t.name,peaks:blankTrace(),duration:total})),total);
 view.setPlayhead(viewStep*total/16);
}
$('pitch').replaceChildren(...Array.from({length:61},(_,i)=>option(nameOf(i+24),i+24)));
$('note').replaceChildren(...Array.from({length:25},(_,i)=>option(i===12?'Root note':(i>12?'+':'')+(i-12)+' semitones',i-12)));
$('step').replaceChildren(...Array.from({length:16},(_,i)=>option(String(i+1),i)));
$('play-from').replaceChildren(...Array.from({length:16},(_,i)=>option(String(i+1),i)));
$('play-from').onchange=()=>{if(run)return;viewStep=Number($('play-from').value);selectTrack(selected,viewStep);setPlayingStep(viewStep);view.setPlayhead(viewStep*measureDuration()/16);};
$('tempo').value=project.tempo;$('swing').value=project.swing;$('swing-value').value=project.swing+'%';
let pads=[],counts=[];
function padText(t,i){
  const x=t.steps[i];return !x.on?'·':t.kind==='guitar-take'?'▶':percussion.has(t.kind)?(x.accent?'◆':'●'):nameOf(t.pitch+x.offset);
}
function updatePad(track,i){
  const t=project.tracks[track],x=t.steps[i],el=pads[track][i];
  el.textContent=padText(t,i);
  el.setAttribute('aria-pressed',String(x.on));
  el.setAttribute('aria-label',t.name+' step '+(i+1));
  el.dataset.accent=String(x.on&&x.accent);
}
function setPlayingStep(i){
  counts.forEach((el,j)=>el.classList.toggle('current',j===i));
  pads.forEach(line=>line.forEach((el,j)=>el.classList.toggle('current',j===i)));
  $('position').textContent=(i<0?'01':String(i+1).padStart(2,'0'))+' / 16';
}
const label=()=>project.tracks[selected].name||'Instrument';
function paintInspector(){
  const t=project.tracks[selected],s=t.steps[step],drum=percussion.has(t.kind),take=t.kind==='guitar-take';
  $('voice-title').textContent=label();$('name').value=t.name;$('kind').value=t.kind;
  for(const k of ['level','tone','decay','drive','echo','delay','buzz','sweep','warble']){$(k).value=t[k];$(k+'-value').value=t[k]+(k==='decay'||k==='delay'?' ms':'%');}
  $('pitch').value=t.pitch;$('pitch').disabled=drum||take;$('note').disabled=drum||take;$('decay').disabled=take;$('warble').disabled=take;$('take-help').hidden=!take;
  $('enter').value=String(t.enter??1);
  $('step').value=step;$('note').value=s.offset;$('accent').checked=s.accent;
  $('remove').disabled=project.tracks.length===1;
  $('add').disabled=project.tracks.length>=10;
  $('undo').disabled=!undo;
  const isSample=t.kind==='sample', known=sampleBuffer(t.sampleId);
  $('sample-controls').hidden=!isSample&&!take;
  $('sample-replace-label').hidden=take;
  $('hear-guitar-dry').hidden=t.kind!=='guitar-di'&&!take;
  $('sample-file').disabled=project.tracks.length>=10;
  $('sample-start').value=t.sampleStart??0;
  $('sample-end').value=t.sampleEnd??.52;
  const bound=take?(continuousTake?.duration??10.12):(known?.duration??90);
  $('sample-start').max=Math.max(0,bound-.03);
  $('sample-end').max=bound;
}
function selectTrack(t,i){
  selected=t;step=i;
  [...$('matrix').querySelectorAll('.track')].forEach((el,j)=>el.setAttribute('aria-pressed',String(j===t)));
  paintInspector();
}
function paint(){
  const matrix=$('matrix');matrix.replaceChildren();
  const caption=document.createElement('span');caption.className='count';caption.textContent='Instrument';matrix.append(caption);
  counts=Array.from({length:16},(_,i)=>{const el=document.createElement('span');el.className='count'+(i%4?'':' beat');el.textContent=String(i+1).padStart(2,'0');matrix.append(el);return el;});
  pads=project.tracks.map((t,track)=>{
    const b=document.createElement('button');b.type='button';b.className='track';b.textContent=t.name;
    b.setAttribute('aria-pressed',String(track===selected));b.addEventListener('click',()=>selectTrack(track,step));matrix.append(b);
    return Array.from({length:16},(_,i)=>{
      const e=document.createElement('button');e.type='button';e.className='pad'+(i%4?'':' beat');
      e.addEventListener('click',()=>{t.steps[i].on=!t.steps[i].on;selectTrack(track,i);updatePad(track,i);save();});
      e.addEventListener('keydown',ev=>{
        const shift={ArrowLeft:[0,-1],ArrowRight:[0,1],ArrowUp:[-1,0],ArrowDown:[1,0]}[ev.key];
        if(shift){ev.preventDefault();pads[mod(track+shift[0],pads.length)][mod(i+shift[1],16)].focus();}
      });
      matrix.append(e);return e;
    });
  });
  pads.forEach((line,t)=>line.forEach((_,i)=>updatePad(t,i)));
  paintInspector();paintWaveforms();
}
function patternChange(change,notice){
  undo={project:structuredClone(project),selected,step};change();paint();save();describe(notice);
}
$('add').onclick=()=>patternChange(()=>{if(project.tracks.length>=10)return;project.tracks.push(instrument('pluck','Instrument '+(project.tracks.length+1),60,51,60,155));selected=project.tracks.length-1;step=0;},'Added an instrument. Choose its sound and turn on some steps.');
$('remove').onclick=()=>patternChange(()=>{if(project.tracks.length>1)project.tracks.splice(selected,1);selected=Math.min(selected,project.tracks.length-1);},'Instrument removed.');
$('empty').onclick=()=>patternChange(()=>project.tracks.forEach(t=>t.steps.forEach(s=>{s.on=false;s.accent=false;s.offset=0;})),'All steps cleared. Instruments kept.');
function loadPreset(make,name){
  if(run)stop();viewStep=0;$("play-from").value=0;
  patternChange(()=>{
    project=make();selected=0;step=0;
    $('tempo').value=project.tempo;$('swing').value=project.swing;
    $('swing-value').value=project.swing+'%';
  },name+' loaded. Undo returns to your previous beat.');
}
$('starter').onclick=()=>loadPreset(initial,'Wire Loop');
$('garage').onclick=()=>loadPreset(garage,'Garage Grit');
$('echo-buzz').onclick=()=>loadPreset(echoBuzz,'Echo Buzz');
$('fuzz-room').onclick=()=>loadPreset(fuzzRoom,'Fuzz Room');
$('bridge-pickup').onclick=()=>loadPreset(bridgePickup,'Bridge Pickup');
$('guitar-take').onclick=()=>loadPreset(guitarTakePreset,'Guitar Take');
$('undo').onclick=()=>{if(undo){({project,selected,step}=undo);undo=null;paint();save();$('tempo').value=project.tempo;$('swing').value=project.swing;$('swing-value').value=project.swing+'%';describe('Pattern change undone.');}};
$('tempo').onchange=()=>{$('tempo').value=project.tempo=Math.round(limit($('tempo').value,60,180,136));save();paintWaveforms();};
$('swing').oninput=()=>{project.swing=Number($('swing').value);$('swing-value').value=project.swing+'%';save();};
$('step').onchange=()=>{step=Number($('step').value);paintInspector();};
for(const k of ['name','kind','level','tone','decay','drive','echo','delay','buzz','sweep','warble','pitch','enter']){
  $(k).addEventListener('input',()=>{
    const t=project.tracks[selected],el=$(k);t[k]=k==='name'||k==='kind'?el.value:Number(el.value);
    if(k==='name'){
      $('voice-title').textContent=label();$('matrix').querySelectorAll('.track')[selected].textContent=label();
    }
    if(k==='kind'){if(t.kind==='guitar-take'){t.sampleStart=0;t.sampleEnd=10.12;if(context)void loadTake(context).then(b=>{continuousTake=b;}).catch(()=>describe('Could not load the continuous guitar take.'));}paintInspector();if(t.kind==='guitar-di'&&context)void prepareGuitar().catch(()=>describe('Could not load the recorded guitar.'));if(t.kind==='string-fuzz'&&context)void loadStrings().catch(()=>describe('Could not load the generated string sounds.'));}
    if(['level','tone','decay','drive','echo','delay','buzz','sweep','warble'].includes(k))$(k+'-value').value=t[k]+(k==='decay'||k==='delay'?' ms':'%');
    if(['name','kind','pitch'].includes(k))for(let i=0;i<16;i++)updatePad(selected,i);
    save();
  });
}
$('note').onchange=()=>{project.tracks[selected].steps[step].offset=Number($('note').value);updatePad(selected,step);save();};
$('accent').onchange=()=>{project.tracks[selected].steps[step].accent=$('accent').checked;updatePad(selected,step);save();};

function initAudio(){
  if(!context){
    context=new AudioContext();
    master=context.createGain();master.gain.value=.42;
    const compressor=context.createDynamicsCompressor();compressor.threshold.value=-16;compressor.knee.value=19;compressor.ratio.value=5;
    master.connect(compressor).connect(context.destination);
    noise=context.createBuffer(1,context.sampleRate,context.sampleRate);
    let x=8946123;const b=noise.getChannelData(0);for(let i=0;i<b.length;i++){x=(Math.imul(x,1664525)+1013904223)>>>0;b[i]=x/2147483648-1;}
  }
}
async function prepareGuitar(){guitar=await loadGuitar(context);}
async function prepare(){
  initAudio();await context.resume();
  const tracks=project.tracks;
  const tasks=tracks.filter(t=>t.kind==='sample').map(t=>restoreSample(t.sampleId,context));
  if(tracks.some(t=>t.kind==='string-fuzz'))tasks.push(loadStrings());
  if(tracks.some(t=>t.kind==='guitar-di'))tasks.push(prepareGuitar());
  if(tracks.some(t=>t.kind==='guitar-take'))tasks.push(loadTake(context).then(b=>{continuousTake=b;}));
  await Promise.all(tasks);
}
async function importSamples(event,replacing){
  const picker=event.currentTarget, files=[...picker.files];picker.value='';
  const target=project.tracks[selected],currentProject=project;
  if(!files.length||(replacing&&target.kind!=='sample'))return;
  const queued=[];
  const capacity=replacing?1:10-project.tracks.length;
  let skipped=Math.max(0,files.length-capacity);
  for(const file of files.slice(0,capacity)){
    if(file.size>16*1024*1024){skipped++;continue;}
    try{
      initAudio();
      const buffer=await context.decodeAudioData(await file.arrayBuffer());
      if(buffer.duration<.03||buffer.duration>90||buffer.numberOfChannels>2){skipped++;continue;}
      const id=crypto.randomUUID(),persisted=await stashSample(id,file,buffer);
      queued.push({id,persisted,duration:buffer.duration,title:file.name.replace(/\.[^.]+$/,'').slice(0,36)||'Local sample'});
    }catch{skipped++;}
  }
  if(currentProject!==project||replacing&&!project.tracks.includes(target))return;
  const ready=queued.slice(0,replacing?1:10-project.tracks.length);
  if(!ready.length){describe('No samples added. Choose clips under 16 MiB and 90 seconds.');return;}
  const suffix=(skipped?' '+skipped+' clip(s) skipped.':'')+(ready.some(x=>!x.persisted)?' Some audio was not saved and is available for this session only.':'');
  patternChange(()=>{
    for(const x of ready){
      const t=replacing?target:instrument('sample',x.title,60,75,62,520,[[0,0,1]]);
      if(!replacing)project.tracks.push(t);
      t.name=x.title;t.sampleId=x.id;t.sampleStart=0;t.sampleEnd=Math.min(.52,x.duration);
      selected=project.tracks.indexOf(t);step=0;
    }
  },(replacing?'Sample replaced.':ready.length+' audio instrument(s) ready.')+' Audio stays on this device.'+suffix);
}
$('sample-file').onchange=event=>void importSamples(event,false);
$('sample-replace').onchange=event=>void importSamples(event,true);
for(const id of ['sample-start','sample-end'])$(id).onchange=()=>{
 const t=project.tracks[selected], max=t.kind==='guitar-take'?(continuousTake?.duration??10.12):(sampleBuffer(t.sampleId)?.duration??90);
 const start=limit($('sample-start').value,0,max-.03,0);
 const end=limit($('sample-end').value,start+.03,max,Math.min(start+.52,max));
 t.sampleStart=start;t.sampleEnd=end;paintInspector();save();
};

const rootNotes=[28,40,47,54,61,73,85,96];
async function loadStrings(){
  if(!stringLoad)stringLoad=fetch('./string-bank.wav?v=3').then(r=>{
    if(!r.ok)throw Error('String sound bank unavailable');
    return r.arrayBuffer();
  }).then(b=>context.decodeAudioData(b)).then(b=>{strings=b;return b;}).catch(e=>{stringLoad=null;throw e;});
  return stringLoad;
}
const tuning=n=>440*Math.pow(2,(n-69)/12);
const driveCurves=new Map();
const echoes=new WeakMap();
function echoSend(track,time,out){
  let tracks=echoes.get(out);
  const amount=(track.echo??0)/100;
  if(!amount&&!tracks?.has(track))return null;
  if(!tracks){tracks=new WeakMap();echoes.set(out,tracks);}
  let fx=tracks.get(track);
  if(!fx){
    const send=context.createGain();
    const side=sign=>{
      const delay=context.createDelay(.65),damp=context.createBiquadFilter();
      const feedback=context.createGain(),position=context.createStereoPanner();
      damp.type='lowpass';damp.frequency.value=track.damp??2350;
      position.pan.value=sign*(track.width??74)/100;
      delay.connect(position).connect(out);
      delay.connect(damp).connect(feedback);
      return {delay,feedback};
    };
    const left=side(-1),right=side(1);
    send.connect(left.delay);left.feedback.connect(right.delay);right.feedback.connect(left.delay);
    fx={send,left,right,amount:-1,delay:-1};tracks.set(track,fx);
  }
  const seconds=(track.delay??215)/1000;
  if(fx.delay!==seconds){fx.left.delay.delayTime.setValueAtTime(seconds,time);fx.right.delay.delayTime.setValueAtTime(seconds,time);fx.delay=seconds;}
  if(fx.amount!==amount){
    fx.send.gain.setValueAtTime(amount*.67,time);
    const feedback=.28+amount*.43;
    fx.left.feedback.gain.setValueAtTime(feedback,time);fx.right.feedback.gain.setValueAtTime(feedback,time);
    fx.amount=amount;
  }
  return amount?fx.send:null;
}
function curveFor(value){
  const drive=Math.round(Math.min(100,Math.max(0,value)));
  if(!driveCurves.has(drive)){
    const gain=1+drive*.22;
    const curve=Float32Array.from({length:513},(_,i)=>{
      const x=i/256-1,shape=Math.tanh(x*gain);
      return shape*.83+Math.sign(x)*shape*shape*.13;
    });
    driveCurves.set(drive,curve);
  }
  return driveCurves.get(drive);
}
function pulse(track,cell,time,out,withoutEcho=false,dryGuitar=false){
  const kind=track.kind,tone=track.tone/100;
  const isTake=kind==='guitar-take';
  if(isTake&&!continuousTake)return;
  const decay=isTake?takeSpan(track,continuousTake).duration:track.decay/1000;
  if(kind==='string-fuzz'&&!strings)return;
  const local=kind==='sample'?sampleBuffer(track.sampleId):null;
  if(kind==='sample'&&!local)return;
  if(kind==='guitar-di'&&!guitar)return;
  const level=(track.level/100)*(cell.accent?.93:.69);
  if(!level)return;
  const f=tuning(track.pitch+cell.offset);
  const env=context.createGain();env.gain.setValueAtTime(.0001,time);
  env.gain.exponentialRampToValueAtTime(Math.max(.00011,level),time+.003);
  if(isTake||kind==='guitar-di'||kind==='string-fuzz')env.gain.exponentialRampToValueAtTime(Math.max(.00011,level*.81),time+decay*.87);
  env.gain.exponentialRampToValueAtTime(.0001,time+decay+.007);
  env.connect(out);
  const send=withoutEcho?null:echoSend(track,time,out);if(send)env.connect(send);
  function amp(drive,cutoff){
    const clip=context.createWaveShaper(),cab=context.createBiquadFilter();
    clip.curve=curveFor(drive);clip.oversample='2x';
    cab.type='lowpass';cab.frequency.value=cutoff;cab.Q.value=.7;
    clip.connect(cab).connect(env);
    return clip;
  }
  if(kind==='guitar-di'||isTake){
    guitarNote(context,isTake?continuousTake:guitar,track,cell,time,decay,env,{dry:dryGuitar,continuous:isTake});
  }else if(kind==='sample'){
    const src=context.createBufferSource(),toneNode=context.createBiquadFilter();
    src.buffer=local;src.playbackRate.value=Math.pow(2,(track.pitch+cell.offset-60)/12);
    const begin=Math.min(local.duration-.03,track.sampleStart??0),end=Math.min(local.duration,Math.max(begin+.03,track.sampleEnd??.52));
    toneNode.type='lowpass';toneNode.frequency.value=800+tone*14000;toneNode.Q.value=.65;
    src.connect(toneNode).connect(track.drive>0?amp(track.drive,2400+tone*4600):env);
    src.start(time,begin,end-begin);src.stop(time+decay+.031);
  }else if(kind==='string-fuzz'){
    const colour=context.createBiquadFilter();colour.type='peaking';
    const sweep=(track.sweep??0)/100, drive=(track.drive??0)/100, buzz=(track.buzz??0)/100;
    colour.Q.value=.81;
    colour.frequency.setValueAtTime(1100+tone*2050,time);
    colour.gain.setValueAtTime(0.5+drive*1.7+buzz*3.5,time);
    colour.gain.linearRampToValueAtTime(1+drive*2+buzz*5,time+decay*.12);
    colour.gain.linearRampToValueAtTime(2+drive*3-sweep*7,time+decay*.76);
    const cab=context.createBiquadFilter();cab.type='lowpass';cab.Q.value=.62;
    cab.frequency.value=2000+tone*4100;
    colour.connect(cab).connect(env);
    const note=track.pitch+cell.offset;
    const index=rootNotes.reduce((best,n,i)=>Math.abs(n-note)<Math.abs(rootNotes[best]-note)?i:best,0);
    const rate=Math.pow(2,(note-rootNotes[index])/12);
    const source=context.createBufferSource();
    source.buffer=strings;source.playbackRate.value=rate;
    const warble=(track.warble??0)/100;
    if(warble){
      const bend=Float32Array.from({length:121},(_,i)=>{
        const x=i/120, t=x*decay;
        const scoop=-32*Math.exp(-t*39);
        const vibrato=Math.sin(2*Math.PI*(4.15*t+.6*t*t));
        return warble*(scoop+22*Math.min(1,Math.max(0,(t-.060)*5.5))*vibrato);
      });
      source.detune.setValueCurveAtTime(bend,time,decay);
    }
    source.connect(colour);source.start(time,index*1.5,Math.min(1.495,(decay+.04)*rate*1.12));
    source.stop(time+decay+.035);
  }else if(kind==='grit'||kind==='fuzz'){
    const dark=kind==='fuzz';
    const speaker=amp(track.drive??70,dark?1350+tone*2400:1450+tone*3600);
    const pickup=context.createBiquadFilter();
    pickup.type='bandpass';pickup.frequency.value=dark?460+tone*700:950+tone*900;pickup.Q.value=dark?.47:.56;
    pickup.connect(speaker);
    for(const [ratio,detune,weight,wave] of [[1,-9,.36,'sawtooth'],[1,11,.31,'sawtooth'],[1.5,2,.26,'square'],[2,-3,.17,'triangle']]){
      const o=context.createOscillator(),g=context.createGain();
      o.type=wave;o.detune.value=detune;
      o.frequency.setValueAtTime(f*ratio*1.013,time);
      o.frequency.exponentialRampToValueAtTime(f*ratio,time+.023);
      g.gain.setValueAtTime(weight,time);
      g.gain.exponentialRampToValueAtTime(weight*.24,time+decay+.008);
      o.connect(g).connect(pickup);o.start(time);o.stop(time+decay+.04);
    }
    const buzz=(track.buzz??0)/100;
    if(buzz>0){
      const grain=context.createBufferSource(),band=context.createBiquadFilter(),level=context.createGain();
      grain.buffer=noise;band.type='bandpass';band.frequency.value=1810+tone*960;band.Q.value=1.25;
      level.gain.setValueAtTime(.11+buzz*.58,time);
      level.gain.exponentialRampToValueAtTime(.001,time+decay);
      grain.connect(band).connect(level).connect(pickup);
      grain.start(time,mod(track.pitch,17)*.023);grain.stop(time+decay+.025);
      const rasp=context.createOscillator(),raspLevel=context.createGain();
      rasp.type='sawtooth';rasp.frequency.value=f*2.012;rasp.detune.value=13+buzz*18;raspLevel.gain.value=buzz*.24;
      rasp.connect(raspLevel).connect(pickup);rasp.start(time);rasp.stop(time+decay+.015);
    }
    const pick=context.createBufferSource(),pickGain=context.createGain();
    pick.buffer=noise;
    pickGain.gain.setValueAtTime(.39,time);
    pickGain.gain.exponentialRampToValueAtTime(.0001,time+.034);
    pick.connect(pickGain).connect(pickup);
    pick.start(time,mod(track.pitch+cell.offset,24)*.02);pick.stop(time+.04);
  }else if(kind==='kick'){
    const v=context.createOscillator();v.frequency.setValueAtTime(125+tone*85,time);
    v.frequency.exponentialRampToValueAtTime(43+tone*10,time+.072);v.connect(track.drive>0?amp(track.drive,3200):env);v.start(time);v.stop(time+decay+.06);
  }else if(kind==='snare'||kind==='hat'){
    const source=context.createBufferSource(),bp=context.createBiquadFilter();source.buffer=noise;
    bp.type=kind==='hat'?'highpass':'bandpass';bp.frequency.value=kind==='hat'?4300+4100*tone:800+2000*tone;
    bp.Q.value=kind==='hat'?.65:.9;source.connect(bp).connect(track.drive>0?amp(track.drive,kind==='hat'?9800:5300):env);source.start(time);source.stop(time+decay+.04);
    if(kind==='snare'){
      const snap=context.createOscillator(),gain=context.createGain();snap.type='triangle';snap.frequency.value=170+38*tone;
      gain.gain.value=.26;snap.connect(gain).connect(env);snap.start(time);snap.stop(time+Math.min(.11,decay));
    }
  }else{
    const lp=context.createBiquadFilter();lp.type='lowpass';lp.Q.value=kind==='lead'?3.2:1.1;
    const top=300+tone*tone*6200;
    lp.frequency.setValueAtTime(top,time);lp.frequency.exponentialRampToValueAtTime(Math.max(120,top*.27),time+decay);
    lp.connect(track.drive>0?amp(track.drive,1900+tone*3500):env);
    for(const detune of kind==='lead'?[-11,9]:[0]){
      const o=context.createOscillator();o.type={lead:'sawtooth',bass:'square',pluck:'triangle',sine:'sine'}[kind];
      o.frequency.value=f;o.detune.value=detune;
      if(kind==='lead'){const mix=context.createGain();mix.gain.value=.46;o.connect(mix).connect(lp);}else o.connect(lp);
      o.start(time);o.stop(time+decay+.05);
    }
  }
}
function audition(dry,dryGuitar=false){return async()=>{
  try{await prepare();const t=project.tracks[selected];if(t.kind==='sample'&&!sampleBuffer(t.sampleId)){describe('Add or replace this local sample to hear it.');return;}pulse(t,{offset:t.steps[step].offset,accent:true},context.currentTime+.015,master,dry,dryGuitar);}
  catch{describe('Could not start browser audio.');}
};}
$('hear').onclick=audition(false);$('hear-dry').onclick=audition(true);$('hear-guitar-dry').onclick=audition(true,true);
function stop(){
  ++startTicket;const r=run;run=null;play.textContent='Play';$('play-from').disabled=false;setPlayingStep(-1);
  if(r){
    cancelAnimationFrame(r.frame);
    clearInterval(r.timer);for(const timer of r.highlights)clearTimeout(timer);
    r.bus.gain.setTargetAtTime(.0001,context.currentTime,.006);
    setTimeout(()=>r.bus.disconnect(),35);
  }
}
play.onclick=async()=>{
  if(run){stop();return;}
  if(!clock)return;
  const ticket=++startTicket;play.disabled=true;
  try{
    await prepare();
    if(ticket!==startTicket)return;
    const bus=context.createGain();bus.connect(master);
    const ahead=context.currentTime+.06;
    const r={bus,time:ahead,index:viewStep,bar:1,highlights:new Set(),frame:0,scope:new Map(),takeEnds:new WeakMap(),origin:ahead-viewStep*measureDuration()/16,lastPaint:0};
    const activeTrace=t=>{
      if(!r.scope.has(t)){
        const analyser=context.createAnalyser();analyser.fftSize=512;
        analyser.connect(bus);r.scope.set(t,{analyser,peaks:blankTrace(),data:new Float32Array(analyser.fftSize)});
      }
      return r.scope.get(t);
    };
    function drawAudio(){
      if(run!==r)return;
      const now=context.currentTime,duration=measureDuration();
      const position=Math.min(duration,Math.max(0,now-r.origin));
      const cursor=Math.min(111,Math.floor(112*position/duration))*2;
      for(const t of project.tracks){
        const scope=activeTrace(t);scope.analyser.getFloatTimeDomainData(scope.data);
        let lo=0,hi=0;
        for(const v of scope.data){lo=Math.min(v,lo);hi=Math.max(v,hi);}
        scope.peaks[cursor]=lo;scope.peaks[cursor+1]=hi;
      }
      if(now-r.lastPaint>.115){
        r.lastPaint=now;view.setLanes(project.tracks.map(t=>({label:t.name,peaks:activeTrace(t).peaks,duration})),duration);
      }
      view.setPlayhead(position);r.frame=requestAnimationFrame(drawAudio);
    }
    function queue(){
      if(run!==r)return;
      if(r.time<context.currentTime-.2)r.time=context.currentTime+.04;
      while(r.time<context.currentTime+.085){
        const i=r.index;
        for(const t of project.tracks){
          if(r.bar<(t.enter??1)||!t.steps[i].on)continue;
          if(t.kind==='guitar-take'){
            if(!continuousTake||(r.takeEnds.get(t)??0)>r.time)continue;
            r.takeEnds.set(t,r.time+takeSpan(t,continuousTake).duration+.04);
          }
          pulse(t,t.steps[i],r.time,activeTrace(t).analyser);
        }
        const scheduled=r.time;
        const timer=setTimeout(()=>{r.highlights.delete(timer);if(run===r){setPlayingStep(i);if(i===0){r.origin=scheduled;for(const scope of r.scope.values())scope.peaks.fill(0);}}},Math.max(0,(scheduled-context.currentTime)*1000));
        r.highlights.add(timer);
        r.time+=clock(project.tempo,i%2!==0,project.swing);
        r.index=(i+1)%16;if(r.index===0)r.bar++;
      }
    }
    run=r;$('play-from').disabled=true;queue();r.frame=requestAnimationFrame(drawAudio);r.timer=setInterval(queue,24);play.textContent='Stop';describe(project.tracks.some(t=>t.kind==='sample'&&!sampleBuffer(t.sampleId))?'Playing. Replace any missing local samples to hear them.':'Playing. Change the pattern while it runs.');
  }catch{describe('Could not start browser audio.');}
  finally{if(ticket===startTicket)play.disabled=!clock;}
};
play.addEventListener('click',()=>{if(!run&&!play.disabled&&play.textContent==='Play')describe('Stopped.');});
async function selectClock(mode){
  const ticket=++pendingClock;stop();clock=null;play.disabled=true;describe('Loading clock…');
  try{
    if(!entries.has(mode))entries.set(mode,loadClock(mode));
    const next=await entries.get(mode);
    if(ticket!==pendingClock)return;
    clock=next;play.disabled=false;describe('Ready. Changes are saved on this device.');
  }catch{entries.delete(mode);if(ticket===pendingClock)describe('Could not load this clock. Try another build.');}
}
async function loadClock(mode){
  const stepMicros=await loadClockBuild(mode);
  return (bpm,off,swing)=>{
    const base=Math.round(15_000_000/bpm);
    const delta=Math.round(base*swing/100);
    return stepMicros(base,delta,Number(off))/1_000_000;
  };
}
const requestedClock=new URLSearchParams(location.search).get('clock');
if([...$('clock').options].some(o=>o.value===requestedClock))$('clock').value=requestedClock;
$('clock').onchange=()=>void selectClock($('clock').value);
paint();
await selectClock($('clock').value);
