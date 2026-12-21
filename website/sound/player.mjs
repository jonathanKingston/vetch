const rate = 48000, length = rate*2;
const id = name => document.getElementById(name);
const sources = {
  chord: t => .3*Math.sin(2*Math.PI*220*t)+.2*Math.sin(2*Math.PI*330*t)
    +.18*Math.sin(2*Math.PI*880*t)+.11*Math.sin(2*Math.PI*1760*t)+.09*Math.sin(2*Math.PI*2640*t),
  buzz: t => {
    let result=0;
    for(let n=1;n<=12;n++)result+=Math.sin(2*Math.PI*160*n*t)/n;
    return .42*result;
  },
};
function sourceSignal(mode) {
  let seed=0xd7e7a5ee;
  return Float32Array.from({length},(_,i)=>{
    const t=i/rate,envelope=Math.min(t*40,1,(2-t)*5);
    if(mode==='noise'){
      seed=(Math.imul(seed,1664525)+1013904223)>>>0;
      return envelope*.45*(seed/2147483648-1);
    }
    return envelope*sources[mode](t);
  });
}
const path = data => Array.from(data, (v,i)=>(i?'L':'M')+
  (720*i/(data.length-1)).toFixed(2)+' '+(118-v*145).toFixed(2)).join('');

export async function mountSound({loadEngine, apply, defaultMode, param}) {
  const play=id('play'),engine=id('engine'),status=id('status'),cutoff=id('cutoff');
  const input=id('source'),bypass=id('bypass'),overlay=id('overlay');
  const reference=id('reference-cutoff'), a=id('listen-a'), b=id('listen-b');
  let active='a';
  const dryTrace=id('dry'),wetTrace=id('wet'),legend=id('dry-legend'),plot=id('plot');
  let filter,context,playing,generation=0,playVersion=0,redrawFrame=0;
  let dry=sourceSignal(input.value);
  const loaded=new Map();
  const startLabel=()=>input.value==='chord'?'Play chord':'Play sample';
  const coefficient=control=>1-Math.exp(-2*Math.PI*Number(control.value)/rate);
  const selectedCutoff=()=>active==='b'?reference:cutoff;
  function compare(immediate=false) {
    const listenDry=bypass.checked;
    plot.dataset.listen=listenDry?'dry':'filtered';
    const showDry=overlay.checked||listenDry;
    dryTrace.style.display=showDry?'':'none';
    legend.hidden=!showDry;
    const showWet=overlay.checked||!listenDry;
    wetTrace.style.display=showWet?'':'none';
    id('wet-legend').hidden=!showWet;
    id('audition').textContent=listenDry?'Original signal':reference?`Cutoff ${active.toUpperCase()}: ${selectedCutoff().value} Hz`:'Filtered signal';
    if(playing){
      const time=context.currentTime;
      const channel = listenDry ? 0 : active==='b' ? 2 : 1;
      for (const [i,gain] of playing.gains.entries()) {
        const on=i===channel;
        const target=on?.68:0;
        if(immediate)gain.setValueAtTime(target,time);
        else {gain.cancelScheduledValues(time);gain.setTargetAtTime(target,time,.008);}
      }
    }
  }
  function redraw() {
    id('value').value=cutoff.value+' Hz';
    if(reference)id('reference-value').value=reference.value+' Hz';
    const begin=12000,end=12960;
    dryTrace.setAttribute('d',path(dry.slice(begin,end)));
    // Start the filter before the plotted window so a discontinuity isn't added to the trace.
    if(filter)wetTrace.setAttribute('d',path(apply(dry.subarray(0,end),filter,coefficient(selectedCutoff())).subarray(begin)));
    compare();
  }
  function stop() {
    ++playVersion;
    if(playing){
      const {node}=playing;
      playing=undefined;
      node.stop();
    }
    play.textContent=startLabel();
    if(filter&&status.textContent==='Preparing audio…')status.textContent='Ready';
  }
  function changeSignal() {
    stop();
    if(redrawFrame)cancelAnimationFrame(redrawFrame);
    redrawFrame=requestAnimationFrame(()=>{redrawFrame=0;redraw();});
  }
  cutoff.addEventListener('input',changeSignal);
  if(reference){
    reference.addEventListener('input',changeSignal);
    for(const [button,slot] of [[a,'a'],[b,'b']])button.addEventListener('click',()=>{
      active=slot;bypass.checked=false;
      a.setAttribute('aria-pressed',String(slot==='a'));
      b.setAttribute('aria-pressed',String(slot==='b'));
      redraw();
    });
  }
  input.addEventListener('change',()=>{dry=sourceSignal(input.value);changeSignal();});
  bypass.addEventListener('change',()=>compare());
  overlay.addEventListener('change',()=>compare());
  async function select() {
    const ticket=++generation,mode=engine.value;
    filter=undefined;play.disabled=true;
    status.textContent='Loading engine…';
    try {
      if(!loaded.has(mode))loaded.set(mode,loadEngine(mode));
      const selected=await loaded.get(mode);
      if(ticket!==generation)return;
      filter=selected;redraw();
      status.textContent='Ready';play.disabled=false;
    } catch {
      loaded.delete(mode);
      if(ticket===generation)status.textContent='Could not load this build. Choose another engine.';
    }
  }
  engine.addEventListener('change',()=>{stop();void select();});
  play.addEventListener('click',async()=>{
    if(playing){stop();return;}
    if(!filter||play.disabled)return;
    const version=++playVersion;
    play.disabled=true;
    status.textContent='Preparing audio…';
    try {
      context ??= new AudioContext();
      await context.resume();
      if(version!==playVersion)return;
      const channels=reference?3:2;
      const buffer=context.createBuffer(channels,length,rate);
      buffer.copyToChannel(dry,0);
      buffer.copyToChannel(apply(dry,filter,coefficient(cutoff)),1);
      if(reference)buffer.copyToChannel(apply(dry,filter,coefficient(reference)),2);
      const node=context.createBufferSource(),split=context.createChannelSplitter(channels);
      const outputs=Array.from({length:channels},()=>context.createGain());
      node.buffer=buffer;
      node.connect(split);
      outputs.forEach((out,i)=>{split.connect(out,i);out.connect(context.destination);});
      playing={node,gains:outputs.map(out=>out.gain)};
      compare(true);
      node.onended=()=>{
        node.disconnect();split.disconnect();outputs.forEach(out=>out.disconnect());
        if(playing?.node===node){playing=undefined;play.textContent=startLabel();}
      };
      node.start();
      play.textContent='Stop';
      status.textContent='Ready';
    } catch {
      status.textContent='Audio playback is unavailable in this browser.';
    } finally {
      // A newer build load may still own the disabled state.
      if(filter)play.disabled=false;
    }
  });
  const requested=new URL(location.href).searchParams.get(param);
  engine.value=[...engine.options].some(o=>o.value===requested)?requested:defaultMode;
  await select();
}
