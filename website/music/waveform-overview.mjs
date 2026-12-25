// A single timeline for AudioBuffers or precomputed min/max peak pairs.
// setLanes([{label, buffer, peaks, offset, duration, gain, trimStart, trimEnd, muted}], seconds)
// buffer or peaks (Float32Array [min,max,...]); offset/trim in seconds, gain linear.
// setPlayhead(seconds) is inexpensive; call per animation frame while playing.
const C=['#2f5246','#633b52','#735435','#3c5875','#715474','#476349','#83594d','#476668'];
const NS='http://www.w3.org/2000/svg', width=1000, rows=116, gutter=10, edge=990;
const elem=(tag,attrs={})=>{const e=document.createElementNS(NS,tag);for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);return e;};
const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
function buildPeaks(buffer){
 const len=buffer.length,bins=Math.min(600,len),n=buffer.numberOfChannels,channels=Array.from({length:n},(_,i)=>buffer.getChannelData(i)),p=new Float32Array(bins*2);
 for(let i=0;i<bins;i++)for(let j=Math.floor(i*len/bins);j<Math.floor((i+1)*len/bins);j++)for(const c of channels){p[i*2]=Math.min(p[i*2],c[j]);p[i*2+1]=Math.max(p[i*2+1],c[j]);}
 return p;
}
export function createWaveformOverview(host,{onSeek=()=>{}}={}){
 const plot=elem('svg',{role:'img','aria-label':'Tracks aligned on one time axis with a shared playhead',width:'100%',display:'block'});
 const legend=document.createElement('ul');legend.className='waveform-legend';legend.setAttribute('aria-label','Track colours');
 const empty=document.createElement('p');empty.textContent='Add tracks to see their waveforms together.';
 host.replaceChildren(empty,legend,plot);
 let seconds=0, time=0, playhead,height=rows;
 const cache=new WeakMap();
 const x=t=>gutter+(edge-gutter)*(seconds?clamp(t/seconds,0,1):0);
 function setPlayhead(sec){time=clamp(sec,0,seconds);if(playhead){const pos=x(time);playhead.setAttribute('x1',pos);playhead.setAttribute('x2',pos);}}
 function setLanes(lanes,total){
  seconds=Math.max(0,Number(total)||0);height=Math.max(lanes.length,1)*rows;
  empty.hidden=!!lanes.length;legend.hidden=plot.hidden=!lanes.length;
  plot.setAttribute('viewBox','0 0 '+width+' '+height);
  plot.replaceChildren();legend.replaceChildren();
  if(!lanes.length)return;
  plot.append(elem('rect',{width,height,fill:'#fbf6ed'}));
  for(let i=1;i<=8;i++){const px=x(seconds*i/8);plot.append(elem('line',{x1:px,x2:px,y1:0,y2:height,stroke:'#b8aa98','stroke-opacity':'.55'}));}
  lanes.forEach((lane,i)=>{
   const color=C[i%C.length], y=i*rows, center=y+rows/2;
   const li=document.createElement('li'), swatch=elem('svg',{width:13,height:13,viewBox:'0 0 13 13','aria-hidden':'true'});swatch.append(elem('rect',{width:13,height:13,rx:2,fill:color}));li.append(swatch,document.createTextNode(lane.label+(lane.muted?' (silent)':'')));legend.append(li);
   plot.append(elem('line',{x1:gutter,x2:edge,y1:center,y2:center,stroke:color,'stroke-opacity':'.28'}));
   const offset=lane.offset??0, d=lane.duration??lane.buffer?.duration??seconds, start=lane.trimStart??0,end=lane.trimEnd??d;
   let peaks=lane.peaks;
   if(!peaks&&lane.buffer){peaks=cache.get(lane.buffer);if(!peaks){peaks=buildPeaks(lane.buffer);cache.set(lane.buffer,peaks);}}
   const scale=lane.gain??1;
   let path='';
   for(let j=0;peaks&&j<peaks.length;j+=2){
    const t=j/peaks.length*d;
    if(t<start||t>end||t+offset<0||t+offset>seconds)continue;
    path+='M'+x(t+offset).toFixed(1)+' '+(center-clamp(peaks[j+1]*scale,-1,1)*48).toFixed(1)+'V'+(center-clamp(peaks[j]*scale,-1,1)*48).toFixed(1);
   }
   plot.append(elem('path',{d:path,stroke:color,'stroke-width':1.2,'vector-effect':'non-scaling-stroke','stroke-opacity':lane.muted?.25:1,fill:'none'}));
   plot.append(elem('line',{x1:0,x2:width,y1:y+rows,y2:y+rows,stroke:'#b8aa98'}));
  });
  playhead=elem('line',{class:'waveform-playhead',y1:0,y2:height,stroke:'#242a28','stroke-width':2,'vector-effect':'non-scaling-stroke'});plot.append(playhead);setPlayhead(time);
 }
 plot.addEventListener('click',e=>{if(seconds){const rect=plot.getBoundingClientRect(), pixel=width*(e.clientX-rect.left)/rect.width;onSeek(clamp((pixel-gutter)/(edge-gutter),0,1)*seconds);}});
 setLanes([],0);
 return {setLanes,setPlayhead};
}
