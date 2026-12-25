export const maxBytes=8*1024*1024;
const billion=1_000_000_000;
const make=()=>({passed:0,failed:0,skipped:0,low:0,high:0,peak:0,histogram:Array(5).fill(0)});
export const chartLabels=['< 1 s','1–10 s','10–60 s','1–5 min','≥ 5 min'];
export function totalDuration(row) {return row.high*billion+row.low;}
export function createExplorer(k) {
  const groups=new Map(), totals=make(), failureSamples=[], row=new Uint8Array(85), decoder=new TextDecoder();
  let state=0, duration=0, len=0, saw=false, bytes=0, lines=0, rejected=0, closed=false;
  function aggregate(target, kind, ms) {
    Object.assign(target,k.rollup_counts(target.passed,target.failed,target.skipped,kind));
    Object.assign(target,k.rollup_duration(target.low,target.high,ms));
    target.peak=k.peak_duration(target.peak,ms);
    const bucket=k.duration_band(ms);
    target.histogram[bucket]=k.checked_tally(target.histogram[bucket],1)>>>0;
  }
  function endLine(accepted, ms) {
    lines=k.checked_tally(lines,1)>>>0;
    if(!accepted){rejected=k.checked_tally(rejected,1)>>>0;return;}
    const [repo,job,platform,code]=decoder.decode(row.subarray(0,len)).split('|');
    const kind=k.outcome_id(code.charCodeAt(0));
    const key=repo+'|'+job+'|'+platform;
    if(!groups.has(key))groups.set(key,{repo,job,platform,...make()});
    aggregate(totals,kind,ms);
    aggregate(groups.get(key),kind,ms);
    if(kind===1 && failureSamples.length<100)failureSamples.push({repo,job,platform,ms,line:lines,outcome:'Failed'});
  }
  return {
    feed(chunk){
      if(closed)throw Error('This input was already finished.');
      if(!(chunk instanceof Uint8Array))throw new TypeError('Expected bytes');
      if(bytes+chunk.length>maxBytes)throw RangeError('Input exceeds 8 MiB.');
      bytes+=chunk.length;
      // All four targets receive at most 64 KiB, including callers using a
      // larger feed() chunk. The Rust state crosses those boundaries too.
      for(let start=0;start<chunk.length;start+=65536){
        const slice=chunk.subarray(start,start+65536);
        for(let i=0;i<slice.length;){
          const next=k.scan_segment(slice,i,state,duration);
          if(next.end<=i||next.end>slice.length)throw Error('Invalid kernel progress');
          const kept=Math.min(85-len,next.end-i-(next.boundary?1:0));
          if(kept>0){row.set(slice.subarray(i,i+kept),len);len+=kept;}
          i=next.end;state=next.state;duration=next.duration;
          if(next.boundary){endLine(next.boundary===1,duration);len=state=duration=0;saw=false;}
          else saw=true;
        }
      }
    },
    finish(){
      if(closed)throw Error('This input was already finished.');
      closed=true;
      if(saw){lines=k.checked_tally(lines,1)>>>0;rejected=k.checked_tally(rejected,1)>>>0;}
      return {bytes,lines,rejected,totals,groups:[...groups.values()],failureSamples};
    },
  };
}
export function fromNativeWasm(instance) {
  const x=instance.exports, memory=x.memory;
  const input=new Uint8Array(memory.buffer,x.input_ptr(),65536);
  let previous;
  const words=(address,n)=>new Uint32Array(memory.buffer,address,n);
  return {
    scan_segment(bytes,end,state,duration) {
      if(bytes!==previous || end===0){input.set(bytes);previous=bytes;}
      const [e,s,d,b]=words(x.scan_segment(bytes.length,end,state,duration),4);
      return {end:e,state:s,duration:d,boundary:b};
    },
    rollup_counts(p,f,s,k){const [passed,failed,skipped]=words(x.rollup_counts(p,f,s,k),3);return {passed,failed,skipped};},
    rollup_duration(l,h,m){const [low,high]=words(x.rollup_duration(l,h,m),2);return {low,high};},
    checked_tally:x.checked_tally,
    outcome_id:x.outcome_id,
    duration_band:x.duration_band,
    peak_duration:x.peak_duration,
  };
}
const empty=new Uint8Array();
export function fromVm(x) {
  return {
    scan_segment:x.scan_segment,
    rollup_counts:(p,f,s,k)=>x.checked_counts(empty,p,f,s,k),
    rollup_duration:(l,h,m)=>x.checked_duration(empty,l,h,m),
    checked_tally:(a,b)=>x.checked_add(empty,a,b),
    outcome_id:b=>x.checked_outcome(empty,b),
    duration_band:m=>x.checked_bucket(empty,m),
    peak_duration:(a,b)=>x.checked_peak(empty,a,b),
  };
}
export async function loadKernel(mode) {
  if(mode==='js')return import('./kernel-js.mjs');
  if(mode==='wasm'){
    const r=await fetch(new URL('report-kernel.wasm',import.meta.url));
    if(!r.ok)throw new Error('Could not load the local Wasm asset.');
    const {instance}=await WebAssembly.instantiateStreaming(r);
    return fromNativeWasm(instance);
  }
  if(mode==='js-vm'||mode==='wasm-vm'){
    const [mod,program,engine]=await Promise.all([
      mode==='js-vm'?import('./js-interpreter.mjs'):import('./wasm-interpreter.mjs'),
      fetch(new URL('ci-explorer.bin',import.meta.url)).then(r=>{if(!r.ok)throw Error('Could not load compiler bytecode.');return r.bytes();}),
      mode==='wasm-vm'?WebAssembly.compileStreaming(fetch(new URL('interpreter.wasm',import.meta.url))):undefined,
    ]);
    return fromVm(mod.createRuntime(engine).load(program).exports);
  }
  throw new RangeError('Unknown kernel');
}
