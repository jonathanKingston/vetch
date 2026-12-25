// This bridge transports bytes and supplies per-repository locale ranks.
// Parsing, grouping, totals, matching, sorting and the visible limit are Rust.
export const maxBytes=8*1024*1024;
export const chartLabels=['< 1 s','1–10 s','10–60 s','1–5 min','≥ 5 min'];
export const totalDuration=row=>row.high*1_000_000_000+row.low;
const encoder=new TextEncoder(), decoder=new TextDecoder();
function read(bytes){
 const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);let i=0;
 function word(){const n=v.getUint32(i,true);i+=4;return n;}
 function text(){const n=word(),end=i+n;if(end>bytes.length)throw Error('Invalid Wasm data');const s=decoder.decode(bytes.subarray(i,end));i=end;return s;}
 const labels=()=>({repo:text(),job:text(),platform:text()});
 const stats=()=>({passed:word(),failed:word(),skipped:word(),low:word(),high:word(),peak:word(),
   histogram:Array.from({length:5},word)});
 const group=()=>({...labels(),...stats()});
 const done=()=>{if(i!==bytes.length)throw Error('Unexpected Wasm data remainder');};
 return {word,text,labels,stats,group,done};
}
export function decodeReport(bytes,all=false){
 const d=read(bytes), {word,labels,stats,group}=d;
 const report={bytes:word(),lines:word(),rejected:word()},num=word();
 report.totals=stats();
 report.failureSamples=Array.from({length:word()},()=>({...labels(),ms:word(),line:word(),outcome:'Failed'}));
 if(all) report.groups=Array.from({length:num},group);
 else report.groupCount=num;
 d.done();return report;
}
export async function loadWasmModel(){
 const response=await fetch(new URL('model.wasm',import.meta.url));
 if(!response.ok)throw Error('Could not load the local Wasm model.');
 return WebAssembly.compileStreaming(response);
}
export function createWasmModel(compiled,compare=(a,b)=>a.localeCompare(b)){
 const x=new WebAssembly.Instance(compiled).exports;
 const pointer=x.input_ptr(),input=()=>new Uint8Array(x.memory.buffer,pointer,65536);
 const output=()=>new Uint8Array(x.memory.buffer,x.output_ptr(),x.output_len());
 let closed=false,bytes=0;
 function requireStatus(code){
  if(code===0)return;
  if(code===1)throw Error('This input was already finished.');
  if(code===2)throw RangeError('Input exceeds 8 MiB.');
  throw Error('Invalid model access');
 }
 function rank(){
  x.repos();const d=read(output());
  const names=Array.from({length:d.word()},d.text);d.done();
  // Use the browser locale exactly as the previous UI did. Hold ties at rank
  // equality so Rust can preserve the original group insertion order.
  const order=names.map((_,i)=>i).sort((a,b)=>compare(names[a],names[b]));
  const rank=new Uint32Array(names.length);
  let value=0;
  for(let at=0;at<order.length;at++){
   if(at&&compare(names[order[at-1]],names[order[at]])!==0)value++;
   rank[order[at]]=value;
  }
  for(let start=0;start<rank.length;start+=16_384){
    const count=Math.min(16_384,rank.length-start);
    const a=input(),d=new DataView(a.buffer,a.byteOffset,a.byteLength);
    for(let i=0;i<count;i++)d.setUint32(i*4,rank[start+i],true);
    requireStatus(x.ranks(start,count));
  }
 }
 const report=all=>{x.report(Number(all));return decodeReport(output(),all);};
 return {
  feed(chunk){
   if(closed)throw Error('This input was already finished.');
   if(!(chunk instanceof Uint8Array))throw TypeError('Expected bytes');
   if(chunk.length>maxBytes-bytes)throw RangeError('Input exceeds 8 MiB.');
   bytes+=chunk.length;
   for(let start=0;start<chunk.length;start+=65536){
    const block=chunk.subarray(start,start+65536);
    input().set(block);requireStatus(x.feed(block.length));
   }
  },
  finish(all=true){
   requireStatus(x.finish());closed=true;
   rank();return report(all);
  },
  filter(query,only){
   if(!closed)throw Error('Finish the input before filtering.');
   // Valid joined identifiers have at most 74 bytes. Anything longer
   // cannot match; retaining just 75 bytes still lets Rust decide.
   const prefix=encoder.encode(query.toLowerCase()).subarray(0,75);
   input().set(prefix);requireStatus(x.filtered(prefix.length,Number(only)));
   const d=read(output()),count=d.word();
   const rows=Array.from({length:Math.min(count,100)},d.group);
   d.done();return {count,rows};
  },
 };
}
