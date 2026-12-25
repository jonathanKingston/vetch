import {createWasmModel,totalDuration,chartLabels,loadWasmModel,maxBytes} from './model-bridge.mjs';
import {fixture} from './fixture.mjs';
const q=id=>document.getElementById(id);
const n=new Intl.NumberFormat('en-GB');
const fmt=x=>n.format(x);
function add(parent,tag,value){
 const e=document.createElement(tag);
 if(value!==undefined)e.textContent=value;
 parent.append(e);
 return e;
}
let compiled;
let last,serial=0;
function register(){
 if(!last)return;
 const {count,rows}=last.filter(q('filter').value,q('only').checked);
 const target=q('register');target.replaceChildren();
 for(const g of rows){
  const tr=add(target,'tr'),label=add(tr,'td',g.repo+' · '+g.job);add(label,'small',g.platform);
  add(tr,'td',fmt(g.failed));add(tr,'td',fmt(g.passed+g.failed+g.skipped));add(tr,'td',fmt(g.peak)+' ms');
 }
 q('shown').textContent='Showing '+fmt(rows.length)+' of '+fmt(count)+' matching groups.';
}
function show(data,session){
 last=session;q('results').hidden=false;
 q('totals').replaceChildren();
 for(const [label,value] of [['Passed',data.totals.passed],['Failed',data.totals.failed],['Skipped',data.totals.skipped],['Rejected',data.rejected],['Input records',data.lines],['Aggregate duration (ms)',totalDuration(data.totals)],['Groups',data.groupCount],['Input bytes',data.bytes]]){
   const cell=add(q('totals'),'div');add(cell,'span',fmt(value));add(cell,'small',label);
 }
 q('histogram').replaceChildren();
 const max=Math.max(1,...data.totals.histogram);
 data.totals.histogram.forEach((count,i)=>{
   const li=add(q('histogram'),'li');add(li,'span',chartLabels[i]);
   const meter=add(li,'meter');meter.max=max;meter.value=count;meter.setAttribute('aria-label',chartLabels[i]+': '+fmt(count)+' records');
   add(li,'span',fmt(count));
 });
 q('samples').replaceChildren();
 for(const f of data.failureSamples)add(q('samples'),'li','Line '+f.line+' · '+f.repo+' / '+f.job+' / '+f.platform+' · '+fmt(f.ms)+' ms');
 register();
}
async function run(event){
 event?.preventDefault(); const turn=++serial;
 const chunk=q('chunks').valueAsNumber, file=q('file').files[0];
 q('status').textContent='Analysing…';q('results').hidden=true;last=undefined;
 try{
  if(file?.size>maxBytes)throw RangeError('Input exceeds 8 MiB.');
  if(!Number.isInteger(chunk)||chunk<1||chunk>65536)throw RangeError('Chunk size must be 1 to 65,536 bytes.');
  compiled??=loadWasmModel().catch(e=>{compiled=undefined;throw e;});
  const model=await compiled;
  const data=file?new Uint8Array(await file.arrayBuffer()):fixture(Number(q('fixture').value));
  const session=createWasmModel(model);let untilYield=65536;const start=performance.now();
  for(let i=0;i<data.length;i+=chunk){
    if(turn!==serial)return;
    session.feed(data.subarray(i,i+chunk));
    if(i>=untilYield){untilYield=i+65536;await new Promise(resolve=>setTimeout(resolve,0));}
  }
  const report=session.finish(false);
  if(turn!==serial)return;
  show(report,session);
  q('status').textContent='Rust model · Direct Wasm · '+(file?'local input':'synthetic input')+' · '+(performance.now()-start).toFixed(1)+' ms (this run, including display)';
 }catch(e){if(turn===serial)q('status').textContent=e.message;}
}
document.querySelector('form').addEventListener('submit',run);
q('fixture').addEventListener('change',()=>{q('file').value='';run();});
q('filter').addEventListener('input',register);
q('only').addEventListener('change',register);
run();
