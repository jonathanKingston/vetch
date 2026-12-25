import {createExplorer,totalDuration,chartLabels,loadKernel,maxBytes} from './explorer.mjs';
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
const cache=new Map();
const modes={js:"Emitted JS",wasm:"Direct Wasm","js-vm":"Shared binary via JS VM","wasm-vm":"Shared binary via Wasm VM"};
let last,serial=0;
function register(){
 if(!last)return;
 const query=q('filter').value.toLowerCase();
 const list=last.groups.filter(g=>(!q('only').checked||g.failed>0)&&[g.repo,g.job,g.platform].join(' ').includes(query));
 list.sort((a,b)=>b.failed-a.failed||b.peak-a.peak||a.repo.localeCompare(b.repo));
 const target=q('register');target.replaceChildren();
 for(const g of list.slice(0,100)){
  const tr=add(target,'tr'),label=add(tr,'td',g.repo+' · '+g.job);add(label,'small',g.platform);
  add(tr,'td',fmt(g.failed));add(tr,'td',fmt(g.passed+g.failed+g.skipped));add(tr,'td',fmt(g.peak)+' ms');
 }
 q('shown').textContent='Showing '+fmt(Math.min(100,list.length))+' of '+fmt(list.length)+' matching groups.';
}
function show(data){
 last=data;q('results').hidden=false;
 q('totals').replaceChildren();
 for(const [label,value] of [['Passed',data.totals.passed],['Failed',data.totals.failed],['Skipped',data.totals.skipped],['Rejected',data.rejected],['Input records',data.lines],['Aggregate duration (ms)',totalDuration(data.totals)],['Groups',data.groups.length],['Input bytes',data.bytes]]){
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
 const mode=q('mode').value, chunk=q('chunks').valueAsNumber, file=q('file').files[0];
 q('status').textContent='Analysing…';q('results').hidden=true;last=undefined;
 try{
  if(file?.size>maxBytes)throw RangeError('Input exceeds 8 MiB.');
  if(!Number.isInteger(chunk)||chunk<1||chunk>65536)throw RangeError('Chunk size must be 1 to 65,536 bytes.');
  if(!cache.has(mode))cache.set(mode,loadKernel(mode).catch(e=>{cache.delete(mode);throw e;}));
  const kernel=await cache.get(mode);
  const data=file?new Uint8Array(await file.arrayBuffer()):fixture(Number(q('fixture').value));
  const session=createExplorer(kernel);let untilYield=65536;const start=performance.now();
  for(let i=0;i<data.length;i+=chunk){
    if(turn!==serial)return;
    session.feed(data.subarray(i,i+chunk));
    if(i>=untilYield){untilYield=i+65536;await new Promise(resolve=>setTimeout(resolve,0));}
  }
  const report=session.finish();
  if(turn!==serial)return;
  show(report);
  q('status').textContent=modes[mode]+' · '+(file?'local input':'synthetic input')+' · '+(performance.now()-start).toFixed(1)+' ms (this run, including display)';
 }catch(e){if(turn===serial)q('status').textContent=e.message;}
}
document.querySelector('form').addEventListener('submit',run);
q('mode').addEventListener('change',()=>{const url=new URL(location.href);if(q('mode').value!=='js')url.searchParams.set('mode',q('mode').value);else url.searchParams.delete('mode');history.replaceState(null,'',url);run();});
q('fixture').addEventListener('change',()=>{q('file').value='';run();});
q('filter').addEventListener('input',register);
q('only').addEventListener('change',register);
const requested=new URL(location.href).searchParams.get('mode');q('mode').value=Object.hasOwn(modes,requested)?requested:'js';run();
