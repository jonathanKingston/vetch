import { loadScanner } from './kernel.mjs';
const form=document.querySelector('form');
const result=document.querySelector('#result');
const mode=document.querySelector('#scanner-mode');
const detail=document.querySelector('#scanner-mode-detail');
const details={
  js:'Emitted JavaScript · same Rust scanner, native JavaScript byte views.',
  wasm:'Direct Rust → Wasm · same scanner, fixed 64 KiB chunk buffer.',
  'js-vm':'Shared bytecode · the JavaScript interpreter runs the real scanner program.',
  'wasm-vm':'Shared bytecode · the WebAssembly interpreter runs the very same program.',
};
let latest=0;
async function run(event) {
  event?.preventDefault();
  const generation=++latest;
  if (!form.checkValidity()) { result.value='Enter a whole chunk size from 1 to 65,536.'; return; }
  const bytes=new TextEncoder().encode(document.querySelector('#source').value);
  const chunk=document.querySelector('#chunk').valueAsNumber;
  const choice=mode.value;
  detail.textContent=details[choice];
  result.value='Loading scanner…';
  try {
    const scan=await loadScanner(choice);
    if (generation!==latest) return;
    let state={phase:0,headings:0};
    for (let i=0;i<bytes.length;i+=chunk) state=scan(bytes.subarray(i,i+chunk),state.phase,state.headings);
    result.value=state.headings+(state.headings===1?' heading marker':' heading markers')+' · '+bytes.length+' UTF-8 bytes';
  } catch { if(generation===latest) result.value='The selected scanner could not run.'; }
}
form.addEventListener('submit',run);
form.addEventListener('invalid',()=>{latest++;result.value='Enter a whole chunk size from 1 to 65,536.';},true);
mode.addEventListener('change',()=>{
  const url=new URL(location.href);
  if(mode.value!=='js')url.searchParams.set('mode',mode.value);
  else url.searchParams.delete('mode');
  history.replaceState(null,'',url);
  run();
});
const requested=new URL(location.href).searchParams.get('mode');
mode.value=Object.hasOwn(details,requested)?requested:'js';
run();
