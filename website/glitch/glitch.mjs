const el=id=>document.getElementById(id), canvas=el('art'), ctx=canvas.getContext('2d');
const input=['block','tear','split','grain','scan','seed'];
const presets={tape:[16,58,13,26,22,173,0],chroma:[32,26,31,5,5,2281,1],signal:[4,91,22,43,57,9019,2]};
let source, rendered, original=false, style=0, raf=0, recipe, version=0, uploadVersion=0;
const assertOK=r=>{if(!r.ok)throw new Error('Could not load the selected engine.');return r;};
const modeLabels={wasm:'Direct Wasm',js:'Emitted JavaScript','js-vm':'Bytecode + JS VM','wasm-vm':'Bytecode + Wasm VM'};
const get=name=>fetch(name).then(assertOK).then(r=>r.arrayBuffer());
const vm=async isWasm=>{
  const [bin,runtime,module]=await Promise.all([get('./glitch.bin'),isWasm?import('../sequencer/clock/wasmvm.mjs'):import('../sequencer/clock/jsvm.mjs'),isWasm?get('../sequencer/clock/interpreter.wasm').then(x=>WebAssembly.compile(x)):null]);
  const run=runtime.createRuntime(module).load(new Uint8Array(bin)).exports.stream;
  const empty=new Uint8Array();
  return (...args)=>run(empty,...args);
};
const engines={wasm:async()=>(await WebAssembly.instantiate(await get('./glitch.wasm'))).instance.exports.row_recipe,
  js:async()=>((run)=>(...args)=>run(new Uint8Array(),...args))((await import('./emitted.mjs')).stream),'js-vm':()=>vm(false),'wasm-vm':()=>vm(true)};
const select=el('engine');
const ready=new Map();
async function switchEngine(){
  const mode=select.value, token=++version;
  try{
    if(!ready.has(mode))ready.set(mode,engines[mode]());
    const next=await ready.get(mode);
    if(token!==version)return;
    recipe=next;el('status').textContent='Using '+modeLabels[mode]+'.';schedule();
    history.replaceState(null,'','?mode='+encodeURIComponent(mode)+location.hash);
  }catch(error){if(token===version)el('status').textContent=error.message;ready.delete(mode);}
}
function sample(){
  const c=document.createElement('canvas');c.width=640;c.height=420;const g=c.getContext('2d');
  const sky=g.createLinearGradient(0,0,0,420);sky.addColorStop(0,'#182e40');sky.addColorStop(.72,'#875075');sky.addColorStop(1,'#ed8c61');g.fillStyle=sky;g.fillRect(0,0,640,420);
  const sun=g.createLinearGradient(0,93,0,321);sun.addColorStop(0,'#fff4a5');sun.addColorStop(1,'#e44762');g.fillStyle=sun;g.beginPath();g.arc(408,200,112,0,Math.PI*2);g.fill();
  for(let i=0;i<9;i++){g.fillStyle='rgba(248,225,193,'+(.13+i*.04)+')';g.fillRect(0,232+i*13,640,1+i%3);}
  function ridge(points,color){g.beginPath();g.moveTo(0,420);for(const [x,y] of points)g.lineTo(x,y);g.lineTo(640,420);g.closePath();g.fillStyle=color;g.fill();}
  ridge([[0,319],[67,259],[110,300],[174,224],[222,252],[262,220],[352,306],[410,273],[454,301],[528,248],[640,315]],'#49526c');
  ridge([[0,350],[73,308],[127,332],[250,269],[315,323],[389,295],[441,329],[512,296],[637,334]],'#243e48');
  ridge([[0,378],[70,353],[168,368],[274,345],[357,381],[501,336],[580,373],[640,342]],'#192e37');
  g.fillStyle='#f4dbb1';g.font='700 15px monospace';g.fillText('FIELD TRANSMISSION / 017',24,37);g.font='11px monospace';g.fillText('NIGHT RIDGE     21:06',24,395);
  g.strokeStyle='#e1cfaa';g.lineWidth=1;g.strokeRect(14,15,612,389);
  for(const [x,y] of [[74,81],[155,115],[250,62],[306,115],[555,66],[587,143],[43,148],[518,94]]){g.fillRect(x,y,2,2);}
  return g.getImageData(0,0,640,420);
}
function value(id){const n=Number(el(id).value);if(id==='block')return [4,8,16,32].includes(n)?n:16;return Math.min(Number(el(id).max),Math.max(Number(el(id).min),Number.isFinite(n)?Math.trunc(n):0));}
function clearPreset(){for(const b of document.querySelectorAll('[data-preset]'))b.setAttribute('aria-pressed','false');}
function loadPreset(name){
  const setting=presets[name];input.forEach((id,i)=>{el(id).value=setting[i];});
  style=setting[6];clearPreset();document.querySelector('[data-preset='+name+']').setAttribute('aria-pressed','true');schedule();
}
function schedule(){for(const id of input.slice(1,-1))el(id+'-v').value=value(id);if(!raf)raf=requestAnimationFrame(draw);}
function draw(){
  raf=0;
  if(!source)return;
  const {width:w,height:h,data}=source;
  if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}
  if(!recipe){ctx.putImageData(source,0,0);return;}
  const [block,tear,split,grain,scan,seed]=input.map(value);
  const result=new ImageData(w,h),o=result.data;
  for(let y=0;y<h;y++){
    const s=recipe(y,seed,block,tear,split,style)>>>0;
    const off=(s%256-120)*w/540|0, rgb=(s>>>8&255)*w/640|0, delta=(s>>>16&255);
    const dark=y%3===1?1-scan/115:1;const row=y*w*4;
    let random=(delta+seed*93+y*131)>>>0;
    const wrap=x=>((x%w)+w)%w;
    for(let x=0;x<w;x++){
      random=(Math.imul(random,1664525)+1013904223)>>>0;
      const n=((random>>>24)-128)*grain/196;
      const i=row+x*4, r=row+wrap(x+off+rgb)*4, g=row+wrap(x+off)*4,b=row+wrap(x+off-rgb)*4;
      o[i]=(data[r]+n)*dark;o[i+1]=(data[g+1]+n)*dark;o[i+2]=(data[b+2]+n)*dark;o[i+3]=255;
    }
  }
  rendered=result;
  ctx.putImageData(original?source:result,0,0);el('save').disabled=false;
}
for(const id of input)el(id).addEventListener('input',()=>{clearPreset();schedule();});
for(const b of document.querySelectorAll('[data-preset]'))b.onclick=()=>loadPreset(b.dataset.preset);
el('shuffle').onclick=()=>{clearPreset();el('seed').value=(value('seed')+1+crypto.getRandomValues(new Uint32Array(1))[0]%65520)%65521;schedule();};
function showOriginal(on){
  original=on;el('original').setAttribute('aria-pressed',String(on));el('original').textContent=on?'Show glitch':'Show original';
  el('caption').textContent=on?'Original image':'Glitch preview';
  if(rendered)ctx.putImageData(on?source:rendered,0,0);
}
el('original').onclick=()=>showOriginal(!original);
el('sample').onclick=()=>{uploadVersion++;el('upload').value='';source=sample();rendered=null;showOriginal(false);el('status').textContent='Sample restored.';schedule();};
el('upload').onchange=async()=>{
  const file=el('upload').files[0], token=++uploadVersion;
  if(!file)return;
  if(!['image/png','image/jpeg','image/webp'].includes(file.type)||file.size>12*1024*1024){el('status').textContent='Choose a PNG, JPEG or WebP image under 12 MiB.';return;}
  try{
    const bmp=await createImageBitmap(file);
    try{
      if(token!==uploadVersion)return;
      const scale=Math.min(1,720/Math.max(bmp.width,bmp.height)),c=document.createElement('canvas');
      c.width=Math.max(1,Math.round(bmp.width*scale));c.height=Math.max(1,Math.round(bmp.height*scale));
      const x=c.getContext('2d');x.fillStyle='#f5efe0';x.fillRect(0,0,c.width,c.height);x.drawImage(bmp,0,0,c.width,c.height);
      source=x.getImageData(0,0,c.width,c.height);rendered=null;showOriginal(false);el('status').textContent='Image opened locally.';schedule();
    }finally{bmp.close();}
  }catch{if(token===uploadVersion)el('status').textContent='That image could not be decoded.';}
};
el('save').onclick=()=>{
  if(!rendered)return;
  const c=document.createElement('canvas');c.width=rendered.width;c.height=rendered.height;c.getContext('2d').putImageData(rendered,0,0);
  c.toBlob(blob=>{if(!blob){el('status').textContent='Could not save the PNG.';return;}const url=URL.createObjectURL(blob),a=document.createElement('a');a.href=url;a.download='vetch-glitch-'+value('seed')+'.png';a.click();setTimeout(()=>URL.revokeObjectURL(url),1500);},'image/png');
};
select.onchange=switchEngine;source=sample();loadPreset('tape');
const requested=new URLSearchParams(location.search).get('mode');
if(requested&&Object.hasOwn(engines,requested))select.value=requested;
switchEngine();
