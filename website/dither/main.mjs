import {loadEngine,inkMask,labels} from './engine.mjs';
const $=id=>document.getElementById(id), engine=$('engine'), status=$('status'), before=$('before'),after=$('after'),save=$('save'),photo=$('photo');
const ctx=before.getContext('2d',{willReadFrequently:true}), print=after.getContext('2d');
let seq=0,imageSeq=0;
function geometry(w,h){before.width=after.width=w;before.height=after.height=h}
function sample(){
  geometry(336,224);
  const sky=ctx.createLinearGradient(0,0,0,224);sky.addColorStop(0,'#d1af92');sky.addColorStop(1,'#fff9cd');ctx.fillStyle=sky;ctx.fillRect(0,0,336,224);
  const sun=ctx.createRadialGradient(227,68,1,227,68,37);sun.addColorStop(0,'#fff8b3');sun.addColorStop(1,'#eda963');ctx.fillStyle=sun;ctx.beginPath();ctx.arc(227,68,37,0,2*Math.PI);ctx.fill();
  for(const [base,amp,dark,light] of [[124,17,'#8b6175','#bd9286'],[151,21,'#5f526e','#a57981'],[179,29,'#344b5b','#617975'],[213,36,'#253a3f','#527159']]){
    const grad=ctx.createLinearGradient(0,base-amp,0,224);grad.addColorStop(0,light);grad.addColorStop(1,dark);ctx.fillStyle=grad;ctx.beginPath();ctx.moveTo(0,224);
    for(let x=0;x<=336;x++)ctx.lineTo(x,base+amp*(.7*Math.sin(x/55+base)+.19*Math.sin(x/18+base)+.1*Math.sin(x/7)));
    ctx.lineTo(336,224);ctx.fill();
  }
}
async function update(){
  const ticket=++seq,mode=engine.value;save.disabled=true;status.textContent='Rendering…';
  try {
    const code=await loadEngine(mode);
    if(ticket!==seq)return;
    const w=before.width,h=before.height,rgba=ctx.getImageData(0,0,w,h).data,luma=new Uint8Array(w*h);
    for(let i=0;i<luma.length;i++)luma[i]=(54*rgba[i*4]+183*rgba[i*4+1]+19*rgba[i*4+2]+128)>>8;
    const mask=inkMask(code,luma,w,h), image=print.createImageData(w,h);
    for(let i=0;i<mask.length;i++)image.data.set(mask[i]?[37,67,60,255]:[248,239,217,255],i*4);
    print.putImageData(image,0,0);status.textContent=`Printed ${w} × ${h} pixels using ${labels[mode]}.`;save.disabled=false;
  }catch(e){if(ticket===seq)status.textContent=`Could not render: ${e.message}`}
}
const requested=new URLSearchParams(location.search).get('engine');
if(Object.hasOwn(labels,requested))engine.value=requested;
engine.addEventListener('change',()=>{
  const url=new URL(location.href);url.searchParams.set('engine',engine.value);history.replaceState(null,'',url);update();
});
$('sample').addEventListener('click',()=>{++imageSeq;photo.value='';sample();update()});
photo.addEventListener('change',async()=>{
  const file=photo.files[0];if(!file)return;
  const ticket=++imageSeq;
  if(file.size>12*1024*1024||!/^image\/(png|jpeg|webp)$/.test(file.type)){status.textContent='Pick a PNG, JPEG or WebP under 12 MiB.';return}
  try{
    const b=await createImageBitmap(file);
    try{
      if(ticket!==imageSeq)return;
      const scale=Math.min(1,384/Math.max(b.width,b.height));
      geometry(Math.max(1,Math.round(b.width*scale)),Math.max(1,Math.round(b.height*scale)));
      ctx.fillStyle='#f8efd9';ctx.fillRect(0,0,before.width,before.height);ctx.drawImage(b,0,0,before.width,before.height);
      await update();
    }finally{b.close()}
  }catch{if(ticket===imageSeq)status.textContent='Could not decode that image.'}
});
save.addEventListener('click',()=>after.toBlob(blob=>{if(!blob)return;const url=URL.createObjectURL(blob);const a=document.createElement('a');a.href=url;a.download='two-ink-print.png';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000)},'image/png'));
sample();update();
