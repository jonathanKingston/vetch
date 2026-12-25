import {importTrace,MAX_BYTES} from './importer.mjs';
const el=id=>document.getElementById(id);
const ns='http://www.w3.org/2000/svg', svg=el('diagram');
const colors={ink:'#305346',plum:'#633b52',silt:'#bba370',pale:'#e0d3b6',mint:'#92ab8d',ash:'#6a7866'};
let data,current,index=0,nonce=0;
function node(type,attrs,text=''){
 const out=document.createElementNS(ns,type);
 for(const [k,v] of Object.entries(attrs))out.setAttribute(k,v);
 if(text)out.textContent=text;
 svg.append(out);
 return out;
}
const text=(x,y,value,attrs={})=>node('text',{x,y,...attrs},value);
const rect=(x,y,width,height,fill,attrs={})=>node('rect',{x,y,width,height,fill,...attrs});
const circle=(cx,cy,r,fill,attrs={})=>node('circle',{cx,cy,r,fill,...attrs});
function line(x1,y1,x2,y2,stroke=colors.ink,attrs={}){node('line',{x1,y1,x2,y2,stroke,'stroke-width':2,...attrs});}
function diagram(id,phase){
 svg.replaceChildren();
 rect(8,8,584,294,'#eee4cf',{stroke:'#c3b398'});
 if(id==='sets'){
  const solved=phase==='done',showA=['split','goal','half','done'].includes(phase),showB=['split','goal','half','done'].includes(phase);
  circle(235,143,103,showA?'#9caf90':'#c5ceab',{opacity:.77,stroke:colors.ink,'stroke-width':3});
  circle(365,143,103,showB?'#b8909d':'#d1aab6',{opacity:.68,stroke:colors.plum,'stroke-width':3});
  circle(300,143,8,colors.ink,{stroke:'#fbf5e7','stroke-width':3});text(310,138,'x');
  text(191,139,'A');text(395,139,'B');
  const labels=phase==='half'?['B proved','A to prove']:solved?['B proved','A proved']:phase==='goal'?['Goal 1: B','Goal 2: A']:phase==='split'?['x ∈ A','x ∈ B']:['Hypothesis: x ∈ A ∩ B'];
  labels.forEach((s,i)=>text(labels.length===1?300:193+i*214,278,s,{'text-anchor':'middle'}));
 }else if(id==='induction'){
  for(let i=0;i<5;i++){
   const x=63+i*100,y=219-i*33,hot=phase==='base'?i===0:phase==='step'?(i===2||i===3):phase==='done';
   rect(x,y,84,39,hot?(i===3&&phase==='step'?colors.plum:colors.ink):colors.pale,{rx:2,stroke:hot?'none':colors.silt});
   text(x+42,y+26,['0','1','n','n + 1','…'][i],{'text-anchor':'middle',class:hot?"hot-label":""});
  }
  if(phase==='step'||phase==='done'){line(320,177,370,149,colors.plum,{'stroke-dasharray':'3 4'});text(395,196,'successor',{'text-anchor':'middle'});}
  text(300,284,phase==='start'?'Every natural number':phase==='base'?'Prove the base row':phase==='step'?'Use n to reach n + 1':'Base and successor proved',{'text-anchor':'middle'});
 }else{
  const show=phase!=='start',fill=phase==='done'?colors.ink:colors.plum;
  for(let group=0;group<2;group++){
   const x=95+220*group;
   rect(x,79,190,122,show?'#e2cfb6':'none',{rx:5,stroke:show?fill:colors.silt,'stroke-width':2,'stroke-dasharray':show?'':'5 5'});
   for(let dot=0;dot<3;dot++)circle(x+46+48*dot,139,14,show?fill:colors.ash);
  }
  text(300,45,'For each n: 6 = 3 + 3',{'text-anchor':'middle'});
  text(300,251,show?'Two groups per n → 2n groups':'Can we make groups of three?',{'text-anchor':'middle'});
 }
}
function paint(){
 const step=current.steps[index], proof=el('state');
 el('name').textContent=current.name;el('subtitle').textContent=current.subtitle;
 el('version').textContent=current.local?'Local file · unverified':'Checked with Lean 4.36.0';
 el('position').textContent=`${index+1} of ${current.steps.length}`;
 proof.textContent=step.state===''?'No goals (Lean recorded an empty state).':step.state;
 el('previous').disabled=index===0; el('next').disabled=index===current.steps.length-1;
 for(const b of el('progress').children)b.getAttribute('data-step')===String(index)?b.setAttribute('aria-current','step'):b.removeAttribute('aria-current');
 el('figure').hidden=!!current.local;el('source-box').hidden=!!current.local;
 if(!current.local){
  diagram(current.id,step.diagram);
  el('figure-caption').textContent=step.note;
  for(const line of el('source').children)line.classList.toggle('active',Number(line.dataset.line)===step.line);
 }
}
function change(next){index=Math.max(0,Math.min(current.steps.length-1,next));paint();}
function show(example){
 current=example;index=0;
 for(const button of document.querySelectorAll('[data-example]'))button.setAttribute('aria-pressed',String(button.dataset.example===example.id));
 const names=example.steps.map((step,i)=>{
  const b=document.createElement('button');b.type='button';b.dataset.step=i;b.textContent=i+1;
  b.setAttribute('aria-label',`Step ${i+1}${step.line?' · line '+step.line:''}`);
  b.addEventListener('click',()=>change(i));return b;
 });
 el('progress').replaceChildren(...names);
 if(!example.local){
  const lines=example.source.trimEnd().split('\n').map((value,i)=>{
   const line=document.createElement('span');line.className='line';line.dataset.line=i+1;
   const num=document.createElement('i');num.setAttribute('aria-hidden','true');num.textContent=i+1;line.append(num,value);return line;
  });
  el('source').replaceChildren(...lines);el('download').href=example.file;
 }
 paint();
}
for(const b of document.querySelectorAll('[data-example]'))b.addEventListener('click',()=>{const wanted=data?.examples.find(e=>e.id===b.dataset.example);if(wanted)show(wanted);});
el('previous').addEventListener('click',()=>change(index-1));el('next').addEventListener('click',()=>change(index+1));
el('inspect').addEventListener('keydown',event=>{
 if(!current||!['ArrowLeft','ArrowRight','Home','End'].includes(event.key))return;
 event.preventDefault();change(event.key==='Home'?0:event.key==='End'?current.steps.length-1:index+(event.key==='ArrowLeft'?-1:1));
});
el('file').addEventListener('change',async event=>{
 const i=++nonce,file=event.target.files?.[0];if(!file)return;
 try{
  if(file.size>MAX_BYTES)throw Error('Use a JSONL trace under 256 KiB.');
  const steps=importTrace(await file.text());
  if(i!==nonce)return;
  show({id:'local',name:'Local proof trace',subtitle:'Source lines are reported by the capture. Imported states are not checked here.',steps,local:true});
  el('import-status').textContent=`Opened ${steps.length} local states.`;
  el('inspect').focus();
 }catch(error){if(i===nonce)el('import-status').textContent=error.message;}
 finally{if(i===nonce)event.target.value='';}
});
try{
 const response=await fetch('./proofs.json');if(!response.ok)throw Error('Could not load the examples.');
 data=await response.json();show(data.examples[0]);
}catch(error){el('state').textContent=error.message;el('previous').disabled=el('next').disabled=true;}
