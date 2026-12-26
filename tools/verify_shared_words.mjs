// Exercise actual checked LLBC, the reference interpreter, restricted Oxc
// and the production implementation over one native Rust oracle.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [bin,source,native,reference,dir] = process.argv.slice(2).map(x=>resolve(x));
mkdirSync(dir);
const file=name=>join(dir,name);
const write=(path,value)=>writeFileSync(path,JSON.stringify(value),{flag:'wx'});
const call=(bin,args,input)=>spawnSync(bin,args,{input,encoding:'utf8',timeout:60000,maxBuffer:4*1024*1024});
function result(cmd,args,input){
  const r=call(cmd,args,input);
  requireProcessSuccess(r,cmd);
  return r.stdout.trim().split('\n');
}
const roots=['mul_u32','div_u32','rem_u32','and_u32','or_u32','xor_u32','not_u32',
  'shl_u32','shr_u32','low_byte','pack','even'];
const manifest=file('roots.json');
write(manifest,{roots,exports:roots.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
const emit = join(bin,'scalar-unit-emit');
for (const name of ['first','repeat']) result(emit,['llbc',source,manifest,file(name+'.mjs')]);
for (const ext of ['mjs','d.mts']) {
  assert.deepEqual(readFileSync(file('first.'+ext)),readFileSync(file('repeat.'+ext)));
}
const live=await import(pathToFileURL(file('first.mjs')));
const old=await import(pathToFileURL(reference));
assert.deepEqual(Object.keys(live).sort(),roots.slice().sort());
const rows=[];
const edges=[0,1,2,3,15,16,31,32,33,255,65535,65536,65537,0x7fffffff,0x80000000,0xfffffffe,0xffffffff];
let seed=0x599b138f;
function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed;}
for(const key of roots) {
  const unary=['low_byte','even','not_u32'].includes(key);
  for(const a of edges) {
    if(unary) rows.push([key,a]);
    else for(const b of edges) rows.push([key,a,b]);
  }
  for(let i=0;i<256;i++) {
    const a=random(),b=random();
    rows.push(unary?[key,a]:[key,a,(key==='shl_u32'||key==='shr_u32')?b%40:b]);
  }
}
const input=rows.map(row=>row.join(' ')).join('\n')+'\n';
const rust=result(native,[],input);
const core=result(join(bin,'scalar-unit-check'),['llbc',source,manifest],
  rows.map(([name,...args])=>[roots.indexOf(name),...args].join(' ')).join('\n')+'\n');
assert.equal(rust.length,rows.length);
assert.deepEqual(core,rust);
for(const [index,[name,...args]] of rows.entries()){
  for(const m of [old,live]) {
    if(rust[index]==='panic') assert.throws(()=>m[name](...args),/^Error: Rust panic$/);
    else assert(Object.is(m[name](...args),JSON.parse(rust[index])),rows[index].join(' '));
  }
}
let touches=0;
const poison={[Symbol.toPrimitive](){touches++; return 1;}};
for(const name of roots){
  for(const invalid of [undefined,null,true,poison,0n,NaN,Infinity,-1,1.5,0x100000000]){
    assert.throws(()=>live[name](invalid,1),RangeError);
    if(live[name].length===2) assert.throws(()=>live[name](1,invalid),RangeError);
  }
  assert(Object.is(live[name](-0,3),old[name](-0,3)),name+' signed zero');
}
assert.equal(touches,0);
for(const op of ['div_u32','rem_u32']) assert.throws(()=>live[op](0,-0),/^Error: Rust panic$/);

const raw=JSON.parse(readFileSync(source));
function refuse(selected,tag,edit){
  const changed=structuredClone(raw);
  const declaration=llbcDecls(changed.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem?.Ident?.[0]===selected);
  const expression=declaration.body.Structured.body.statements.map(s=>s.kind.Assign?.[1].BinaryOp)
    .find(x=>x && typeof x[0]==='object');
  assert(expression);
  edit(expression);
  const path=file(tag+'.llbc'), js=file(tag+'.mjs');
  write(path,changed);
  const rejection=call(emit,['llbc',path,manifest,js]);
  const msg='scalar unit refused: scalar Core refuses statement/effect';
  requireLeanRejection(rejection,tag,msg);
  assert.equal(rejection.stderr,msg+'\n');
  assert(!existsSync(js) && !existsSync(file(tag+'.d.mts')));
}
for(const [name,key] of [['mul_u32','Mul'],['div_u32','Div'],['rem_u32','Rem'],['shl_u32','Shl'],['shr_u32','Shr']]){
  refuse(name,'wrap-'+key,([op])=>{assert.equal(op[key],'Panic');op[key]='Wrap';});
}
for(const [key,value] of [['negative','-1'],['malformed','016'],['too-wide','2147483648']]){
  refuse('pack',key,([,,rhs])=>{rhs.Const.Untagged.kind.Integer.Signed[1]=value;});
}
refuse('pack','wrong-tag',([,,rhs])=>{rhs.Const.Untagged.kind.Integer.Signed[0]='I16';});
console.log('Checked u32 operations:',roots.length,'exports,',rows.length,'native/Core/production/Oxc cases including',
  rust.filter(x=>x==='panic').length,'traps, nine malformed or unsupported inputs refused');
