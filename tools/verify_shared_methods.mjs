// A successful Option payload can be zero. Compare both the unchanged Rust
// consumer and an independent sentinel consumer of the very same methods.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [bin,source,native,reference,dir] = process.argv.slice(2).map(x=>resolve(x));
mkdirSync(dir);
const file = name=>join(dir,name);
const write = (path,data)=>writeFileSync(path,JSON.stringify(data),{flag:'wx'});
const call = (cmd,args,input)=>spawnSync(cmd,args,{input,encoding:'utf8',timeout:60_000,maxBuffer:4*1024*1024});
function run(cmd,args,input) {
  const r = call(cmd,args,input);
  if (r.status!==0) console.error(r.stderr);
  requireProcessSuccess(r,cmd);
  return r.stdout.trim().split('\n');
}
const legacy = await import(pathToFileURL(reference));
const roots = Object.keys(legacy);
assert.equal(roots.length,23);
const signedSlot = (name,i)=>name.endsWith('_i32') && (i===0 || !name.includes('_sh'));
const manifest = file('methods.json');
write(manifest,{roots,exports:roots.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
const emit = join(bin,'scalar-unit-emit');
const check = join(bin,'scalar-unit-check');
const compile = (src,name)=>run(emit,['llbc',src,manifest,file(name+'.mjs')]);
compile(source,'actual');
compile(source,'repeat');
for (const suffix of ['mjs','d.mts']) {
  assert.deepEqual(readFileSync(file('actual.'+suffix)),readFileSync(file('repeat.'+suffix)));
}
const live = await import(pathToFileURL(file('actual.mjs')));
assert.deepEqual(Object.keys(live),roots);

const unsigned = [0,1,2,3,15,16,31,32,33,63,64,255,65535,65536,65537,
  0x7fffffff,0x80000000,0x80000001,0xfffffffe,0xffffffff];
const signed = [-0x80000000,-0x7fffffff,-65536,-46341,-46340,-33,-2,-1,0,1,2,31,32,46340,46341,65535,65536,0x7ffffffe,0x7fffffff];
let seed = 0xdbbe9237;
const next = ()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
const rows = [];
for (const name of roots) {
  const n = name.includes('_neg_') ? 1 : 2;
  assert.equal(live[name].length,n);
  const edges = i=>signedSlot(name,i)?signed:unsigned;
  const random = i=>signedSlot(name,i)?next()|0:next();
  for (const a of edges(0)) {
    if (n===1) rows.push([name,a]);
    else for (const b of edges(1)) rows.push([name,a,b]);
  }
  for (let i=0;i<256;i++) rows.push(n===1 ? [name,random(0)] : [name,random(0),random(1)]);
}
const batch = rows=>rows.map(row=>row.join(' ')).join('\n')+'\n';
const rust = run(native,[],batch(rows));
const core = (src,input)=>run(check,['llbc',src,manifest],batch(
  input.map(([name,...args])=>[roots.indexOf(name),...args])));
assert.equal(rust.length,rows.length);
assert.deepEqual(core(source,rows),rust);
for (const [i,[name,...args]] of rows.entries()) {
  const expected = JSON.parse(rust[i]);
  for (const api of [legacy,live]) assert.equal(api[name](...args),expected,rows[i].join(' '));
}
let touches=0,guards=0;
const poison = {[Symbol.toPrimitive](){touches++;return 1;}};
for (const name of roots) {
  for (const args of [[-0,-0],[-0,0],[0,-0],[-0,1],[1,-0],[-0,0xffffffff]]) {
    if (args.some((v,i)=>signedSlot(name,i) && (Object.is(v,-0) || v>0x7fffffff))) continue;
    assert.equal(live[name](...args),legacy[name](...args),name+' signed zero');
  }
  for (let index=0;index<live[name].length;index++) {
    const outOfRange=signedSlot(name,index)?[-0,-0x80000001,0x80000000]:[-1,0x100000000];
    for (const bad of [poison,undefined,null,true,'1',1n,NaN,Infinity,0.5,...outOfRange]) {
      const args=[1,1]; args[index]=bad;
      for (const api of [legacy,live]) assert.throws(()=>api[name](...args),RangeError);
      guards++;
    }
  }
}
assert.equal(touches,0);
const raw = JSON.parse(readFileSync(source));
const find = (doc,name)=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem?.Ident?.[0]===name);
const sentinel = structuredClone(raw);
const body = find(sentinel,'or_zero').body;
let replaced=0;
function markNone(node) {
  if (!node || typeof node!=='object') return;
  const literal = node.Const?.Untagged.kind.Integer?.Unsigned;
  if (literal) {
    assert.deepEqual(literal,['U32','0']);
    literal[1]='12345';
    replaced++;
  }
  for (const child of Object.values(node)) markNone(child);
}
markNone(body);
assert.equal(replaced,1);
write(file('other.llbc'),sentinel);
compile(file('other.llbc'),'other');
const other = await import(pathToFileURL(file('other.mjs')));
const probes = [
  ['checked_add_u32',0,0],['checked_sub_u32',3,3],['checked_mul_u32',0,9],
  ['checked_div_u32',1,2],['checked_rem_u32',4,2],
  ['checked_add_u32',0xffffffff,1],['checked_sub_u32',2,3],['checked_mul_u32',65536,65536],
  ['checked_div_u32',4,0],['checked_rem_u32',4,0],
];
assert.deepEqual(core(file('other.llbc'),probes),probes.map((_,i)=>i<5?'0':'12345'));
for (const [i,[name,...args]] of probes.entries()) assert.equal(other[name](...args),i<5?0:12345);

const identity='invalid inherent integer method identity';
const signature='invalid inherent integer method signature or call';
let refusals=0;
function refuse(label,diagnostic,mutate,root='checked_add_u32') {
  const input=structuredClone(raw);
  const owner=find(input,root);
  const call=owner.body.Structured.body.statements.find(s=>s.kind.Call).kind.Call;
  const id=call.call.func.Regular.kind.Fun;
  const decl=input.translated.fun_decls[id].Ok;
  mutate({decl,call,input});
  const path=file(label+'.llbc'), js=file(label+'.mjs');
  write(path,input);
  const r=callProcess(path,js);
  const msg='scalar unit refused: '+diagnostic;
  requireLeanRejection(r,label,msg);
  assert.equal(r.stderr,msg+'\n',label);
  assert.equal(r.stdout,'',label);
  assert(!existsSync(js) && !existsSync(file(label+'.d.mts')),label);
  refusals++;
}
function callProcess(path,js) {return call(emit,['llbc',path,manifest,js]);}
refuse('local',identity,({decl})=>{decl.item_meta.is_local=true;});
refuse('method',identity,({decl})=>{llbcPath(decl.item_meta.name)[3].Ident[0]='checked_mul';});
refuse('disambiguator',identity,({decl})=>{llbcPath(decl.item_meta.name)[0].Ident[1]=1;});
refuse('duplicate',identity,({input,decl})=>{
  const slots=input.translated.fun_decls;
  slots.push({Ok:{...decl,def_id:slots.length}});
});
refuse('source',identity,({decl})=>{decl.src='Normal';});
refuse('binder',identity,({decl})=>{llbcPath(decl.item_meta.name)[2].Impl.Ty.kind='TraitImplBlock';});
refuse('body',identity,({decl})=>{decl.body='Missing';});
refuse('abi',signature,({decl})=>{decl.signature.abi='C';});
refuse('unsafe',signature,({decl})=>{decl.signature.is_unsafe=true;});
refuse('width',signature,({decl})=>{decl.signature.inputs[1].Untagged.Scalar.Integer.Unsigned='U8';});
refuse('result',signature,({decl})=>{decl.signature.output.Untagged.Adt.id++;});
refuse('safety',signature,({call})=>{call.call.safety='Unsafe';});
refuse('generic',signature,({call})=>{call.call.func.Regular.generics.types.push({});});
refuse('arity',signature,({call})=>{call.call.args.pop();});
refuse('wrong-operand',signature,({call})=>{call.call.args[0].Move.ty.Untagged.Scalar.Integer.Unsigned='U8';});
refuse('unwind','scalar Core refuses call unwind effects',({call})=>{call.on_unwind.statements.at(-1).kind='Return';});
refuse('signed-result',signature,({decl})=>{
  decl.signature.output.Untagged.Adt.generics.types[0].Untagged.Scalar.Integer={Unsigned:'U32'};
},'checked_neg_i32');
refuse('signed-amount',signature,({decl})=>{
  decl.signature.inputs[1]=decl.signature.inputs[0];
},'wrapping_shr_i32');
refuse('signed-binder',identity,({decl})=>{
  llbcPath(decl.item_meta.name)[2].Impl.Ty.skip_binder.Untagged.Scalar.Integer={Unsigned:'U32'};
},'wrapping_mul_i32');
console.log('Shared integer methods',roots.length,'exports,',rows.length,'native/Core/production/Oxc rows,',
  guards,'invalid arguments,',probes.length,'Option observations,',refusals,'source refusals');
