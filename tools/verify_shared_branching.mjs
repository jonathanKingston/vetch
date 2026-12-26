// Complete input, all roots, both panic sites and the observable join.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [bin,source,native,reference,dir]=process.argv.slice(2).map(x=>resolve(x));
mkdirSync(dir);
const file=name=>join(dir,name);
const write=(name,data)=>writeFileSync(name,JSON.stringify(data),{flag:'wx'});
const call=(exe,args,input)=>spawnSync(exe,args,{input,encoding:'utf8',timeout:60_000});
function run(exe,args,input) {
  const result=call(exe,args,input);
  if (result.status!==0) console.error(result.stderr);
  requireProcessSuccess(result,exe);
  return result.stdout.trim().split('\n');
}
const old=await import(pathToFileURL(reference));
const roots=Object.keys(old);
assert.deepEqual(roots,['both','classify','different_bool','different_u32','either','equal_bool','equal_u32']);
const manifest=file('roots.json');
write(manifest,{roots,exports:roots.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
const emit=join(bin,'scalar-unit-emit'),check=join(bin,'scalar-unit-check');
const args=(src,label)=>['llbc',src,manifest,file(label+'.mjs')];
for (const label of ['shared','repeat']) run(emit,args(source,label));
for (const suffix of ['mjs','d.mts']) {
  assert.deepEqual(readFileSync(file('shared.'+suffix)),readFileSync(file('repeat.'+suffix)));
}
const js=await import(pathToFileURL(file('shared.mjs')));
assert.deepEqual(Object.keys(js),roots);
const flags=[true,false], nums=[0,1,2,3,4,7,8,31,0x7fffffff,0x80000000,0xfffffffe,0xffffffff];
const rows=[];
for(const x of flags) for(const y of flags) {
  for(const n of ['equal_bool','different_bool']) rows.push([n,x,y]);
  for(const z of flags) for(const n of ['both','either']) rows.push([n,x,y,z]);
}
for(const x of nums) {
  for(const y of nums) for(const n of ['equal_u32','different_u32']) rows.push([n,x,y]);
  for(const trap of flags) rows.push(['classify',x,trap]);
}
const lines=cases=>cases.map(row=>row.join(' ')).join('\n')+'\n';
const core=(src,cases)=>run(check,['llbc',src,manifest],lines(cases.map(([n,...a])=>[roots.indexOf(n),...a])));
const rust=run(native,[],lines(rows));
assert.equal(rust.length,rows.length);
assert.deepEqual(core(source,rows),rust);
for(const [i,[name,...a]] of rows.entries()) {
  for(const m of [old,js]) {
    if(rust[i]==='panic') assert.throws(()=>m[name](...a),/^Error: Rust panic$/);
    else assert.equal(m[name](...a),JSON.parse(rust[i]));
  }
}
let touches=0;
const poison={[Symbol.toPrimitive](){touches++;return 0;}};
for(const m of [old,js]) {
  assert.throws(()=>m.classify(poison,true),RangeError);
  assert.throws(()=>m.classify(3,poison),TypeError);
  assert.throws(()=>m.both(false,true,poison),TypeError);
}
assert.equal(touches,0);
const doc=JSON.parse(readFileSync(source));
const body=(d,n)=>llbcDecls(d.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===n).body.Structured.body.statements;
const choice=s=>s.find(v=>v.kind.Switch).kind.Switch;
// Change the actual increment. Normal continuations must observe the write
// exactly once. The early return must not observe it and panic must not join.
const changed=structuredClone(doc);
const increment=choice(body(changed,'subject')).branches.flatMap(b=>b.statements)
  .find(s=>s.kind.Assign?.[1].BinaryOp).kind.Assign[1].BinaryOp[2].Const.Untagged.kind.Integer.Unsigned;
assert.deepEqual(increment,['U32','1']);
increment[1]='5';
const variant=file('five.llbc');
write(variant,changed);
run(emit,args(variant,'five'));
const modified=await import(pathToFileURL(file('five.mjs')));
const probes=[['classify',7,false],['classify',2,false],['classify',3,false],['classify',2,true]];
assert.deepEqual(core(variant,probes),['15','50','panic','panic']);
assert.equal(modified.classify(7,false),15);
assert.equal(modified.classify(2,false),50);
assert.throws(()=>modified.classify(3,false),/^Error: Rust panic$/);
assert.throws(()=>modified.classify(2,true),/^Error: Rust panic$/);
let count=0;
function refuse(label,message,edit) {
  const d=structuredClone(doc);
  const statements=body(d,'classify'), sw=choice(statements);
  edit(statements,sw,sw.branches.map(b=>b.statements));
  const path=file(label+'.llbc');
  write(path,d);
  const p=call(emit,args(path,label));
  const expected='scalar unit refused: '+message;
  requireLeanRejection(p,label,expected);
  assert.equal(p.stdout,'');
  assert.equal(p.stderr,expected+'\n',label);
  assert(!existsSync(file(label+'.mjs')) && !existsSync(file(label+'.d.mts')));
  count++;
}
refuse('duplicate','duplicate u32 switch tag',(_,s)=>{s.data.branches[1][0]=s.data.branches[0][0];});
refuse('unselected','unknown or unselected u32 switch branch',(_,s)=>{s.data.fallback=0;});
refuse('no-fallback','u32 switch requires fallback',(_,s)=>{s.data.fallback=null;});
refuse('missing-init','fake read of uninitialized local',(_,s,b)=>{b[0].pop();});
refuse('loan','private scalar branch refuses new loans or effects',(t,s,b)=>{
  b[1].push(t.find(x=>x.kind.Assign?.[1].Ref));
});
refuse('owner-end','private scalar branch refuses new loans or effects',(_,s,b)=>{
  b[1].push(b[2].find(x=>x.kind.StorageDead===3));
});
refuse('late','private scalar branch refuses new loans or effects',(_,s,b)=>{b[2].push(b[0][0]);});
refuse('unwind','nontrivial unwind effects',(t,s,b)=>{
  t.find(x=>x.kind.Call).kind.Call.on_unwind.statements.unshift(b[0][0]);
});
refuse('panic-cleanup','literal panic refuses observable or unclassified unwind effects',(_,s,b)=>{
  b[3].find(x=>x.kind.Call).kind.Call.on_unwind.statements.unshift(b[0][0]);
});
console.log('Shared branching',rows.length,'four-way cases,',rust.filter(x=>x==='panic').length,
  'panics,',probes.length,'modified increment observations,',count,'source refusals');
