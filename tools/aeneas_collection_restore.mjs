import { llbcDecls } from './llbc.mjs';
// Match a checked import into a fresh vector, with a shared fallback
// constructor for malformed versions, counters, keys or titles.
import assert from 'node:assert/strict';

function name(s) {
  assert.match(s,/^[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*$/);
  return s;
}
export function state(text,p,[empty,load]) {
  const body=id=>{
    const found=text.split('\ndef ').filter(s=>s.startsWith(id+' ')||s.startsWith(id+'\n'));
    assert.equal(found.length,1);
    return found[0].split('\n\n')[0].replace(/\s+/g,' ');
  };
  const q=n=>p.module+'.'+name(n);
  const [,counter,owner,ctor]=body(empty).match(/:= (\d+)#u32, \w+ := ([\w.]+)\.(\w+) \}/);
  const [,version,first,second,third]=body(load).match(
    /← ([\w.]+) if [\w.]+ != \w+ then ([\w.]+) else if [\w.]+ = 0#u32 then ([\w.]+) else let \w+ ← ([\w.]+) /);
  assert.deepEqual([first,second,third],[empty,empty,empty]);
  const {selector,cases}=p.reads[0][1].select;
  assert.equal(q(owner),selector);
  const [tag]=cases.find(([,c])=>c===ctor);
  return {empty:q(empty),load:q(load),counter:Number(counter),initial:[selector,tag,ctor],version:q(version)};
}

export function stateClaims(p,theorem) {
  const {module:ns,receiver:[model,[rows,next,filter]],row:[task,[key,done,title]]}=p;
  const {output:[snapshot,[schema,limit,items]],element:[saved,[id,completed,raw]]}=p.reads[1][1].map;
  const {empty,load,counter,initial:[selector,tag,ctor],version}=p.restore;
  for(const id of [empty,load,selector,ctor,version])name(id);
  assert(Number.isInteger(counter)&&counter>=0&&counter<=0xffffffff);
  assert(p.reads[0][1].select.cases.some(([n,c])=>tag===n&&ctor===c));
  theorem('empty_eq',`: ${empty} = (do
  ok ({ ${rows} := alloc.vec.Vec.new ${task}, ${next} := ${counter}#u32,
        ${filter} := ${selector}.${ctor} } : ${model}))`);
  const params=`(fallback : ${model}) (bound : Std.U32) (xs : alloc.vec.Vec ${saved})
    (m : ${model}) (i prev : Std.U32)`;
  theorem('restore_body',`${params} :
    ${load}_loop.body fallback bound xs m i prev = (do
  let wide ← lift (UScalar.cast .Usize i)
  let size := alloc.vec.Vec.len xs
  if wide < size then
    let k ← lift (UScalar.cast .Usize i)
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ${saved}) xs k
    let before ← ${ns}.alloc.string.String.as_str t.${raw}
    let text ← ${ns}.core.str.Str.trim before
    if prev < t.${id} then
      if t.${id} < bound then
        let blank ← ${ns}.core.str.Str.is_empty text
        if blank then ok (done fallback)
        else
          let owned ← ${ns}.alloc.string.String.Insts.CoreConvertFromShared0Str.from text
          let ys ← alloc.vec.Vec.push m.${rows}
            ({ ${key} := t.${id}, ${done} := t.${completed}, ${title} := owned } : ${task})
          let step ← i + 1#u32
          ok (cont ({ m with ${rows} := ys },step,t.${id}))
      else ok (done fallback)
    else ok (done fallback)
  else ok (done { m with ${next} := bound }))`);
  theorem('restore_loop',`${params} :
    ${load}_loop fallback bound xs m i prev = (do
  loop (fun (x,y,z) => ${load}_loop.body fallback bound xs x y z) (m,i,prev))`);
  theorem('restore_eq',`(x : ${snapshot}) : ${load} x = (do
  let v ← ${version}
  if x.${schema} != v then ${empty} else
    if x.${limit} = 0#u32 then ${empty} else
      let m ← ${empty}
      ${load}_loop m x.${limit} x.${items} m 0#u32 0#u32)`);
}

// A correct hash identifies the input but cannot prove the field and
// comparison schedule. Rebind changed LLBC bytes before asking the join.
export function changeSource(text,role,which) {
  const source=JSON.parse(text);
  const functions=llbcDecls(source.translated.fun_decls).filter(d=>d&&
    d.item_meta.name.Untagged.elem?.Ident?.[0]===role.split('.').at(-1));
  assert.equal(functions.length,1);
  const ops=[],literals=[];
  function scan(x){
    if(!x||typeof x!=='object')return;
    if(x.BinaryOp?.[0]==='Lt')ops.push(x.BinaryOp);
    if(x.Integer?.Unsigned?.[0]==='U32')literals.push(x.Integer.Unsigned);
    for(const item of Object.values(x))scan(item);
  }
  scan(functions[0].body);
  if(which==='seed'){
    assert.deepEqual(literals,[['U32','1']]);
    literals[0][1]='2';
  }else{
    assert.equal(ops.length,3);
    assert.deepEqual(literals.map(x=>x[1]),['0','0','0','1']);
    if(which==='step')literals.at(-1)[1]='2';
    else{
      const op=ops[which];
      [op[1],op[2]]=[op[2],op[1]];
    }
  }
  return JSON.stringify(source);
}
