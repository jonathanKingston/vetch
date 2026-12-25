// Read the functional alternatives from actual Aeneas declarations. This is
// a candidate generator. The kernel checks the reconstructed expressions,
// and the live compiler independently checks the Charon effects.
import {formatterClaims,parserClaims} from './aeneas_collection_format.mjs';
import {stateClaims} from './aeneas_collection_restore.mjs';
import {projectionClaims} from './aeneas_collection_views.mjs';
import {writeClaims} from './aeneas_collection_writes.mjs';
import assert from 'node:assert/strict';

function one(xs) {
  assert.equal(xs.length,1,'expected one functional role');
  return xs[0];
}
function ident(s) {
  assert.match(s,/^[a-zA-Z_]\w*$/);
  return s;
}
function qualified(s) {
  return s.split('.').map(ident).join('.');
}
function word(n) {
  assert(Number.isInteger(n) && n>=0 && n<=0xffffffff);
  return n;
}

export function actions(text,module,entry) {
  assert.doesNotMatch(text,/\bsorry(?:Ax)?\b|\badmit\b/);
  ident(module);
  const q=name=>module+'.'+qualified(name);
  const blocks=text.split('\n\n').map(b=>b.replace(/^[\s\S]*? -\/\n/,'')
    .replace(/^@\[.*?\]\n/,'').trim().replace(/\s+/g,' '));
  const declaration=(kind,name)=>one(blocks.filter(s=>s.startsWith(kind+' '+qualified(name)+' ')));
  const body=name=>declaration('def',name);
  const fields=name=>[...declaration('structure',name).matchAll(/ (\w+) : /g)].map(m=>ident(m[1]));
  const variants=name=>{
    const convert=body(name+'.Insts.CoreConvertTryFromU32Tuple.try_from');
    const rows=[...convert.matchAll(/\| (\d+)#uscalar => ok \(core\.result\.Result\.Ok ([\w.]+)\.(\w+)\)/g)];
    assert(rows.length>0);
    return rows.map(([,tag,owner,ctor])=>{
      assert.equal(owner,name);
      return [word(Number(tag)),ident(ctor)];
    });
  };
  const root=body(entry);
  const [,model,receiver,code,key,input]=root.match(
    /^def [\w.]+ \((\w+) : ([\w.]+)\) \((\w+) : Std\.U32\) \((\w+) : Std\.U32\) \((\w+) : Str\)/);
  const [,selector,source]=root.match(/← ([\w.]+)\.Insts\.CoreConvertTryFromU32Tuple\.try_from (\w+)/);
  assert.equal(code,source);
  const product=declaration('structure',receiver);
  const [,vector,row]=product.match(/ (\w+) : alloc\.vec\.Vec ([\w.]+)/);
  const names=fields(receiver), items=fields(row);
  // This slice covers one owned row layout and one record of rows,
  // an allocation cursor and a fieldless selection.
  assert.equal(names.length,3);
  assert.equal(items.length,3);
  assert.equal(vector,names[0]);
  const arms=variants(selector).map(([tag,ctor])=>{
    const arm=one(root.split(' | ').filter(x=>x.startsWith(selector+'.'+ctor+' => ')));
    const calls=arm.slice(arm.indexOf(' => ')+4).split(' ');
    if(calls[0]==='let') {
      const [,nested,k]=arm.match(/← ([\w.]+)\.Insts\.CoreConvertTryFromU32Tuple\.try_from (\w+)/);
      assert.equal(key,k);
      const [,set,owner]=root.match(/let \w+ ← ([\w.]+) (\w+) \w+ ok \(false, /);
      assert.equal(model,owner);
      return [tag,ctor,{set:{callee:q(set),field:2,selector:q(nested),variants:variants(nested)}}];
    }
    const [call,owner,arg]=calls;
    assert.equal(owner,model);
    const callee=q(call);
    if(arg===input) return [tag,ctor,{append:{callee,vector:0,counter:1}}];
    assert.equal(arg,key);
    const [,worker,remove]=body(call).match(/:= do ([\w.]+) \w+ \w+ (true|false)$/);
    return [tag,ctor,{search:{callee,worker:q(worker),vector:0,key:0,flag:1,remove:remove==='true'}}];
  });
  return {module,root:q(entry),receiver:[q(receiver),names],row:[q(row),items],selector:q(selector),arms};
}

// The arm templates below are independent of the source bodies. In
// particular, changing a wrapper flag must break its equation even when
// the candidate JSON and its byte theorem are regenerated together.
export function actionCertificate(p,header) {
  const {module:ns,root,receiver:[model,fields],row:[row,keys],selector,arms}=p;
  const imports = [ident(ns),'AeneasEncoding'];
  for (const n of [root,model,row,selector]) qualified(n);
  const claims=[],defs=[],names=[],branches=[],flags=new Map();
  function theorem(name,eq) {
    names.push(name);
    claims.push(`theorem ${name} ${eq} := by rfl\n#print axioms ${name}`);
  }
  const convert=n=>qualified(n)+'.Insts.CoreConvertTryFromU32Tuple.try_from';
  const result='core.result.Result';
  function conversion(name,ty,items) {
    const cases=items.map(([n,ctor])=>
      `  | ${word(n)}#uscalar => ok (${result}.Ok ${ty}.${ident(ctor)})`);
    theorem(name,`(tag : Std.U32) : ${convert(ty)} tag = (do
  match tag with
${cases.join('\n')}
  | _ => ok (${result}.Err ()))`);
  }
  conversion('outer_eq',selector,arms);
  const [vec,cursor,selection]=fields.map(ident), [key,flag,title]=keys.map(ident);
  const receiver=`(m : ${model})`;
  const params=`${receiver} (k : Std.U32) (erase : Bool)`;
  const worker=one([...new Set(arms.flatMap(([,,op])=>op.search?[qualified(op.search.worker)]:[]))]);
  const index=`(core.slice.index.SliceIndexUsizeSlice ${row})`;
  theorem('body_eq',`${params} (i : Std.U32) :
    ${worker}_loop.body m k erase i = (do
  let n ← lift (UScalar.cast .Usize i)
  let size := alloc.vec.Vec.len m.${vec}
  if n < size then
    let j ← lift (UScalar.cast .Usize i)
    let t ← alloc.vec.Vec.index ${index} m.${vec} j
    if t.${key} = k then
      if erase then
        let atIndex ← lift (UScalar.cast .Usize i)
        let (_,v) ← ${ns}.alloc.vec.Vec.remove alloc.alloc.Global m.${vec} atIndex
        ok (done (true, v, m.${cursor}, m.${selection}))
      else
        let r ← lift (UScalar.cast .Usize i)
        let prev ← alloc.vec.Vec.index ${index} m.${vec} r
        let w ← lift (UScalar.cast .Usize i)
        let (current,back) ← alloc.vec.Vec.index_mut ${index} m.${vec} w
        let v := back { current with ${flag} := (¬ prev.${flag}) }
        ok (done (true, v, m.${cursor}, m.${selection}))
    else
      let next ← i + 1#u32
      ok (cont next)
  else ok (done (false, m.${vec}, m.${cursor}, m.${selection})))`);
  theorem('loop_eq',`${params} (i : Std.U32) :
    ${worker}_loop m k erase i = (do
  loop (fun j => ${worker}_loop.body m k erase j) i)`);
  theorem('worker_eq',`${params} : ${worker} m k erase = (do
  let (b, v, i, f) ← ${worker}_loop m k erase 0#u32
  ok (b, { ${vec} := v, ${cursor} := i, ${selection} := f }))`);
  const labels=structuredClone({version:1,source_target:header,program:p});
  for (const [i,[,ctor,op]] of arms.entries()) {
    const head=`    | ${selector}.${ident(ctor)} => `;
    const role=one(Object.values(op)), callee=qualified(role.callee);
    const name='callee_eq'+i;
    if (op.search) {
      const label='remove'+i;
      assert.equal(typeof role.remove,'boolean');
      assert.deepEqual([role.vector,role.key,role.flag],[0,0,1]);
      flags.set(label,role.remove);
      defs.push(`def ${label} : Bool := ${role.remove}`);
      labels.program.arms[i][2].search.remove='@'+label;
      theorem(name,`${receiver} (k : Std.U32) : ${callee} m k = (do
  ${worker} m k ${label})`);
      branches.push(head+callee+' m k');
    } else if (op.append) {
      assert.deepEqual([role.vector,role.counter],[0,1]);
      theorem(name,`${receiver} (s : Str) : ${callee} m s = (do
  let text ← ${ns}.core.str.Str.trim s
  let empty ← ${ns}.core.str.Str.is_empty text
  if empty then ok (false,m)
  else if m.${cursor} = 4294967295#u32 then ok (false,m)
  else
    let value ← ${ns}.alloc.string.String.Insts.CoreConvertFromShared0Str.from text
    let v ← alloc.vec.Vec.push m.${vec}
      ({ ${key} := m.${cursor}, ${flag} := false, ${title} := value } : ${row})
    let j ← m.${cursor} + 1#u32
    ok (true, { m with ${vec} := v, ${cursor} := j }))`);
      branches.push(head+callee+' m s');
    } else {
      assert.equal(role.field,2);
      const ty=qualified(role.selector);
      conversion('inner_eq'+i,ty,role.variants);
      theorem(name,`${receiver} (f : ${ty}) :
    ${callee} m f = (do ok { m with ${selection} := f })`);
      branches.push(head.trimEnd()+`
      let inner ← ${convert(ty)} k
      match inner with
      | ${result}.Ok f =>
        let next ← ${callee} m f
        ok (false,next)
      | ${result}.Err _ => ok (false,m)`);
    }
  }
  theorem('source_eq0',`${receiver} (code k : Std.U32) (s : Str) :
    ${root} m code k s = (do
  let r ← ${convert(selector)} code
  match r with
  | ${result}.Ok a =>
    match a with
${branches.join('\n')}
  | ${result}.Err _ => ok (false,m))`);
  if (p.writes) writeClaims(p,theorem);
  if (p.reads) projectionClaims(p,theorem);
  if (p.restore) stateClaims(p,theorem);
  if (p.restore?.writer) formatterClaims(p,theorem);
  if (p.restore?.reader) parserClaims(p,theorem);
  const bytes=JSON.stringify(labels).split(/"@(remove\d+)"/).map((part,i)=>{
    if(i%2===0) return JSON.stringify(part);
    assert(flags.has(part));
    return '(toString '+part+')';
  }).join(' ++ ');
  const equalities=[...flags].map(([n,v])=>`show toString ${n} = "${v}" from rfl`);
  names.push('json_matches');
  const end=`theorem json_matches : ${bytes} = include_str "unit.json" := by
  byte_string_prepare
  (conv_lhs => rw [${equalities.join(', ')}])
  byte_string_finish
#print axioms json_matches`;
  const proof=[...imports.map(n=>'import '+n),'set_option maxRecDepth 32768',
    'set_option maxHeartbeats 4000000','open Aeneas Aeneas.Std Result ControlFlow Error',
    'namespace CollectionWitness','noncomputable section',...defs,...claims,end,
    'end','end CollectionWitness',''].join('\n');
  return {data:{version:1,source_target:header,program:p},proof,names};
}
