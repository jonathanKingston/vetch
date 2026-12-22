// A mutable call has a functional (answer, updated state) value. Only
// Charon can supply the observable non-atomic field writes and aliasing.
function name(value) {
  if(!/^[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*$/.test(value)) throw Error('invalid action identity');
  return value;
}
export function updates(text,p,entries) {
  const [edit,assign,clear]=entries.map(name);
  const decl=entry=>{
    const matches=text.split('\ndef ').filter(s=>s.startsWith(entry+' ')||s.startsWith(entry+'\n'));
    if(matches.length!==1) throw Error('missing or ambiguous write');
    return matches[0].split('\n\n')[0].replace(/\s+/g,' ');
  };
  const qualified=s=>p.module+'.'+name(s);
  const [,target]=decl(edit).match(/then ([\w.]+) \w+ \w+ else let /);
  const remove=qualified(target);
  const choice=p.arms.find(([,,op])=>op.search?.remove && op.search.callee===remove);
  if(!choice) throw Error('missing removal call');
  const slot=k=>{
    const n=p.row[1].indexOf(k);
    if(n<0) throw Error('unknown field');
    return n;
  };
  const body=decl(edit+'_loop.body');
  const [,key]=body.match(/ if \w+\.(\w+) = \w+ then /);
  const [,title]=body.match(/index_mut_back \{ \w+ with (\w+) := /);
  const [,flag]=decl(assign+'_loop.body').match(/ if \w+\.(\w+) != /);
  const [,test]=decl(clear+'_loop.body').match(/ if \w+\.(\w+) then /);
  return [[qualified(edit),{edit:{vector:0,key:slot(key),text:slot(title),remove,worker:choice[2].search.worker}}],
    [qualified(assign),{assign_if_different:{vector:0,flag:slot(flag)}}],
    [qualified(clear),{retain_false:{vector:0,flag:slot(test)}}]];
}

export function writeClaims(p,theorem) {
  const {module:ns,receiver:[model,fields],row:[row,keys]}=p;
  const [[edit,{edit:e}],[set,{assign_if_different:a}],[clear,{retain_false:c}]]=p.writes;
  for(const id of [edit,set,clear,e.remove,e.worker])name(id);
  const role=p.arms.find(([,,op])=>op.search?.callee===e.remove)?.[2].search;
  if(!role || role.worker!==e.worker || [e.vector,a.vector,c.vector].some(i=>i!==0))
    throw Error('wrong removal or capture');
  const [v,next,mode]=fields, id=name(keys[e.key]), title=name(keys[e.text]);
  const flag=name(keys[a.flag]), condition=name(keys[c.flag]);
  const base=`(m : ${model})`;
  const common=`  let wide ← lift (UScalar.cast .Usize i)
  let limit := alloc.vec.Vec.len m.${v}
  if wide < limit then
    let pos ← lift (UScalar.cast .Usize i)`;
  const access=`(core.slice.index.SliceIndexUsizeSlice ${row}) m.${v} pos`;
  const capture=`    let (t,back) ← alloc.vec.Vec.index_mut ${access}`;
  const product=`{ ${v} := rows, ${next} := n, ${mode} := f }`;
  const unchanged=`m.${v}, m.${next}, m.${mode}`;
  theorem('edit_body',`(k : Std.U32) (s : Str) ${base} (i : Std.U32) :
    ${edit}_loop.body k s m i = (do
${common}
${capture}
    if t.${id} = k then
      let owned ← ${ns}.alloc.string.String.Insts.CoreConvertFromShared0Str.from s
      let rows := back { t with ${title} := owned }
      ok (done (true, rows, m.${next}, m.${mode}))
    else
      let j ← i + 1#u32
      let rows := back t
      ok (cont ({ m with ${v} := rows }, j))
  else ok (done (false, ${unchanged})))`);
  theorem('edit_loop',`${base} (k : Std.U32) (s : Str) (i : Std.U32) :
    ${edit}_loop m k s i = (do
  loop (fun (state,j) => ${edit}_loop.body k s state j) (m,i))`);
  theorem('source_eq1',`${base} (k : Std.U32) (input : Str) :
    ${edit} m k input = (do
  let s ← ${ns}.core.str.Str.trim input
  let empty ← ${ns}.core.str.Str.is_empty s
  if empty then ${e.remove} m k else
    let (answer,rows,n,f) ← ${edit}_loop m k s 0#u32
    ok (answer,${product}))`);
  const state=`${base} (dirty : Bool) (i : Std.U32)`;
  theorem('assign_body',`(b : Bool) ${state} :
    ${set}_loop.body b m dirty i = (do
${common}
${capture}
    let (changed,value) ← if t.${flag} != b then ok (true,b) else ok (dirty,t.${flag})
    let j ← i + 1#u32
    let rows := back { t with ${flag} := value }
    ok (cont ({ m with ${v} := rows },changed,j))
  else ok (done (${unchanged},dirty)))`);
  theorem('clear_body',`${state} :
    ${clear}_loop.body m dirty i = (do
${common}
    let t ← alloc.vec.Vec.index ${access}
    if t.${condition} then
      let atIndex ← lift (UScalar.cast .Usize i)
      let (_,rows) ← ${ns}.alloc.vec.Vec.remove alloc.alloc.Global m.${v} atIndex
      ok (cont ({ m with ${v} := rows },true,i))
    else
      let j ← i + 1#u32
      ok (cont (m,dirty,j))
  else ok (done (${unchanged},dirty)))`);
  for(const [index,root,label,arg,bind] of [[2,set,'assign',' b',' (b : Bool)'],[3,clear,'clear','','']]) {
    theorem(label+'_loop',`${base}${bind} (dirty : Bool) (i : Std.U32) :
    ${root}_loop m${arg} dirty i = (do
  loop (fun (x,y,z) => ${root}_loop.body${arg} x y z) (m,dirty,i))`);
    theorem('source_eq'+index,`${base}${bind} : ${root} m${arg} = (do
  let (rows,n,f,changed) ← ${root}_loop m${arg} false 0#u32
  ok (changed,${product}))`);
  }
}
