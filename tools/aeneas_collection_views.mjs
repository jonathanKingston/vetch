// Reconstruct the fresh result layouts and conditional row selection from
// Aeneas. The original Charon receiver still controls individual observations.
import assert from 'node:assert/strict';
function name(s) {
  assert.match(s,/^[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*$/);
  return s;
}
function one(matches) {
  assert.equal(matches.length,1,'ambiguous projection');
  return matches[0];
}
export function projections(text,p,[view,snapshot]) {
  function decl(kind,id) {
    const s=one(text.split('\n'+kind+' ').filter(s=>s.startsWith(id+' ')||s.startsWith(id+'\n')));
    return s.split('\n\n')[0].replace(/\s+/g,' ');
  }
  const q=s=>p.module+'.'+name(s);
  const body=id=>decl('def',id);
  const record=id=>[q(id),[...decl('structure',id).matchAll(/ (\w+) : /g)].map(m=>name(m[1]))];
  const result=id=>record(body(id).match(/\) : Result ([\w.]+) :=/)[1]);
  const loop=body(view+'_loop.body');
  const [,clone]=loop.match(/let \w+ ← ([\w.]+) \w+ alloc.vec.Vec.push/);
  const [,selector]=loop.match(/\| ([\w.]+)\.\w+ => ok /);
  const variants=one(p.arms.flatMap(([,,op])=>op.set?.selector===q(selector)?[op.set.variants]:[]));
  const cases=[...loop.matchAll(/\| ([\w.]+)\.(\w+) => ok \(([\w.]+), (true|(?:¬ )?\w+\.\w+)\)/g)]
    .map(([,owner,ctor,out,test])=>{
      assert.equal(owner,selector);
      assert.equal(out,selector+'.'+ctor);
      const [tag]=one(variants.filter(([,c])=>c===ctor));
      if(test!=='true')assert.equal(test.split('.').at(-1),p.row[1][1]);
      return [tag,ctor,test==='true'?'always':test.startsWith('¬')?'negated':'flag'];
    });
  assert.equal(cases.length,variants.length);
  const [,version]=body(snapshot).match(/let \w+ ← ([\w.]+) ok \{/);
  const [,n]=body(version).match(/:= do ok (\d+)#u32$/);
  const [,row]=body(snapshot).match(/alloc\.vec\.Vec\.new ([\w.]+)\)/);
  return [[q(view),{select:{vector:0,selector:q(selector),field:2,flag:1,cases,copy:q(clone),
    fields:[0,1,2],output:result(view)}}],
    [q(snapshot),{map:{vector:0,fields:[0,1,2],counter:1,version:[q(version),Number(n)],
      element:record(row),output:result(snapshot)}}]];
}

export function projectionClaims(p,theorem) {
  const [[view,{select:s}],[snap,{map:m}]]=p.reads;
  const {module:ns,receiver:[model,[vec,cursor,selector]],row:[row,[key,flag,title]]}=p;
  const [[ty,[rows,active,total,filter]],[out,[version,nextId,tasks]],[saved,[id,completed,value]]]=
    [s.output,m.output,m.element];
  const [getVersion,n]=m.version;
  assert(Number.isInteger(n)&&n>=0&&n<=0xffffffff);
  for(const item of [view,snap,s.copy,s.selector,ty,out,saved,getVersion,rows,active,total,filter,
    version,nextId,tasks,id,completed,value])name(item);
  assert.deepEqual([s.fields,m.fields],[[0,1,2],[0,1,2]]);
  assert.deepEqual([s.vector,s.field,s.flag,m.vector,m.counter],[0,2,1,0,1]);
  const from=ns+'.alloc.string.String.Insts.CoreConvertFromShared0Str.from';
  const str=ns+'.alloc.string.String.as_str';
  const start=`  let wide ← lift (UScalar.cast .Usize i)
  let size := alloc.vec.Vec.len m.${vec}
  if wide < size then
    let j ← lift (UScalar.cast .Usize i)
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ${row}) m.${vec} j`;
  theorem('copy_eq',`(t : ${row}) : ${s.copy} t = (do
  let text ← ${str} t.${title}
  let owned ← ${from} text
  ok { t with ${title} := owned })`);
  const select=s.cases.map(([,ctor,test])=>{
    const c=s.selector+'.'+name(ctor);
    const pick={always:'true',negated:'¬ t.'+flag,flag:'t.'+flag};
    assert(Object.hasOwn(pick,test));
    return `      | ${c} => ok (${c}, ${pick[test]})`;
  }).join('\n');
  const params=`(m : ${model}) (xs : alloc.vec.Vec ${row}) (i a : Std.U32)`;
  theorem('select_body',`${params} :
    ${view}_loop.body m xs i a = (do
${start}
    let count ← if t.${flag} then ok a else a + 1#u32
    let (kind,keep) ←
      match m.${selector} with
${select}
    let ys ← if keep then do
                let copy ← ${s.copy} t
                alloc.vec.Vec.push xs copy
              else ok xs
    let step ← i + 1#u32
    ok (cont ({ m with ${selector} := kind },ys,step,count))
  else ok (done (m.${selector},xs,i,a)))`);
  theorem('select_loop',`${params} :
    ${view}_loop m xs i a = (do
  loop (fun (x,y,z,k) => ${view}_loop.body x y z k) (m,xs,i,a))`);
  theorem('source_eq4',`(m : ${model}) : ${view} m = (do
  let (kind,xs,i,a) ← ${view}_loop m (alloc.vec.Vec.new ${row}) 0#u32 0#u32
  ok ({ ${rows} := xs, ${active} := a, ${total} := i, ${filter} := kind } : ${ty}))`);
  theorem('version_eq',`: ${getVersion} = (do ok ${n}#u32)`);
  const args=`(m : ${model}) (xs : alloc.vec.Vec ${saved}) (i : Std.U32)`;
  theorem('map_body',`${args} :
    ${snap}_loop.body m xs i = (do
${start}
    let text ← ${str} t.${title}
    let owned ← ${from} text
    let ys ← alloc.vec.Vec.push xs
      ({ ${id} := t.${key}, ${completed} := t.${flag}, ${value} := owned } : ${saved})
    let step ← i + 1#u32
    ok (cont (ys,step))
  else ok (done (m.${cursor},xs)))`);
  theorem('map_loop',`${args} : ${snap}_loop m xs i = (do
  loop (fun (ys,j) => ${snap}_loop.body m ys j) (xs,i))`);
  theorem('source_eq5',`(m : ${model}) : ${snap} m = (do
  let (k,xs) ← ${snap}_loop m (alloc.vec.Vec.new ${saved}) 0#u32
  let v ← ${getVersion}
  ok ({ ${version} := v, ${nextId} := k, ${tasks} := xs } : ${out}))`);
}
