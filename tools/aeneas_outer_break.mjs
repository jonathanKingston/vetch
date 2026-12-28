// Lower a single nesting boundary in a selected first-order Charon graph.
// Every normal exit from the inner loop writes a fresh, private u32. Dispatch
// happens at the inner loop's exact position relative to cleanup statements.
import assert from 'node:assert/strict';
import {selectLocalRoots} from './aeneas_local_roots.mjs';

const branches = s => s.kind.Switch?.branches ?? [];
const step = (s,kind) => ({...s,kind});
function exits(block) {
  const rows = block.statements;
  return rows.flatMap(s=>[s, ...branches(s).flatMap(exits)]);
}
function closed(block) {
  const s = block.statements.at(-1);
  return s && (s.kind.Break !== undefined || s.kind.Continue !== undefined ||
    (branches(s).length>0 && branches(s).every(closed)));
}
// No invalid original reference can become valid through allocation of
// the dispatch slot. Keep local and statement namespaces distinct.
function checkLocals(node,limit) {
  if (!node||typeof node!=='object')return;
  for (const [k,v] of Object.entries(node)) {
    if (['StorageLive','StorageDead','Local'].includes(k)) {
      assert(Number.isSafeInteger(v) && v>=0 && v<limit,'original local out of range');
    }
    checkLocals(v,limit);
  }
}

function project(body,st,inner) {
  const locals=body.locals.locals, id=locals.length;
  assert(id<0xffffffff && locals.every((x,i)=>x.index===i));
  const ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};
  locals.push({index:id,name:null,span:st.span,ty,mutable:true,borrowck_constraints:[],drop_flag_for:null});
  const place={kind:{Local:id},ty};
  const tag=n=>({Untagged:{kind:{Integer:{Unsigned:['U32',String(n)]}},ty}});
  function rewrite(block) {
    block.statements=block.statements.flatMap(s=>{
      for(const b of branches(s))rewrite(b);
      if(s.kind.Continue===0)return [s];
      const n=s.kind.Break===0?0:s.kind.Continue===1?1:s.kind.Break===1?2:null;
      if(n===null)return [s];
      return [step(s,{Assign:[place,{Use:[{Const:tag(n)},'Yes']}]}), step(s,{Break:0})];
    });
  }
  rewrite(inner);
  const arm=k=>({span:st.span,id:0,statements:[step(st,{StorageDead:id}),...(k?[step(st,k)]:[])]});
  const data={scrutinee:{Value:{Move:place}},branches:[[tag(1),0],[tag(2),1]],fallback:2};
  return [step(st,{StorageLive:id}),st,step(st,{Switch:{data,branches:[arm({Continue:0}),arm({Break:0}),arm(null)]}})];
}
function transform(body,block,depth) {
  block.statements=block.statements.flatMap(s=>{
    for(const b of branches(s))transform(body,b,depth);
    const loop=s.kind.Loop;
    if(!loop)return [s];
    const all=exits(loop);
    if(!all.some(t=>t.kind.Break===1)){
      transform(body,loop,depth+1);
      return [s];
    }
    assert(depth===1 && closed(loop) && all.every(t=> !t.kind.Loop && t.kind!=='Return' &&
      (t.kind.Break===undefined||[0,1].includes(t.kind.Break)) &&
      (t.kind.Continue===undefined||[0,1].includes(t.kind.Continue))), 'unsupported outer break scope');
    return project(body,s,loop);
  });
}
export function selectLoopExits(bytes,names) {
  const {selected,witness}=selectLocalRoots(bytes,names);
  const input=JSON.parse(selected);
  let fresh=0;
  function visit(node,assign=false) {
    if(!node||typeof node!=='object')return;
    if(node.statements||node.comments_before) {
      assert(Number.isSafeInteger(node.id));
      if(assign){
        assert(fresh<0xffffffff,'no fresh statement index');
        node.id=++fresh;
      }
      else fresh=Math.max(fresh,node.id);
    }
    for(const v of Object.values(node))visit(v,assign);
  }
  visit(input.translated.fun_decls);
  const changes=[];
  for(const id of witness.functions){
    const body=input.translated.fun_decls[id].Ok.body.Structured;
    const len=body.locals.locals.length;
    checkLocals(body.body,len);
    transform(body,body.body,0);
    if(len!==body.locals.locals.length) {
      changes.push({id,len,added:body.locals.locals.length-len});
      visit(body.body,true);
    }
  }
  assert(changes.length,'expected an outer break');
  return {projected:Buffer.from(JSON.stringify(input)),witness,changes};
}
export function checkLoopExits(bytes,names,{projected,witness,changes}) {
  // The consumer gets its keys from the original extraction. A projected
  // document alone cannot authorize its own dispatch tags or local layout.
  const expected=selectLoopExits(bytes,names);
  assert.deepEqual(witness,expected.witness,'selection witness mismatch');
  assert.deepEqual(changes,expected.changes,'exit layout mismatch');
  assert(expected.projected.equals(projected),'projected control mismatch');
}
