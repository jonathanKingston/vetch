// Small structured-LLBC prepass for the pinned Aeneas loop restrictions.
// Keep every pre-existing operation, including cleanup on unwind, and assign
// distinct IDs to duplicated blocks. The original input stays authoritative.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';

const has = (s,name) => s.kind===name || Object.hasOwn(s.kind,name);
const withKind = (s,k) => ({...s,kind:k});
const branches = s => s.kind.Switch?.branches ?? [];
function nodes(block,inside=false) {
  return block.statements.flatMap(s=>[s,...branches(s).flatMap(b=>nodes(b,inside)),
    ...(inside && s.kind.Loop ? nodes(s.kind.Loop,true) : [])]);
}
function replace(block, fn) {
  block.statements = block.statements.flatMap(s=>{
    for (const b of branches(s)) replace(b,fn);
    return fn(s);
  });
}

// Avoid the pinned borrow-join failure when an optional borrow determines a
// Boolean and the continuation terminates both ways. A switch selects exactly
// one arm. Each previously falling-through arm gets the same continuation.
function distribute(block) {
  const rows = block.statements;
  if (!has(rows.at(-1)??{kind:''},'Switch')) return 0;
  const tail = branches(rows.at(-1));
  if (tail.length !== 2 ||
      !tail.some(b=>b.statements.at(-1)?.kind==='Return') ||
      !tail.some(b=>b.statements.at(-1)?.kind?.Break===0)) return 0;
  const i = rows.findIndex(s=>s.kind.Switch?.data.scrutinee.Discriminant);
  if (i<0 || i===rows.length-1) return 0;
  const arms = branches(rows[i]);
  const plain = s => !['Switch','Loop','Return','Break','Continue'].some(k=>has(s,k));
  assert(arms.length===2 && arms.every(b=>b.statements.every(plain)) &&
    rows.slice(i+1,-1).every(plain),'nonlinear join continuation');
  const continuation = rows.splice(i+1);
  for (const b of arms) b.statements.push(...structuredClone(continuation));
  return 1;
}

// Return exits the loop with the function result already set. Break exits
// via the original fallthrough (including ancestor cleanups). Neither path
// can fall through again, because the transformed loop ends in Return.
function closeReturns(block, inherited, audit) {
  const rows = block.statements;
  for (const [i,s] of rows.entries()) {
    const rest = rows.slice(i+1);
    for (const b of branches(s)) closeReturns(b,[...rest,...inherited],audit);
    const loop = s.kind.Loop;
    if (!loop || rest.some(x=>x.kind==='Return')) continue;
    const direct = nodes(loop);
    if (!direct.some(x=>x.kind==='Return') || !direct.some(x=>x.kind.Break===0)) continue;
    const exit = [...rest,...inherited];
    assert(exit.at(-1)?.kind==='Return' && exit.slice(0,-1).every(x=>
      ['StorageLive','StorageDead','Drop','Assign','Borrowck'].some(k=>has(x,k))),
      'unsupported loop tail');
    assert(direct.every(x=>!x.kind.Loop && !(x.kind.Break>0 || x.kind.Continue>0)),
      'unsupported nested return');
    for (const row of direct) for (const b of branches(row)) audit.joins += distribute(b);
    replace(loop,x=>{
      if (x.kind==='Return') return [withKind(x,{Break:0})];
      if (x.kind.Break===0) return [...structuredClone(exit.slice(0,-1)),x];
      return [x];
    });
    rows.splice(i+1,rest.length,withKind(exit.at(-1),'Return'));
    audit.returns++;
    return;
  }
}

// An inner Continue(1) exits to its immediately enclosing loop. Store that
// choice in a fresh, private Bool on both exit edges. Continue(0) remains
// inside the inner loop. No old local can observe the new slot.
function lowerOuterContinue(body, block, depth, audit) {
  const rows = block.statements;
  for (let i=0; i<rows.length; ++i) {
    const st = rows[i];
    for (const b of branches(st)) lowerOuterContinue(body,b,depth,audit);
    const loop = st.kind.Loop;
    if (!loop) continue;
    const direct = nodes(loop);
    if (!direct.some(s=>s.kind.Continue===1)) {
      lowerOuterContinue(body,loop,depth+1,audit);
      continue;
    }
    assert(depth===1 && direct.every(s=>!s.kind.Loop && s.kind!=='Return' &&
      !(s.kind.Break>0 || s.kind.Continue>1)),'unsupported outer transfer');
    const locals = body.locals.locals;
    const id = locals.length;
    assert(locals.every((x,j)=>x.index===j));
    const ty = {Untagged:{Scalar:'Bool'}};
    locals.push({index:id,name:null,span:st.span,ty,mutable:true,borrowck_constraints:[],drop_flag_for:null});
    const place = {kind:{Local:id},ty};
    const constant = value => ({Untagged:{kind:{Bool:value},ty}});
    const step = k=>withKind(st,k);
    replace(loop,s=>{
      if (s.kind.Continue!==1 && s.kind.Break!==0) return [s];
      const value = {Use:[{Const:constant(s.kind.Continue===1)},'Yes']};
      return [withKind(s,{Assign:[place,value]}),withKind(s,{Break:0})];
    });
    const arm = again=>({span:st.span,id:0,statements:[
      step({StorageDead:id}),...(again?[step({Continue:0})]:[])]});
    const data = {scrutinee:{Value:{Move:place}},branches:[[constant(false),1]],fallback:0};
    rows.splice(i,1,step({StorageLive:id}),st,step({Switch:{data,branches:[arm(true),arm(false)]}}));
    i+=2;
    audit.outer++;
  }
}

export function normalizeLoops(doc) {
  let fresh = 0;
  function visit(node,assign) {
    if (!node || typeof node!=='object') return;
    if (node.statements || node.comments_before) {
      assert(Number.isSafeInteger(node.id));
      if (assign) node.id = ++fresh;
      else fresh = Math.max(fresh,node.id);
    }
    for (const value of Object.values(node)) visit(value,assign);
  }
  visit(llbcDecls(doc.fun_decls),false);
  const counts = {outer:0,joins:0,returns:0};
  for (const group of doc.ordered_decls) {
    const body = doc.fun_decls[group.Fun?.NonRec]?.Ok?.body?.Structured;
    if (!body) continue;
    const before = counts.outer+counts.returns;
    closeReturns(body.body,[],counts);
    lowerOuterContinue(body,body.body,0,counts);
    if (before!==counts.outer+counts.returns) visit(body.body,true);
  }
  return counts;
}
