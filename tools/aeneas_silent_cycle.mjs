import assert from 'node:assert/strict';
import {selectLocalRoots} from './aeneas_local_roots.mjs';
import {selectLoopExits} from './aeneas_outer_break.mjs';

const word={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};
const place={kind:{Local:0},ty:word};
const tag=n=>({Untagged:{kind:{Integer:{Unsigned:['U32',String(n)]}},ty:word}});
function shape(x,fields) {
  assert.deepEqual(Object.keys(x).sort(),fields.split(' ').sort(),'unexpected body metadata');
}
// Translate a terminal, silent self-edge with no inputs or prior operations.
// The private state names two representatives of the single source state.
// Only 0 and 1 are reachable. The exit required by the pinned frontend lies
// outside the image. Its unreachability is checked on the extracted loop.
function project(decl,next) {
  shape(decl.body.Structured,'span bound_body_regions locals body comments');
  shape(decl.body.Structured.locals,'arg_count locals');
  const {body,locals,bound_body_regions}=decl.body.Structured;
  const reject='expected an isolated silent cycle';
  assert.deepEqual(decl.signature,{is_unsafe:false,abi:'Rust',is_variadic:false,inputs:[],output:word},reject);
  assert.equal(bound_body_regions,0,reject);
  assert(locals.arg_count===0&&locals.locals.length===1,reject);
  const {span,...local}=locals.locals[0];
  assert.deepEqual(local,{index:0,name:null,ty:word,mutable:true,borrowck_constraints:[],drop_flag_for:null},reject);
  const [start,st]=body.statements;
  const l=st?.kind?.Loop;
  assert(body.statements.length===2&&l?.statements.length===1,reject);
  assert.deepEqual(start.kind,{StorageLive:0},reject);
  assert.deepEqual(Object.keys(st.kind),['Loop'],reject);
  assert.deepEqual(l.statements[0].kind,{Continue:0},reject);
  for(const block of [body,l])shape(block,'span id statements');
  for(const s of [start,st,l.statements[0]])shape(s,'span id kind comments_before');
  const step=kind=>({span:st.span,id:next(),kind,comments_before:[]});
  const block=(...statements)=>({span:l.span,id:next(),statements});
  const assign=n=>step({Assign:[place,{Use:[{Const:tag(n)},'Yes']}]});
  const data={scrutinee:{Value:{Move:place}},branches:[[tag(0),0],[tag(1),1]],fallback:2};
  const branches=[block(assign(1),step({Continue:0})),block(assign(0),step({Continue:0})),block(assign(2),step({Break:0}))];
  l.statements=[step({Switch:{data,branches}})];
  body.statements=[start,assign(0),st,step('Return')];
}
export function selectCycles(bytes,names,cycles,outer=false) {
  const base=outer?selectLoopExits(bytes,names):selectLocalRoots(bytes,names);
  const input=JSON.parse(outer?base.projected:base.selected);
  const {witness}=base;
  let high=0;
  function visit(node) {
    if(!node||typeof node!=='object')return;
    if(node.statements||node.comments_before) {
      assert(Number.isSafeInteger(node.id)&&node.id>=0);
      high=Math.max(high,node.id);
    }
    for(const v of Object.values(node))visit(v);
  }
  visit(input.translated.fun_decls);
  const next=()=>{assert(high<0xffffffff,'no fresh statement index');return ++high;};
  assert(cycles.length&&new Set(cycles).size===cycles.length,'expected unique cyclic roots');
  const ids=cycles.map(name=>{
    assert(names.includes(name),'unknown root');
    const id=witness.roots[names.indexOf(name)];
    project(input.translated.fun_decls[id].Ok,next);
    return id;
  });
  return {projected:Buffer.from(JSON.stringify(input)),witness,changes:base.changes??[],ids};
}

export function checkCycles(bytes,names,cycles,outer,{projected,witness,changes,ids}) {
  const expected=selectCycles(bytes,names,cycles,outer);
  assert.deepEqual({witness,changes,ids},
    {witness:expected.witness,changes:expected.changes,ids:expected.ids},'cycle witness mismatch');
  assert(projected.equals(expected.projected),'cycle projection mismatch');
}
