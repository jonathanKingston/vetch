import assert from 'node:assert/strict';
import test from 'node:test';
import {checkedOperands} from './aeneas_checked_operands.mjs';

function sample(){
  const name={Untagged:{parent:{Untagged:{parent:null,elem:{Ident:['crate',0]}}},elem:{Ident:['render',0]}}};
  const value='a"b\n';
  const ty={Untagged:{Adt:{builtin:'Str'}}};
  const usize={Untagged:{Scalar:{Integer:{Unsigned:'Usize'}}}};
  const ref={kind:'Shared',place:{kind:{Global:{id:0}},ty},
    ptr_metadata:{Const:{Untagged:{kind:{Integer:{Unsigned:['Usize','4']}},ty:usize}}}};
  const body={Structured:{body:{statements:[{kind:{Assign:[null,{Ref:ref}]}}]}}};
  const fn={def_id:0,item_meta:{name},body};
  const g={def_id:0,item_meta:{name:{Untagged:{parent:structuredClone(name),elem:{Builtin:['PromotedConst',0]}}}},
    value:{Untagged:{kind:{Str:value},ty}}};
  const input={charon_version:'0.1.343',has_errors:false,translated:{preset:'Aeneas',
    crate_name:'crate',fun_decls:[{Ok:fn}],global_decls:[{Ok:g}]}};
  const source=['def done (i : U32) : Result Bool := do','  ok false','',
    'def render (i : U32) : Result Unit := do','  let flag ← done i',
    '  let empty ← if i = 0#u32','               then ok false','               else ok (i = 1#u32)',
    '  write (toStr','    "a"b\\n")','',''].join('\n');
  return {source,input,g,ref,fn};
}
test('a printed quote uses the original promoted literal and Boolean operands preserve their calls',()=>{
  const {source,input}=sample();
  const before=structuredClone(input);
  const checked=checkedOperands(source,input);
  assert.deepEqual(input,before);
  assert.deepEqual(checked.counts,{literals:1,calls:1,branches:1});
  assert.equal(checked.source,source.replace('"a"b','"a\\"b')
    .replace('← done i','← (done i : Result Bool)')
    .replace('← if i = 0#u32\n               then ok false\n               else ok (i = 1#u32)',
      '←\n    (if i = 0#u32\n     then ok false\n     else ok (i = 1#u32) : Result Bool)'));
  const changed=source.replace('Result Bool','Result Nat');
  assert.equal(checkedOperands(changed,input).counts.calls,0);
});
test('wrong byte count, owner, type, reuse, altered or ambiguous operand cannot reconstruct',()=>{
  for(const [mutate,reason] of [
    [s=>s.ref.ptr_metadata.Const.Untagged.kind.Integer.Unsigned[1]='3',/UTF-8 length/],
    [s=>s.g.item_meta.name.Untagged.parent.Untagged.elem={Ident:['other',0]},/foreign promoted/],
    [s=>s.ref.kind='Mut',/Shared/],
    [s=>s.g.value.Untagged.ty={Untagged:{Adt:{builtin:'Other'}}},/Str/],
    [s=>s.fn.body.Structured.body.statements.push(s.fn.body.Structured.body.statements[0]),/reused/],
    [s=>s.source=s.source.replace('a"b','c"d'),/misordered/],
    [s=>s.source=s.source.replace('  write (toStr','  write (toStr "a"b\\n")\n  write (toStr'),/ambiguous/],
    [s=>s.source=s.source.replace('  write (toStr','  write (other'),/complete toStr/],
    [s=>s.input.has_errors=true,/true/],
  ]){
    const s=sample();
    mutate(s);
    assert.throws(()=>checkedOperands(s.source,s.input),reason);
  }
});
