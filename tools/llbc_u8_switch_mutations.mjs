// Synthetic mutations of freshly extracted LLBC; separate from Rust source evidence.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
const seq=s=>{const f=llbcDecls(s.translated.fun_decls).filter(Boolean).filter(f=>f.item_meta.name.Untagged.elem?.Ident?.[0]==='boundary');assert.equal(f.length,1);return f[0].body.Structured.body.statements;};const sw=s=>seq(s).find(x=>x.kind.Switch).kind.Switch;
const cases=[['duplicate',s=>sw(s).data.branches[1][0]=structuredClone(sw(s).data.branches[0][0]),'duplicate u8 switch tag'],['missing-fallback',s=>sw(s).data.fallback=null,'u8 switch requires fallback'],...['256','-1','1.5'].map((n,i)=>['bad-literal-'+i,s=>sw(s).data.branches[0][0].Untagged.kind.Integer.Unsigned[1]=n,'invalid u8 switch tag']),['bool-tag',s=>sw(s).data.branches[0][0].Untagged.kind={Bool:true},'u8 switch requires unsigned tags'],['width-tag',s=>sw(s).data.branches[0][0].Untagged.kind.Integer.Unsigned[0]='U32','mistyped u8 switch tag'],['type-tag',s=>sw(s).data.branches[0][0].Untagged.ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}},'mistyped u8 switch tag'],['bad-arm',s=>sw(s).data.branches[0][1]=999,'unknown or unselected u8 switch branch'],['extra-arm',s=>sw(s).branches.push({statements:[]}),'unknown or unselected u8 switch branch'],['bad-fallback',s=>sw(s).data.fallback=999,'unknown or unselected u8 switch branch'],['unknown-subject',s=>sw(s).data.scrutinee.Value.Copy[0].kind.Local=99,'LLBC place type mismatch'],['mistyped-subject',s=>sw(s).data.scrutinee.Value.Copy[0].ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}},'LLBC place type mismatch'],['discriminant',s=>sw(s).data.scrutinee={Discriminant:sw(s).data.scrutinee.Value.Copy[0]},'scalar Core refuses discriminant switch']];
export function checkMutations(source,emit){
 let refusals=0;
 for(const dead of [false,true]){
  const valid=structuredClone(source);if(dead)seq(valid).unshift({kind:{Loop:{statements:[{kind:{Continue:0}}]}}});
  emit('positive-'+dead,valid);
  for(const [label,mutate,diagnostic] of cases){const bad=structuredClone(valid);mutate(bad);assert.notDeepEqual(bad,valid);emit(label+'-'+dead,bad,diagnostic);refusals++;}
 }
 return refusals;
}
