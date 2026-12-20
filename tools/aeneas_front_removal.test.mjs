import assert from 'node:assert/strict';
import {test} from 'node:test';
import {bindFrontRemoval} from './aeneas_front_removal.mjs';

// Keep the actual declaration, including the erased allocator binder.
const head='module\npublic import Aeneas\n@[expose] public section\nnamespace Original\n';
const declaration='@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::remove"]\n'+
 'axiom alloc.vec.Vec.remove\n  {T : Type _} (A : Type _) :\n'+
 '  alloc.vec.Vec T → Std.Usize → Result (T × (alloc.vec.Vec T))\n';
const tail='def after := 3\nend Original\n';
const fixture=head+declaration+tail;
test('link just the canonical remove declaration once',()=>{
 const linked=bindFrontRemoval(fixture);
 assert.equal(linked,head.replace('@[expose]','public import AeneasVectorRemove\n@[expose]')+
   declaration.trimEnd().replace('axiom','def')+' :=\n  @AeneasVectorRemove.removeOwned T\n'+tail);
 assert.throws(()=>bindFrontRemoval(linked));
});
test('reject source, allocator, rank, payload and remainder substitutions',()=>{
 const changes=[['public import Aeneas','-- public import Aeneas'],['alloc::vec','local::vec'],
  ['axiom alloc','def alloc'],['alloc.vec.Vec.remove','Other.remove'],['(A : Type _)','{A : Type _}'],
  ['Std.Usize','Std.U32'],['T ×','Bool ×'],['(alloc.vec.Vec T)','(alloc.vec.Vec Bool)'],
  ['@[rust_fun','-- @[rust_fun'],['Type _} (A','Type _} {B : Type} (A']];
 for(const [from,to] of changes){
   assert(fixture.includes(from));assert.throws(()=>bindFrontRemoval(fixture.replace(from,to)));
 }
 assert.throws(()=>bindFrontRemoval(head+declaration+declaration+tail));
 assert.throws(()=>bindFrontRemoval(head+declaration+'axiom unknown : Bool\n'+tail));
});
