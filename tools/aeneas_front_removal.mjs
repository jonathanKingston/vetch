// Only the canonical pinned stdlib declaration is eligible for linkage.
// Keep the pristine extraction next to the module with the local model.
import assert from 'node:assert/strict';

const name='alloc.vec.Vec.remove';
const attribute='@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::remove"]';
const declaration='\n'+attribute+'\naxiom '+name+'\n'+
  '  {T : Type _} (A : Type _) :\n'+
  '  alloc.vec.Vec T → Std.Usize → Result (T × (alloc.vec.Vec T))';
const definition=declaration.replace('axiom '+name,'def '+name)+' :=\n  @AeneasVectorRemove.removeOwned T';

export function bindFrontRemoval(text) {
  const header='\npublic import Aeneas\n@[expose] public section\n';
  for(const token of [header,attribute,'axiom '+name,declaration+'\n']){
    assert.equal(text.split(token).length,2,'expected exactly one pinned '+token);
  }
  const linked=text.replace(header,header.replace('@[expose]', 'public import AeneasVectorRemove\n@[expose]'))
    .replace(declaration,definition);
  assert.doesNotMatch(linked,/^\s*(?:axiom|opaque|sorry|admit)\b/m);
  return linked;
}
