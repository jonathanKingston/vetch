import AeneasVectorAppend
import AeneasVectorRemove

namespace AeneasFrontRemoval
open Aeneas.Std AeneasScalar
set_option Aeneas.customDoElab false

-- Stable value correspondence only. Live splicing and callback effects
-- are checked separately against the original Rust loan and runtime.
theorem front {α : Type} (element : VectorElement) (id : Nat) (code : α → Value)
    (v : alloc.vec.Vec α) :
    evalVectorRemoveFront element id (some (encodeVector element code v)) =
      (do
        let p ← AeneasVectorRemove.removeOwned v 0#usize
        return Value.record id [code p.1, encodeVector element code p.2]) := by
  cases h : v.val <;>
    simp [evalVectorRemoveFront, encodeVector, AeneasVectorRemove.removeOwned,
      AeneasVectorRemove.shifted, h, bind_tc_eq, pure_tc_eq]

-- A by-value caller projects the item and drops the returned vector.
-- The JavaScript mutation protocol still comes from the original Rust body.
theorem ownedFront {α : Type} (element : VectorElement) (id : Nat) (code : α → Value)
    (v : alloc.vec.Vec α) :
    evalWith [encodeVector element code v] []
      (.bind (.record id) (.vectorRemoveFront element id (.param 0))
        (.ret (.field id 0 (.local 0)))) =
      (do
        let (x, _) ← AeneasVectorRemove.removeOwned v 0#usize
        return code x) := by
  cases h : v.val <;>
    simp [evalWith, evalExpr, evalVectorRemoveFront, encodeVector, AeneasVectorRemove.removeOwned,
      AeneasVectorRemove.shifted, h, bind_tc_eq, pure_tc_eq]

theorem pushFront (v : alloc.vec.Vec U32) (x : U32) (id : Nat)
    (room : v.val.length < U32.max) :
    evalVectorRemoveFront .u32 id (some (.vector .u32 (v.val.map Value.uint ++ [Value.uint x]))) =
      (do
        let p ← (do let after ← v.push x; AeneasVectorRemove.removeOwned after 0#usize)
        return Value.record id [Value.uint p.1, encodeVector .u32 Value.uint p.2]) := by
  have pushed := AeneasVectorAppend.push_bounded v x room
  cases h : v.val <;>
    simp [evalVectorRemoveFront, encodeVector, AeneasVectorRemove.removeOwned,
      AeneasVectorRemove.shifted, h, pushed, bind_tc_eq, pure_tc_eq, alloc.vec.Vec.from_val]

#print axioms front
#print axioms ownedFront
#print axioms pushFront
end AeneasFrontRemoval
