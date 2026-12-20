import AeneasScalar

namespace AeneasVectorAppend
open Aeneas.Std AeneasScalar

private theorem resultFits {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) : (before.val ++ [item]).length ≤ Usize.max := by
  have nextFits : before.val.length + 1 ≤ U32.max := fits
  have maxFits : U32.max ≤ Usize.max := by scalar_tac
  simpa using nextFits.trans maxFits

theorem push_bounded {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) :
    alloc.vec.Vec.push before item =
      .ok (alloc.vec.Vec.from (before.val ++ [item]) (resultFits before item fits)) := by
  have nextFits : before.val.length + 1 ≤ U32.max := fits
  simp [alloc.vec.Vec.push, nextFits, List.concat_eq_append]

theorem append_retains_prefix {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) :
    (do return (before.val, (← before.push item).val)) = .ok (before.val, before.val ++ [item]) := by
  simp [push_bounded before item fits, bind_tc_eq, pure_tc_eq]

theorem append_refuses_dense_limit (element : VectorElement) (values : List Value) (value : Value)
    (full : U32.max ≤ values.length) :
    evalVectorAppend element (some (.vector element values)) (some value) =
      .fail .maximumSizeExceeded := by
  simp [evalVectorAppend, Nat.not_lt_of_ge full]

-- A source Vec can have more capacity than a dense JS array. At the
-- cap a stable push agrees with neither a silent no-op nor an unconditional
-- success assertion about the dense evaluator.
theorem wide_push_at_limit {α : Type} (encode : α → Value) (element : VectorElement)
    (before : alloc.vec.Vec α) (item : α)
    (full : before.val.length = U32.max) (wide : U32.max < Usize.max) :
    evalVectorAppend element (some (encodeVector element encode before)) (some (encode item)) =
      .fail .maximumSizeExceeded ∧
    (∃ next, before.push item = .ok next ∧ next.val = before.val ++ [item]) := by
  constructor
  · apply append_refuses_dense_limit
    simp only [List.length_map, full, Nat.le_refl]
  · have fits : before.val.length + 1 ≤ Usize.max := by rw [full]; exact wide
    simp [alloc.vec.Vec.push, fits, List.concat_eq_append, alloc.vec.Vec.from_val]

#print axioms wide_push_at_limit

-- A fresh linear chain never observes a prior vector from the caller.
-- For an already decoded sequence of items the only size premise concerns
-- the number of pushes. Source-specific certificates separately check each
-- item, type, and bind against the original Rust extraction.
def appendItems (element : VectorElement) (initial : Value) : List Value → Result Value
  | [] => .ok initial
  | item :: rest => do
    let next ← evalVectorAppend element (some initial) (some item)
    appendItems element next rest

theorem appendItems_bounded (element : VectorElement) (before items : List Value)
    (fits : before.length + items.length ≤ U32.max) :
    appendItems element (.vector element before) items =
      .ok (.vector element (before ++ items)) := by
  induction items generalizing before with
  | nil => simp [appendItems]
  | cons item rest ih =>
    simp only [List.length_cons] at fits
    have step : before.length < U32.max := by omega
    have remaining : (before ++ [item]).length + rest.length ≤ U32.max := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simp [appendItems, evalVectorAppend, step, ih _ remaining]

theorem fresh_append (element : VectorElement) (items : List Value)
    (fits : items.length ≤ U32.max) :
    appendItems element (.vector element []) items = .ok (.vector element items) := by
  simpa using appendItems_bounded element [] items (by simpa using fits)

#print axioms appendItems_bounded
#print axioms fresh_append

#print axioms push_bounded
#print axioms append_retains_prefix
#print axioms append_refuses_dense_limit
end AeneasVectorAppend
