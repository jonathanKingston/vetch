module
public import Aeneas
@[expose] public section

/- Reference semantics for the explicit Vec::remove binding. The pinned
   translator still declares Vec::remove opaque before linkage. -/
namespace AeneasVectorRemove
open Aeneas.Std

def shifted (values : List α) (index : Nat) : List α :=
  values.take index ++ values.drop (index + 1)

theorem shifted_fits (values : List α) (index : Nat) :
    (shifted values index).length ≤ values.length := by
  simp only [shifted, List.length_append, List.length_take, List.length_drop]
  omega

def removeOwned (before : alloc.vec.Vec α) (index : Usize) :
    Result (α × alloc.vec.Vec α) :=
  if inBounds : index.val < before.val.length then
    .ok (before.val[index.val]'inBounds,
      alloc.vec.Vec.from (shifted before.val index.val)
        ((shifted_fits _ _).trans before.property))
  else .fail .panic

theorem owned_success (before : alloc.vec.Vec α) (index : Usize)
    (inBounds : index.val < before.val.length) :
    ∃ after, removeOwned before index = .ok (before.val[index.val]'inBounds, after) ∧
      after.val = before.val.take index.val ++ before.val.drop (index.val + 1) ∧
      after.val.length + 1 = before.val.length := by
  simp only [removeOwned, dite_eq_left inBounds]
  refine ⟨_, rfl, alloc.vec.Vec.from_val _ _, ?_⟩
  simp only [alloc.vec.Vec.from_val, shifted, List.length_append, List.length_take, List.length_drop]
  omega

theorem owned_oob (before : alloc.vec.Vec α) (index : Usize)
    (outside : before.val.length ≤ index.val) : removeOwned before index = .fail .panic := by
  simp [removeOwned, Nat.not_lt_of_ge outside]

theorem owned_wide_index_refuses (before : alloc.vec.Vec α) (index : Usize)
    (wide : index.val = 9007199254740993) (dense : before.val.length ≤ 4294967295) :
    removeOwned before index = .fail .panic := by
  apply owned_oob
  rw [wide]
  exact dense.trans (by decide)

theorem owned_zero_shifts_one (before after : alloc.vec.Vec α) (row : α)
    (found : removeOwned before 0#usize = .ok (row, after)) :
    before.val = row :: after.val := by
  cases h : before.val with
  | nil => simp [removeOwned, h] at found
  | cons first tail =>
    have inside : (0#usize : Usize).val < before.val.length := by simp [h]
    obtain ⟨result, ok, rest, _⟩ := owned_success before 0#usize inside
    rw [ok] at found
    simp only [Result.ok.injEq, Prod.mk.injEq] at found
    rcases found with ⟨rfl, rfl⟩
    simp [h] at rest ⊢
    exact rest.symm

inductive LiveError (ε : Type) where
  | bounds
  | effect (error : ε)

/-- Ordered model of an existing captured, dense external-vector removal.
    The caller supplies the current length and the original receiver's splice.
    The runtime checked forms are a literal zero or an already checked U32.
    The model keeps the full Usize rank and does not convert an arbitrary index
    to a JS Number, copy the vector, or replace a caller record. -/
def removeLive (length : handle → σ → Except ε Nat × σ)
    (splice : handle → Usize → σ → Except ε α × σ)
    (array : handle) (index : Usize) (before : σ) : Except (LiveError ε) α × σ :=
  let (size, afterRead) := length array before
  match size with
  | .error error => (.error (.effect error), afterRead)
  | .ok size =>
    if index.val < size then
      let (row, afterSplice) := splice array index afterRead
      (row.mapError LiveError.effect, afterSplice)
    else (.error .bounds, afterRead)

theorem live_length_failure_precedes_splice (length : handle → σ → Except ε Nat × σ)
    (splice : handle → Usize → σ → Except ε α × σ) (array : handle) (index : Usize)
    (before after : σ) (error : ε) (read : length array before = (.error error, after)) :
    removeLive length splice array index before = (.error (.effect error), after) := by
  simp [removeLive, read]

theorem live_oob_precedes_splice (length : handle → σ → Except ε Nat × σ)
    (splice : handle → Usize → σ → Except ε α × σ) (array : handle) (index : Usize)
    (before after : σ) (size : Nat) (read : length array before = (.ok size, after))
    (outside : size ≤ index.val) :
    removeLive length splice array index before = (.error .bounds, after) := by
  simp [removeLive, read, Nat.not_lt_of_ge outside]

theorem live_inbounds_uses_original_receiver_and_index
    (length : handle → σ → Except ε Nat × σ)
    (splice : handle → Usize → σ → Except ε α × σ) (array : handle) (index : Usize)
    (before afterRead afterSplice : σ) (size : Nat) (observed : Except ε α)
    (read : length array before = (.ok size, afterRead)) (inside : index.val < size)
    (removed : splice array index afterRead = (observed, afterSplice)) :
    removeLive length splice array index before = (observed.mapError LiveError.effect, afterSplice) := by
  simp [removeLive, read, inside, removed]

#print axioms owned_success
#print axioms owned_oob
#print axioms owned_wide_index_refuses
#print axioms owned_zero_shifts_one
#print axioms live_length_failure_precedes_splice
#print axioms live_oob_precedes_splice
#print axioms live_inbounds_uses_original_receiver_and_index
end AeneasVectorRemove
