module
public import Aeneas
-- The library theorem is about checked_sub_IScalar. Its I32 wrapper is
-- defined in a public section, with implementation available via import all.
import all Aeneas.Std.Scalar.CheckedOps.Sub
@[expose] public section

/- Explicit linkage for the opaque signed checked_neg. The minimum
   produces the absent variant. -/
namespace AeneasCheckedNeg
open Aeneas.Std

def checkedWord (x : I32) : Result (Option I32) :=
  lift (I32.checked_sub 0#i32 x)

theorem checked_value (x : I32) :
    match I32.checked_sub 0#i32 x with
    | some y => checkedWord x = .ok (some y) ∧ y.val = -x.val ∧ x.val ≠ -2147483648
    | none => checkedWord x = .ok none ∧ x.val = -2147483648 := by
  have h := I32.checked_sub_bv_spec 0#i32 x
  have lo : -2147483648 ≤ x.val := x.hmin
  have hi : x.val < 2147483648 := x.hmax
  have z : (0#i32).val = 0 := by decide
  have l : I32.min = -2147483648 := I32.min_eq
  have u : I32.max = 2147483647 := I32.max_eq
  unfold checkedWord
  have same : I32.checked_sub 0#i32 x = core.num.checked_sub_IScalar 0#i32 x := by rfl
  rw [← same] at h
  revert h
  cases I32.checked_sub 0#i32 x <;> intro h <;>
    simp only [z, l, u] at h <;> exact ⟨rfl, by omega⟩

#print axioms checked_value
end AeneasCheckedNeg
