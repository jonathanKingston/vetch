import CheckedModule

/-! Check all byte inputs in sixteen groups to bound kernel memory. -/
namespace VsimdCheck
open JsCore HexModel

def checkGroup (g : Nat) : Bool :=
  (List.range 16).all fun j => checkByte (g * 16 + j)

theorem range_0 : checkGroup 0 = true := by decide_closed_kernel
theorem range_1 : checkGroup 1 = true := by decide_closed_kernel
theorem range_2 : checkGroup 2 = true := by decide_closed_kernel
theorem range_3 : checkGroup 3 = true := by decide_closed_kernel
theorem range_4 : checkGroup 4 = true := by decide_closed_kernel
theorem range_5 : checkGroup 5 = true := by decide_closed_kernel
theorem range_6 : checkGroup 6 = true := by decide_closed_kernel
theorem range_7 : checkGroup 7 = true := by decide_closed_kernel
theorem range_8 : checkGroup 8 = true := by decide_closed_kernel
theorem range_9 : checkGroup 9 = true := by decide_closed_kernel
theorem range_10 : checkGroup 10 = true := by decide_closed_kernel
theorem range_11 : checkGroup 11 = true := by decide_closed_kernel
theorem range_12 : checkGroup 12 = true := by decide_closed_kernel
theorem range_13 : checkGroup 13 = true := by decide_closed_kernel
theorem range_14 : checkGroup 14 = true := by decide_closed_kernel
theorem range_15 : checkGroup 15 = true := by decide_closed_kernel

theorem all_groups (i : Nat) (hi : i < 16) : checkGroup i = true := by
  have groups : (List.range 16).all checkGroup = true := by
    change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].all checkGroup = true
    simp only [List.all_cons, List.all_nil, range_0, range_1, range_2, range_3, range_4, range_5, range_6, range_7, range_8, range_9, range_10, range_11, range_12, range_13, range_14, range_15, Bool.and_self]
  exact List.all_eq_true.mp groups i (List.mem_range.mpr hi)

theorem observed_result (x : Nat) (hx : x < 256) :
    observed x = some (Int.ofNat (hexValue x)) := by
  have ok := all_groups (x / 16) (by omega)
  unfold checkGroup at ok
  have h := List.all_eq_true.mp ok (x % 16) (List.mem_range.mpr (by omega))
  have step : x / 16 * 16 + x % 16 = x := by omega
  rw [step] at h
  exact beq_iff_eq.mp h

open Aeneas Aeneas.Std Result in
theorem unhex_correct (x : U8) : ∃ y h, hex.unhex x = ok y ∧
    callExport 350 program "vsimd" "unhex" [.num x.val] = .ok (.num y.val, h) := by
  obtain ⟨y, ran, val⟩ := unhex_value x
  have goal := observed_result x.val (by scalar_tac)
  rw [← val] at goal
  unfold observed at goal
  split at goal
  · rename_i v heap run
    cases Option.some.inj goal
    exact ⟨y, heap, ran, run⟩
  · contradiction

#print axioms unhex_correct
end VsimdCheck
