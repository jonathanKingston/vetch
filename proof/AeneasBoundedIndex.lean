import BoundedIndexArtifact

/- This module is checked against the fresh, kernel-checked compact export
for each source width. The proof refers to the parsed bytes through the
symbolic executor's computed tree. No assumption about native getters is
part of the pure JsCore input model. -/
set_option Aeneas.customDoElab false

namespace AeneasJsCoreCheck
open JsCore JsCore.Scalar JsCore.Sym

/-- This check ties the guard and the read to the same input slice and
the same u32 parameter. It accepts either spelling of the comparison. -/
def guardedOffset (target : Tree) : Bool :=
  match target with
  | .branch c y n => chkByteGuard c y n fun q s _ => q == 0 && s == .param 1
  | _ => false

/-- An additional claim for a direct byte read. The generic Claim excludes
out-of-bounds errors. Here the guard of the parsed export proves the throw,
including the case where the index equals the length. -/
theorem export_bad_offset {k : Nat} {prog : Program} {path : String} {exported : Name}
    {target : Tree}
    (hc : (symExport k prog path exported [.bytes, .u32]).map Tree.canon = some target.canon)
    (guarded : guardedOffset target = true) (xs : List Nat) (i : Nat)
    (fit : (i : Int) ≤ u32Max) (short : xs.length ≤ i) :
    ∃ f, callExport f prog path exported [.bytes xs, .num i] = .error .thrown := by
  have size : (xs.length : Int) ≤ u32Max := by omega
  obtain ⟨t, checked, same⟩ := AeneasJsCoreScalar.computes hc
  have typed : allOk (allocateAll [] [.bytes xs, .num i]).2
      (pad 2 (allocateAll [] [.bytes xs, .num i]).1) [.bytes, .u32] = true := by
    simp [allocateAll, allocate, pad, allOk, okTy, size, fit]
  have run := (symExport_sound checked [.bytes xs, .num i]).1 typed 0
  rw [same] at run
  have stopped : evalT ⟨[.ref 0, .num i], [.bytes xs], 0⟩ [] target = .panic := by
    unfold guardedOffset at guarded
    split at guarded <;> try contradiction
    unfold chkByteGuard at guarded
    split at guarded <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at guarded
    all_goals
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := guarded
      let ctx : Ctx := ⟨[.ref 0, .num i], [.bytes xs], 0⟩
      have pos : evalE ctx [] (.param 1) = some (.num i) := rfl
      have view : bytesOf ctx 0 = some xs := rfl
      try rw [eval_guard_ge]
      rw [eval_byte_guard view size pos 0, ite_eq_left short]
  simp only [allocateAll, allocate, List.length_nil, List.nil_append, stopped] at run
  exact run

end AeneasJsCoreCheck
#print axioms AeneasJsCoreCheck.export_bad_offset

namespace ValidateBytes
open JsCore JsCore.Scalar
theorem index_bounds (xs : List Nat) (i : Nat)
    (fit : (i : Int) ≤ u32Max) (short : xs.length ≤ i) :
    ∃ f, callExport f program "unit.mjs" "read_byte" [.bytes xs, .num i] = .error .thrown :=
  AeneasJsCoreCheck.export_bad_offset e0_read_byte_computes (by decide +kernel) xs i fit short
end ValidateBytes
#print axioms ValidateBytes.index_bounds
