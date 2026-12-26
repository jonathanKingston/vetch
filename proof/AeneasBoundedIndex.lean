import BoundedIndexArtifact

/- This module is checked against the fresh, kernel-checked compact export
for each source width. The proof refers to the parsed bytes through the
symbolic executor's computed tree. No assumption about native getters is
part of the pure JsCore input model. -/
set_option Aeneas.customDoElab false

#print axioms AeneasJsCoreCheck.export_bad_offset

namespace ValidateBytes
open JsCore JsCore.Scalar
theorem index_bounds (xs : List Nat) (i : Nat)
    (fit : (i : Int) ≤ u32Max) (short : xs.length ≤ i) :
    ∃ f, callExport f program "unit.mjs" "read_byte" [.bytes xs, .num i] = .error .thrown :=
  AeneasJsCoreCheck.export_bad_offset e0_read_byte_computes (by decide +kernel) xs i fit short
end ValidateBytes
#print axioms ValidateBytes.index_bounds
