import Gread_byte

/- Check the default emitter's own parsed read_byte.mjs in addition to
the generic agreement and invalid-input proofs. -/
set_option Aeneas.customDoElab false

#print axioms AeneasJsCoreCheck.export_bad_offset

namespace Gread_byte
open JsCore JsCore.Scalar
theorem index_bounds (xs : List Nat) (i : Nat)
    (fit : (i : Int) ≤ u32Max) (short : xs.length ≤ i) :
    ∃ f, callExport f program "read_byte.mjs" "read_byte" [.bytes xs, .num i] = .error .thrown :=
  AeneasJsCoreCheck.export_bad_offset e0_read_byte_computes (by decide +kernel) xs i fit short
end Gread_byte
#print axioms Gread_byte.index_bounds
