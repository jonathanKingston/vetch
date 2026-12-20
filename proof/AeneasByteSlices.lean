import AeneasScalar
import CoreByteSlices
/- Conditional representation facts only. A runtime width observation and source
   artifact hashes do not discharge `width` in the kernel. Source/TypeFact/Core/
   native-JS preservation and the extraction/module join remain open. -/
namespace AeneasByteSlices
open Aeneas Aeneas.Std

theorem u32_to_usize_preserves_nat64 (width : System.Platform.numBits = 64) (value : U32) :
    (UScalar.cast .Usize value).val = value.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits, width]
  decide

theorem bounded_view_length_fits_usize64 (width : System.Platform.numBits = 64)
    (view : CoreByteSlices.View) : view.bytes.length < 2 ^ UScalarTy.numBits .Usize := by
  simp only [UScalarTy.numBits, width]
  exact Nat.lt_trans view.bounded (by decide : 4294967296 < 2 ^ 64)

-- Reuse Slice.len_val, Slice.index_usize and CoreByteSlices' bounds-before-
-- conversion laws instead of counting duplicate copies as new source proofs.
-- Width agreement is conditional on the observed view and offset fitting
-- the public byte-slice boundary. There is no claim about arbitrary usize
-- arithmetic, getter stability or the width of the machine running Lean.
theorem offset_agrees (width : System.Platform.numBits = 64) (offset : U32) :
    (UScalar.cast .Usize offset).val = offset.val % (2 ^ 32) := by
  have h : offset.val < 2^32 := by
    have := offset.hBounds
    simp [UScalarTy.numBits] at this
    omega
  rw [u32_to_usize_preserves_nat64 width, Nat.mod_eq_of_lt h]

theorem bounded_read_agrees (view : CoreByteSlices.View) (i : Fin 4294967296)
    (read : Nat → α) :
    CoreByteSlices.guardedLookup (view.bytes.length % 2^32) (i.val % 2^32) id read =
    CoreByteSlices.guardedLookup (view.bytes.length % 2^64) (i.val % 2^64) id read := by
  have h : 4294967296 < 2^64 := by decide
  have len : view.bytes.length < 2^32 := view.bounded
  have off : i.val < 2^32 := i.isLt
  rw [Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt off,
    Nat.mod_eq_of_lt (Nat.lt_trans view.bounded h), Nat.mod_eq_of_lt (Nat.lt_trans i.isLt h)]

#print axioms offset_agrees
#print axioms bounded_read_agrees

end AeneasByteSlices
#print axioms AeneasByteSlices.u32_to_usize_preserves_nat64
#print axioms AeneasByteSlices.bounded_view_length_fits_usize64
