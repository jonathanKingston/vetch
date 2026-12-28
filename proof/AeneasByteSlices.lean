import AeneasParse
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

-- For any decoded str view, including the view of an owned String, the
-- source length and checked reads agree with the UTF-8 encoding. We model
-- TextEncoder.encode by those bytes. No JS execution is certified here.
theorem as_bytes_observations {view : Slice U8} {text : String}
    (valid : AeneasBorrowedText.decode view = some text) (i : Usize) :
    (Slice.len view).val = text.utf8ByteSize ∧
    (do let byte ← Slice.index_usize view i
        .ok byte.val : Result Nat) =
      Result.ofOption ((text.toByteArray[i.val]?).map UInt8.toNat) .arrayOutOfBounds := by
  have encoded : text.toByteArray.data.toList.map UInt8.toNat = view.val.map (·.val) := by
    rw [AeneasBorrowedText.decode_exact valid]
    exact AeneasParse.units_bytes view
  constructor
  · simpa only [List.length_map, Array.length_toList, ByteArray.size_data, String.size_toByteArray,
      Slice.len_val, Slice.length] using congrArg List.length encoded.symm
  · rw [show text.toByteArray[i.val]? = text.toByteArray.data[i.val]? from rfl,
      ← Array.getElem?_toList, ← List.getElem?_map, encoded, List.getElem?_map,
      Slice.index_usize, Slice.getElem?_Usize_eq]
    cases view.val[i.val]? <;> simp

#print axioms as_bytes_observations
#print axioms offset_agrees
#print axioms bounded_read_agrees

end AeneasByteSlices
#print axioms AeneasByteSlices.u32_to_usize_preserves_nat64
#print axioms AeneasByteSlices.bounded_view_length_fits_usize64
