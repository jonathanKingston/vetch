module
public import Aeneas
@[expose] public section

/- Explicit linkage for the opaque Rust core::num wrapping_neg declarations.
   Both widths use subtraction in the underlying ring of 32-bit words.
   No theorem here identifies an unbound external axiom with this model. -/
namespace AeneasWrappingNeg
open Aeneas.Std

def unsignedWord (x : U32) : Result U32 :=
  .ok (core.num.U32.wrapping_sub 0#u32 x)

def signedWord (x : I32) : Result I32 :=
  .ok (core.num.I32.wrapping_sub 0#i32 x)

theorem unsigned_bits (x : U32) :
    unsignedWord x = .ok (⟨-x.bv⟩ : U32) := by
  exact congrArg (fun b : BitVec 32 => Result.ok (⟨b⟩ : U32)) (BitVec.zero_sub x.bv)

theorem signed_bits (x : I32) :
    signedWord x = .ok (⟨-x.bv⟩ : I32) := by
  exact congrArg (fun b : BitVec 32 => Result.ok (⟨b⟩ : I32)) (BitVec.zero_sub x.bv)

#print axioms unsigned_bits
#print axioms signed_bits
end AeneasWrappingNeg
