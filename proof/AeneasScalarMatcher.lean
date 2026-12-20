import AeneasScalar
import Lean
/- Untrusted fixed-width matcher admission helpers. No Core/JS semantics or
source preservation theorem is introduced here. -/
namespace AeneasScalarMatcher
open Lean Lean.Meta AeneasScalar
private def naturalLiteral (e : Expr) : MetaM Nat := do
  let e := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let .lit (.natVal n) := e | throwError "expected natural literal"
  return n
-- Interpret a canonical i32 pattern as a signed integer. The reader
-- validates the width and range before calling this model.
def signedValue32 (bits : Nat) : Int :=
  if bits < 2147483648 then (bits : Int) else (bits : Int) - 4294967296

theorem signedValue32_bounds (bits : Nat) (h : bits < 4294967296) :
    -2147483648 ≤ signedValue32 bits ∧ signedValue32 bits < 2147483648 := by
  unfold signedValue32
  split <;> omega

open Aeneas Aeneas.Std in
theorem signedValue32_eq (bits : Nat) (h : bits < 4294967296) :
    I32.ofIntCore (signedValue32 bits) (signedValue32_bounds bits h) =
      @IScalar.mk .I32 (BitVec.ofNat 32 bits) := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  apply BitVec.eq_of_toNat_eq
  change (signedValue32 bits % 4294967296).toNat = bits % 4294967296
  have smallMod : (bits : Int) % 4294967296 = bits :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [Nat.mod_eq_of_lt h]
  unfold signedValue32
  split
  · rw [smallMod, Int.toNat_natCast]
  · rw [Int.sub_emod_right, smallMod, Int.toNat_natCast]

#print axioms signedValue32_bounds
#print axioms signedValue32_eq

-- Match the unsigned bit pattern before interpreting the sign. Accept only
-- the exact width and a canonical residue, never BitVec's modulo coercion.
private def signedPattern (e : Expr) : MetaM ScalarExpr := do
  unless e.isAppOfArity ``Aeneas.Std.IScalar.mk 2 &&
      e.getAppArgs[0]! == mkConst ``Aeneas.Std.IScalarTy.I32 do
    throwError "expected i32 literal pattern"
  let bv := e.getAppArgs[1]!
  unless bv.isAppOfArity ``BitVec.ofNat 2 do throwError "expected bitvector literal pattern"
  unless (← naturalLiteral bv.getAppArgs[0]!) == 32 do throwError "expected 32-bit pattern"
  let bits ← naturalLiteral bv.getAppArgs[1]!
  if h : bits < 4294967296 then
    return .signedLiteral (signedValue32 bits) (signedValue32_bounds bits h)
  throwError "i32 pattern out of range"

-- Literal patterns are inspected before any BitVec reduction: an out-of-range
-- tag must refuse rather than silently wrap to another byte/discriminant.
def patternLiteral (ty : Scalar) (e : Expr) : MetaM ScalarExpr := do
  if ty == .i32 then return ← signedPattern e
  let (kind, width, label) ← match ty with
    | .u8 => pure (``Aeneas.Std.UScalarTy.U8, 8, "u8")
    | .u32 => pure (``Aeneas.Std.UScalarTy.U32, 32, "u32")
    | _ => throwError "unsupported scalar literal pattern type"
  unless e.isAppOfArity ``Aeneas.Std.UScalar.mk 2 && e.getAppArgs[0]! == mkConst kind do
    throwError "expected {label} literal pattern"
  let bv := e.getAppArgs[1]!
  unless bv.isAppOfArity ``BitVec.ofNat 2 do throwError "expected bitvector literal pattern"
  unless (← naturalLiteral bv.getAppArgs[0]!) == width do throwError "expected {width}-bit pattern"
  let n ← naturalLiteral bv.getAppArgs[1]!
  match ty with
  | .u8 =>
    if h : n < 256 then return .byteLiteral ⟨n,h⟩ else throwError "u8 pattern out of range"
  | .u32 =>
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 pattern out of range"
  | _ => throwError "unsupported scalar literal pattern type"

def requireSubject (actual expected : Scalar) : MetaM Unit := do
  match actual, expected with
  | .u8, .u8 | .u32, .u32 | .i32, .i32 => pure ()
  | _, _ => throwError "scalar matcher subject type mismatch"
def requireShape (params discriminants remaining alternatives : Nat) (inLoop : Bool) : MetaM Unit := do
  unless params == 0 && discriminants == 1 && remaining == 0 && alternatives > 0 do
    if inLoop then throwError "unsupported loop matcher shape"
    else throwError "unsupported scalar matcher shape"
end AeneasScalarMatcher

namespace AeneasScalar
open Aeneas Aeneas.Std
-- Nondependent wrapper elimination only; every source theorem is still checked.
@[simp] theorem u8_cases {α : Sort u} (value : U8) (f : BitVec 8 → α) :
    @UScalar.casesOn .U8 (fun _ => α) value f = f value.bv := by cases value; rfl
@[simp] theorem i32_cases {α : Sort u} (value : I32) (f : BitVec 32 → α) :
    @IScalar.casesOn .I32 (fun _ => α) value f = f value.bv := by cases value; rfl
end AeneasScalar
#print axioms AeneasScalar.u8_cases
#print axioms AeneasScalar.i32_cases
