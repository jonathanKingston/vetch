module
public import AfterPercent.Funs
public section
open Aeneas Aeneas.Std AfterPercentModel

namespace PercentCursor

abbrev Iter := core.slice.iter.Iter Std.U8

theorem digit_domain (n : Nat) : rank n < 16 ↔
    (48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 70) ∨ (97 ≤ n ∧ n ≤ 102) := by
  unfold rank
  split_ifs <;> omega

private theorem char_byte (b : Std.U8) : (Char.ofNat b.val).toNat = b.val := by
  have valid : b.val.isValidChar := by
    have bound : b.val < 256 := b.bv.isLt
    unfold Nat.isValidChar
    omega
  rw [Char.ofNat, dite_eq_left valid]
  rfl

private theorem digit (b : Std.U8) :
    core.char.methods.Char.to_digit (Char.ofNat b.val) 16#u32 =
      .ok (if rank b.val < 16 then some (word (rank b.val)) else none) := by
  have good : 2 ≤ (16#u32).val ∧ (16#u32).val ≤ 36 := by decide
  simp only [core.char.methods.Char.to_digit, ite_eq_left good, char_byte]
  rfl

def byte (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

private theorem exact_byte (n : Nat) (h : n < 256) : (byte n).val = n := by
  exact Nat.mod_eq_of_lt h

private theorem small (n : Nat) (h : n < 256) :
    UScalar.tryMk .U8 n = Result.ok (byte n) := by
  have valid : UScalar.check_bounds .U8 n := by
    apply (UScalar.check_bounds_eq_inBounds .U8 n).mpr
    exact h
  rw [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left valid]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  rw [exact_byte _ h]
  rfl

private theorem cast (v : Nat) (h : v < 16) :
    (UScalar.cast .U8 (word v)).val = v := by
  rw [UScalar.cast_val_eq]
  change v % 4294967296 % 256 = v
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem scale (v : Nat) (h : v < 16) :
    (UScalar.cast .U8 (word v)) * 16#u8 = Result.ok (byte (v * 16)) := by
  change UScalar.tryMk .U8 ((UScalar.cast .U8 (word v)).val * 16) = _
  rw [cast _ h]
  apply small
  omega

private theorem combine (a b : Nat) (ha : a < 16) (hb : b < 16) :
    (byte (a * 16)) + (UScalar.cast .U8 (word b)) = Result.ok (byte (a * 16 + b)) := by
  let x := byte (a * 16)
  let y := UScalar.cast .U8 (word b)
  have fit : a * 16 + b < 256 := by omega
  have hx : x.val = a * 16 := exact_byte _ (by omega)
  have hy : y.val = b := cast _ hb
  have spec := UScalar.add_spec (x := x) (y := y) (by
    rw [hx, hy, UScalar.max]
    change a * 16 + b ≤ 255
    omega)
  change (x + y : Result Std.U8) = _
  cases h : (x + y : Result Std.U8) with
  | ret v =>
    rw [h, WP.spec_ok] at spec
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    rw [spec, hx, hy, exact_byte _ fit]
  | vis e k => simp only [h, WP.spec_vis] at spec
  | div => simp only [h, WP.spec_div] at spec

/-- The starting iterator is restored on every unsuccessful probe. -/
def expected (it : Iter) : Option Std.U8 × Iter :=
  if h : it.i < it.slice.len then
    let a := rank it.slice[it.i].val
    if a < 16 then
      if k : it.i + 1 < it.slice.len then
        let b := rank it.slice[it.i + 1].val
        if b < 16 then
          (some (byte (a * 16 + b)), {it with i := it.i + 2})
        else (none, it)
      else (none, it)
    else (none, it)
  else (none, it)

/-- On success the byte is the exact base-16 value without truncation. -/
theorem decoded (a b : Nat) (ha : a < 16) (hb : b < 16) :
    (byte (a * 16 + b)).val = a * 16 + b :=
  exact_byte _ (by omega)

theorem cursor (it : Iter) : after_percent_sign it = .ok (expected it) := by
  by_cases hi : it.i < it.slice.len
  case' pos =>
    by_cases a : rank it.slice[it.i].val < 16
    case' pos =>
      by_cases lo : it.i + 1 < it.slice.len
      case' pos =>
        by_cases b : rank it.slice[it.i + 1].val < 16
        case' pos =>
          have hmul := scale _ a
          have hadd := combine _ _ a b
  all_goals
    simp only [after_percent_sign, expected, bind_ok, uncurry_apply_pair,
      core.slice.iter.Iter.Insts.CoreCloneClone.clone, core.slice.iter.IteratorSliceIter.next,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      Char.Insts.CoreConvertFromU8.from, lift, digit,
      _root_.dite_true, _root_.dite_false, _root_.ite_true, _root_.ite_false, *]

#print axioms digit_domain
#print axioms decoded
#print axioms cursor
end PercentCursor
