import JsCore.Reflect

/-!
An equality ties the extracted scalar function to an actual shared module.
The function takes a decoded word. The source matcher and the JS wrapper
that validates and decodes the character are outside the theorem. Native
comparisons in tools/verify_char_ascii.py exercise both on all Rust chars.
-/
open JsCore JsCore.Parse
namespace AsciiScalar
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

open Lean Elab Term in
elab "asciiChars! " doc:ident : term => do
  let .const c _ ← elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal text) := d.value | throwError "expected a literal"
  return Lean.toExpr text.toList

private theorem checked {s : String} (cs : List Char) {p : Program} (hs : String.ofList cs = s)
    (hp : parseProgramChars [("ascii", cs)] = some p) :
    parseProgram [("ascii", s)] = some p := by
  simp only [parseProgram, List.map, ← hs, String.toList_ofList, hp]

def emitted : String := include_str "module.mjs"
def before : String := include_str "prefix.mjs"
def scalar : String := include_str "scalar.mjs"
def after : String := include_str "suffix.mjs"
def program : Program := [("ascii", jsCoreModule! scalar)]

private theorem fragment_bytes : emitted = before ++ scalar ++ after := by
  have pre : String.ofList (asciiChars! before) = before := rfl
  have sub : String.ofList (asciiChars! scalar) = scalar := rfl
  have post : String.ofList (asciiChars! after) = after := rfl
  have full :
      String.ofList ((asciiChars! before) ++ (asciiChars! scalar) ++ (asciiChars! after)) =
        emitted := rfl
  rw [String.ofList_append, String.ofList_append, pre, sub, post] at full
  exact full.symm

private theorem fragment_parses : parseProgram [("ascii", scalar)] = some program := by
  exact checked (asciiChars! scalar) rfl (by check_js_parse)

private theorem threshold :
    (fun x : Int => callFunction 14 program "ascii" "$s5_kernel" [.num x] []) =
    (fun x : Int => .ok (.bool (decide (x ≤ 127)), [])) := by check_js_parse

theorem all_characters (c : Char) :
    emitted = before ++ scalar ++ after ∧
    parseProgram [("ascii", scalar)] = some program ∧
    callFunction 14 program "ascii" "$s5_kernel" [.num c.toNat] [] =
      .ok (.bool (decide (Int.ofNat c.toNat ≤ 127)), []) :=
  ⟨fragment_bytes, fragment_parses, congrFun threshold c.toNat⟩

def changed : String := include_str "changed.mjs"
def changedProgram : Program := [("ascii", jsCoreModule! changed)]
private theorem changed_parses : parseProgram [("ascii", changed)] = some changedProgram := by
  exact checked (asciiChars! changed) rfl (by check_js_parse)

theorem changed_boundary :
    parseProgram [("ascii", changed)] = some changedProgram ∧
    callFunction 14 program "ascii" "$s5_kernel" [.num 127] [] = .ok (.bool true, []) ∧
    callFunction 14 changedProgram "ascii" "$s5_kernel" [.num 127] [] = .ok (.bool false, []) :=
  ⟨changed_parses, by check_js_parse, by check_js_parse⟩

/-!
The following arithmetic model is independent of JsCore. It covers the
four-limb operation used in char_predicates/bitmap.rs after validating the
guard, literal and shift. The native tests exercise the complete modules.
-/
namespace Bitmap

/-- Source predicate for a literal u128 and a scalar input. -/
def source (m cp : Nat) : Bool :=
  if cp ≤ 127 then decide (m &&& (1 <<< cp) ≠ 0) else false

def limb (m k : Nat) : Nat := (m >>> (k * 32)) % 2^32

def table (m : Nat) : Array Nat := #[limb m 0, limb m 1, limb m 2, limb m 3]

private theorem lookup (m k : Nat) (h : k < 4) : (table m)[k]? = some (limb m k) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- A failed array access or out-of-range shift returns none. -/
def lowered (m cp : Nat) : Option Bool :=
  if cp ≤ 127 then
    let index := cp >>> 5
    let bit := cp &&& 31
    if bit < 32 then
      (table m)[index]?.map fun word => decide (((word >>> bit) &&& 1) ≠ 0)
    else none
  else some false

private theorem limb_fits (m k : Nat) : limb m k < 2^32 :=
  Nat.mod_lt _ (by decide)

private theorem source_shift_fits (cp : Nat) (h : cp ≤ 127) : 1 <<< cp < (2 : Nat)^128 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem selected (n k : Nat) :
    decide (n &&& (1 <<< k) ≠ 0) = n.testBit k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : n.testBit k = true
  · have nz : n &&& (2^k) ≠ 0 := by
      intro e
      have := congrArg (fun x : Nat => x.testBit k) e
      simp [h] at this
    simp [h, nz]
  · have z : n &&& (2^k) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : k = i
      · subst i
        simp [h]
      · simp [e]
    simp [z, h]

/-- Every accepted input has the source result, with neither failure mode reachable. -/
private theorem correct (m cp : Nat) : lowered m cp = some (source m cp) := by
  unfold source lowered
  by_cases h : cp ≤ 127
  · have j : cp >>> 5 = cp / 32 := Nat.shiftRight_eq_div_pow _ _
    have b : cp &&& 31 = cp % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    have idx : cp / 32 < 4 := by omega
    have off : cp % 32 < 32 := by omega
    have reconstruct : cp / 32 * 32 + cp % 32 = cp := by omega
    have low (n : Nat) : decide (n &&& 1 ≠ 0) = n.testBit 0 := selected n 0
    simp only [h, ite_true, j, b, lookup m _ idx, off, Option.map_some, low, selected, limb,
      Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_mod_two_pow, decide_true,
      Bool.true_and, reconstruct]
  · simp [h]

/-- All four emitted literals fit u32. The Rust u128 shift never
overflows under this guard. No array or shift failure is reachable. -/
theorem guarded (mask : BitVec 128) (c : Char) :
    (∀ i, limb mask.toNat i < 2^32) ∧
    (c.toNat ≤ 127 → 1 <<< c.toNat < (2 : Nat)^128) ∧
    lowered mask.toNat c.toNat = some
      (if c.toNat ≤ 127 then decide (mask &&& ((1 : BitVec 128) <<< c.toNat) ≠ (0 : BitVec 128)) else false) := by
  refine ⟨limb_fits _, source_shift_fits _, ?_⟩
  rw [correct]
  unfold source
  by_cases h : c.toNat ≤ 127
  · have shift : ((1 : BitVec 128) <<< c.toNat).toNat = 1 <<< c.toNat := by
      rw [BitVec.toNat_shiftLeft]
      exact Nat.mod_eq_of_lt (source_shift_fits _ h)
    simp only [h, ite_true, BitVec.toNat_ne, BitVec.toNat_and, shift]
    rfl
  · simp [h]

end Bitmap

#print axioms all_characters
#print axioms changed_boundary
#print axioms Bitmap.guarded
end AsciiScalar
