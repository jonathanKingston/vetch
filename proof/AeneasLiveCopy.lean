import AeneasBorrowedText
import Lean

namespace AeneasLiveCopy
open Lean Meta Aeneas.Std

-- Count uses in the original expression before unfolding potentially
-- definitionally equal helpers. Repeated or absent calls are refused.
private def uses (target : Name) : Expr → Nat
  | .const n _ => if n == target then 1 else 0
  | .app f x => uses target f + uses target x
  | .lam _ t b _ | .forallE _ t b _ => uses target t + uses target b
  | .letE _ t v b _ => uses target t + uses target v + uses target b
  | .mdata _ e | .proj _ _ e => uses target e
  | _ => 0

private def ownedDefinition (owner decl : Name) : MetaM Expr := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? decl
    | throwError "live copy needs an imported source declaration"
  unless env.header.moduleNames[idx.toNat]? == some owner do
    throwError "live copy source owner mismatch for {decl}"
  let .defnInfo d ← getConstInfo decl
    | throwError "live copy needs a transparent function {decl}"
  return d.value

def checkCall (owner caller callee : Name) : MetaM Unit := do
  let source ← ownedDefinition owner caller
  let _ ← ownedDefinition owner callee
  unless uses callee source == 1 do
    throwError "live copy requires exactly one call to {callee} in {caller}"

def field (owner label : Name) : MetaM Nat := do
  let some schema := getStructureInfo? (← getEnv) owner
    | throwError "expected a source product"
  let some idx := schema.fieldNames.findIdx? (· == label)
    | throwError "missing source projection {label}"
  return idx

-- The literal helper assumes a u32 length. A borrowed Rust String instead
-- has a usize bound. Prove the copy for every accepted borrowed view.
private theorem array_bytes (bs : ByteArray) : bs.toList = bs.data.toList := by
  have aux (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
    fun_induction ByteArray.toList.loop bs i acc with
    | case1 i acc h ih =>
      have hi : i < bs.data.size := h
      rw [ih, List.drop_eq_getElem_cons (by simpa using hi : i < bs.data.toList.length)]
      have same : bs.get! i = bs.data[i] := by
        cases bs
        simp_all only [ByteArray.get!, getElem!_pos]
      simp [same]
    | case2 i acc h =>
      have hi : bs.data.size ≤ i := Nat.le_of_not_gt h
      rw [List.drop_eq_nil_of_le (by simpa using hi)]
      simp
  unfold ByteArray.toList
  simpa using aux 0 []

open AeneasBorrowedText in
theorem copy_text {text : String} {view : Str} (ok : borrowOwned text = .ok view) :
    toOwned view = .ok text := by
  have raw : bytes view = text.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [bytes, Array.toList_map]
    rw [show (fun byte : U8 => UInt8.ofNat byte.val) = UInt8.ofNat ∘ (fun byte : U8 => byte.val) from rfl,
        ← List.map_map, borrowOwned_bytes ok, List.map_map, array_bytes]
    simp [Function.comp_def]
  simp [toOwned, decode, raw, String.fromUTF8?, text.isValidUTF8]

#print axioms copy_text
end AeneasLiveCopy
