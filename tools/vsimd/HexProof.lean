import VsimdHex

/-! Total correctness of the generated vsimd constant table. -/
open Aeneas Aeneas.Std Result
namespace HexModel

private theorem returns {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ y, r = ok y ∧ p y := by
  cases r with
  | ret y => exact ⟨y, rfl, (WP.spec_ok _).mp h⟩
  | vis _ _ => simp at h
  | div => simp at h

def hexValue (x : Nat) : Nat :=
  if 48 ≤ x ∧ x ≤ 57 then x - 48
  else if 97 ≤ x ∧ x ≤ 102 then x - 97 + 10
  else if 65 ≤ x ∧ x ≤ 70 then x - 65 + 10
  else 255

private theorem if_both {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p then if q then a else b else b) = (if p ∧ q then a else b) := by
  by_cases h : p <;> simp [h]

private theorem letter_value (x k : U8) (lo : k.val ≤ x.val) (hi : x.val ≤ k.val + 5) :
    (do let v ← x - k
        v + 10#u8) ⦃ y => y.val = x.val - k.val + 10 ⦄ := by
  apply WP.spec_bind (U8.sub_spec (x := x) (y := k) lo)
  intro v hv
  apply WP.spec_mono (U8.add_spec (x := v) (y := 10#u8) (by scalar_tac))
  intro y hy
  rw [hy, hv.1]
  rfl

theorem parse_hex_value (x : U8) : hex.parse_hex x ⦃ y => y.val = hexValue x.val ⦄ := by
  simp [hex.parse_hex, if_both]
  by_cases d : 48 ≤ x.val ∧ x.val ≤ 57
  · rw [ite_eq_left d]
    apply WP.spec_mono (U8.sub_spec (x := x) (y := 48#u8) d.1)
    intro y hy
    rw [hexValue, ite_eq_left d]
    exact hy.1
  rw [ite_eq_right d]
  by_cases l : 97 ≤ x.val ∧ x.val ≤ 102
  · rw [ite_eq_left l]
    simpa [hexValue, d, l] using letter_value x 97#u8 l.1 l.2
  rw [ite_eq_right l]
  by_cases u : 65 ≤ x.val ∧ x.val ≤ 70
  · rw [ite_eq_left u]
    simpa [hexValue, d, l, u] using letter_value x 65#u8 u.1 u.2
  rw [ite_eq_right u]
  apply (WP.spec_ok _).mpr
  simp [hexValue, d, l, u]

theorem parse_hex_total (x : U8) : ∃ y, hex.parse_hex x = ok y := by
  obtain ⟨y, hy, _⟩ := returns (parse_hex_value x)
  exact ⟨y, hy⟩

private abbrev Table := Aeneas.Std.Array U8 256#usize

theorem in_table (a : Table) (x : U8) : x.val < a.val.length := by
  rw [Array.property]
  scalar_tac

/-- Every index strictly before the next write has its specified byte. -/
private def Filled (a : Table) (n : Nat) : Prop :=
  ∀ x : U8, x.val < n → hex.parse_hex x = ok (a[x.val]'(in_table a x))

private theorem advance (a : Table) (i : Usize) (b v : U8)
    (old : Filled a i.val) (hb : b.val = i.val) (hv : hex.parse_hex b = ok v) :
    Filled (a.set i v) (i.val + 1) := by
  intro x hx
  by_cases eq : i.val = x.val
  · rw [Array.getElem_Nat_set_eq a i x.val v (in_table _ _) eq]
    have bx : b = x := UScalar.eq_of_val_eq (hb.trans eq)
    exact bx ▸ hv
  · rw [Array.getElem_Nat_set_ne a i x.val v (in_table _ _) eq]
    exact old x (by omega)

private theorem table_spec : hex.unhex.UNHEX_TABLE ⦃ a => Filled a 256 ⦄ := by
  unfold hex.unhex.UNHEX_TABLE hex.unhex.UNHEX_TABLE_loop
  apply loop.spec_decr_nat (fun s => 256 - s.2.val)
    (fun s => Filled s.1 s.2.val) _ _ _ ?_ ?_
  · rintro ⟨a, i⟩ (old : Filled a i.val)
    dsimp only
    unfold hex.unhex.UNHEX_TABLE_loop.body
    by_cases lt : i < 256#usize
    · rw [ite_eq_left lt]
      apply WP.spec_bind (UScalar.cast_inBounds_spec .U8 i (by scalar_tac))
      intro b hb
      obtain ⟨v, hv⟩ := parse_hex_total b
      rw [hv, bind_ok]
      apply WP.spec_bind (Array.update_spec a i v (by scalar_tac))
      intro a' ha
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro j hj
      apply (WP.spec_ok _).mpr
      have next : j.val = i.val + 1 := by simpa using hj
      change Filled a' j.val ∧ 256 - j.val < 256 - i.val
      rw [ha, next]
      exact ⟨advance a i b v old hb hv, by scalar_tac⟩
    · rw [ite_eq_right lt]
      apply (WP.spec_ok _).mpr
      exact fun x hx => old x (by scalar_tac)
  · intro x hx
    scalar_tac

/-- The exact generated initializer terminates and computes all 256 entries. -/
theorem unhex_table_correct : ∃ a, hex.unhex.UNHEX_TABLE = ok a ∧
    ∀ x : U8, hex.parse_hex x = ok (a[x.val]'(in_table a x)) := by
  obtain ⟨a, ha, full⟩ := returns table_spec
  exact ⟨a, ha, fun x => full x (by scalar_tac)⟩

theorem unhex_eq_parse_hex (x : U8) : hex.unhex x = hex.parse_hex x := by
  obtain ⟨a, ha, cells⟩ := unhex_table_correct
  unfold hex.unhex
  rw [ha, bind_ok, lift, bind_ok]
  obtain ⟨y, hy, val⟩ := returns (Array.index_usize_spec a (UScalar.cast .Usize x) (by scalar_tac))
  rw [hy, cells x]
  simp only [U8.cast_Usize_val_eq] at val
  exact congrArg ok val

theorem unhex_total (x : U8) : ∃ y, hex.unhex x = ok y := by
  rw [unhex_eq_parse_hex]
  exact parse_hex_total x

theorem unhex_value (x : U8) : ∃ y, hex.unhex x = ok y ∧ y.val = hexValue x.val := by
  rw [unhex_eq_parse_hex]
  exact returns (parse_hex_value x)

#print axioms parse_hex_total
#print axioms unhex_table_correct
#print axioms unhex_eq_parse_hex
#print axioms unhex_total
#print axioms unhex_value
end HexModel
