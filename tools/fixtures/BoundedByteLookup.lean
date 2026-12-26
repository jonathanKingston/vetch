import Std

/-!
A model of a two-level immutable byte lookup. All offsets are logical
indices, independent of representation padding. We check the eager fallback,
the intermediate arithmetic in evaluation order and the final access.
The statements concern this model. The LLBC reader, Rust translation and
JavaScript implementation require separate evidence.
-/
namespace BoundedByteLookup

structure Table where
  trie : List Nat
  width : Nat
  base : Nat
  fallback : Nat

namespace Table

def selected (t : Table) (z : t.fallback < t.trie.length) (cp : Nat) : Nat :=
  (t.trie[cp / 8 / t.width]?).getD t.trie[t.fallback]

def position (t : Table) (k cp : Nat) : Nat :=
  t.base + k * t.width / 2 + cp / 8 % t.width

def offset (t : Table) (z : t.fallback < t.trie.length) (cp : Nat) : Nat :=
  t.position (t.selected z cp) cp

def last (t : Table) (top : Nat) : Nat :=
  t.base + top * t.width / 2 + (t.width - 1)

/-- A sufficient bound for 32-bit and wider target words. -/
structure Safe (t : Table) (len top : Nat) : Prop where
  positive : 0 < t.width
  widthFits : t.width < 2^32
  trieFits : t.trie.length < 2^32
  leafFits : len < 2^32
  eager : t.fallback < t.trie.length
  byte : top < 256
  values : t.trie.all (fun k => decide (k ≤ top)) = true
  product : top * t.width < 2^32
  bound : t.last top < len

/-- The default is read even if the optional lookup succeeds. -/
def checkedIndex (t : Table) (capacity cp : Nat) : Option Nat := do
  let fallback ← t.trie[t.fallback]?
  let k := (t.trie[cp / 8 / t.width]?).getD fallback
  if 0 < t.width ∧ t.width < capacity ∧ t.trie.length < capacity ∧ cp < capacity ∧
      k < 256 ∧ k * t.width < capacity ∧
      t.base + k * t.width / 2 < capacity ∧ t.position k cp < capacity then
    some (t.position k cp)
  else none

theorem missingFallback (t : Table) (capacity cp : Nat) (miss : t.trie.length ≤ t.fallback) :
    t.checkedIndex capacity cp = none := by
  simp [checkedIndex, List.getElem?_eq_none miss]

variable {t : Table} {len top : Nat}

/-- A hit and the eager fallback both select bytes of the same trie. -/
theorem selected_le (h : t.Safe len top) (cp : Nat) : t.selected h.eager cp ≤ top := by
  have member : t.selected h.eager cp ∈ t.trie := by
    unfold selected
    by_cases hit : cp / 8 / t.width < t.trie.length
    · rw [List.getElem?_eq_getElem hit]
      exact List.getElem_mem hit
    · rw [List.getElem?_eq_none (Nat.not_lt.mp hit)]
      exact List.getElem_mem h.eager
  exact of_decide_eq_true (List.all_eq_true.mp h.values _ member)

theorem upper (h : t.Safe len top) (cp : Nat) : t.offset h.eager cp ≤ t.last top := by
  have product := Nat.mul_le_mul_right t.width (selected_le h cp)
  have remainder := Nat.mod_lt (cp / 8) h.positive
  unfold offset position last
  omega

theorem checked_index (h : t.Safe len top) (cp capacity : Nat)
    (fits : cp < capacity) (wide : 2^32 ≤ capacity) :
    t.checkedIndex capacity cp = some (t.offset h.eager cp) := by
  have product := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t.width (selected_le h cp)) h.product
  have bound := Nat.lt_of_le_of_lt (upper h cp) h.bound
  have good :
      0 < t.width ∧ t.width < capacity ∧ t.trie.length < capacity ∧ cp < capacity ∧
      t.selected h.eager cp < 256 ∧ t.selected h.eager cp * t.width < capacity ∧
      t.base + t.selected h.eager cp * t.width / 2 < capacity ∧
      t.position (t.selected h.eager cp) cp < capacity := by
    have leafFits := h.leafFits
    have trieFits := h.trieFits
    have widthFits := h.widthFits
    have positive := h.positive
    have byte := Nat.lt_of_le_of_lt (selected_le h cp) h.byte
    unfold offset position at bound
    unfold position
    omega
  unfold selected at good
  simp only [checkedIndex, List.getElem?_eq_getElem h.eager, Option.bind_eq_bind,
    Option.bind_some, good, and_self, ite_true, offset, selected]

end Table

abbrev Leaf (len : Nat) := Vector (BitVec 8) len

def checked {len : Nat} (t : Table) (leaf : Leaf len) (capacity cp : Nat) : Option Bool := do
  let i ← t.checkedIndex capacity cp
  let byte ← leaf[i]?
  return decide (((byte >>> (cp % 8)) &&& (1 : BitVec 8)) ≠ 0)

/-- The proof-indexed read uses the modulo-8 shift count of wrapping_shr. -/
def direct {len : Nat} (leaf : Leaf len) (i cp : Nat) (h : i < len) : Bool :=
  decide (((leaf[i] >>> (cp % 8 % 8)) &&& (1 : BitVec 8)) ≠ 0)

theorem agrees {t : Table} {len top : Nat} (h : t.Safe len top)
    (leaf : Leaf len) (capacity : Nat) (c : Char) (wide : 2^32 ≤ capacity) :
    ∃ bound : t.offset h.eager c.toNat < len,
      checked t leaf capacity c.toNat =
        some (direct leaf (t.offset h.eager c.toNat) c.toNat bound) := by
  have bound := Nat.lt_of_le_of_lt (Table.upper h c.toNat) h.bound
  refine ⟨bound, ?_⟩
  have fits : c.toNat < 2^32 := c.val.toNat_lt
  simp only [checked, Table.checked_index h c.toNat capacity (Nat.lt_of_lt_of_le fits wide) wide,
    Option.bind_eq_bind, Option.bind_some, Vector.getElem?_eq_getElem bound, direct, Nat.mod_mod]
  rfl

end BoundedByteLookup
