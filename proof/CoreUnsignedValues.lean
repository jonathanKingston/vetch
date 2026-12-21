import CoreScalar

/- Mathematical model for canonical unsigned backend values. This is not a proof
   of Rust TypeFacts, native JavaScript arithmetic/conversion, Oxc printing, or a
   frontend bridge. Nat deliberately excludes JavaScript signed zero: SameValue
   preservation is covered separately by runtime tests. -/
namespace CoreUnsignedValues

def safeMaximum : Nat := 9007199254740991
def usizeModulus : Nat := 18446744073709551616

inductive Representation where
  | number (value : Nat)
  | bigint (value : Nat)
  deriving DecidableEq, Repr

def decode : Representation → Nat
  | .number n | .bigint n => n

def encode (value : Nat) : Representation :=
  if value ≤ safeMaximum then .number value else .bigint value

def Canonical : Representation → Prop
  | .number n => n ≤ safeMaximum
  | .bigint n => safeMaximum < n ∧ n < usizeModulus

theorem decode_encode (value : Nat) : decode (encode value) = value := by
  unfold encode
  split <;> rfl

theorem encode_injective {a b : Nat} (h : encode a = encode b) : a = b := by
  have := congrArg decode h
  simpa only [decode_encode] using this

theorem strict_equality_iff (a b : Nat) : encode a = encode b ↔ a = b :=
  ⟨encode_injective, congrArg encode⟩

theorem encoded_range {value : Nat} (h : value < usizeModulus) :
    Canonical (encode value) := by
  unfold encode
  split
  · exact ‹value ≤ safeMaximum›
  · exact ⟨Nat.lt_of_not_ge ‹¬value ≤ safeMaximum›, h⟩

theorem canonical_reencode {r : Representation} (h : Canonical r) :
    encode (decode r) = r := by
  cases r with
  | number n => simp only [Canonical] at h; simp [decode, encode, h]
  | bigint n =>
      simp only [Canonical] at h
      simp [decode, encode, Nat.not_le.mpr h.1]

theorem canonical_decode_injective {a b : Representation}
    (ha : Canonical a) (hb : Canonical b) (h : decode a = decode b) : a = b := by
  rw [← canonical_reencode ha, ← canonical_reencode hb, h]

theorem canonical_number_exact {n : Nat} (h : Canonical (.number n)) :
    n < 9007199254740992 := by
  change n ≤ 9007199254740991 at h
  omega

theorem bigint_bounds_before_small_conversion {n : Nat}
    (admitted : n < usizeModulus) (small : n ≤ safeMaximum) :
    n < usizeModulus ∧ Canonical (.number n) ∧ encode n = .number n := by
  exact ⟨admitted, small, by simp [encode, small]⟩

theorem narrowing_exact_number {bound value : Nat}
    (positive : 0 < bound) (small : bound ≤ 9007199254740992) :
    CoreScalar.cast bound value < bound ∧
    CoreScalar.cast bound value ≤ safeMaximum := by
  have range := CoreScalar.cast_preserves_range (value := value) positive
  constructor
  · exact range
  · unfold safeMaximum
    omega

theorem narrowing_u8 (value : Nat) :
    CoreScalar.cast 256 value < 256 ∧ Canonical (.number (CoreScalar.cast 256 value)) :=
  narrowing_exact_number (by decide) (by decide)

theorem narrowing_u32 (value : Nat) :
    CoreScalar.cast 4294967296 value < 4294967296 ∧
    Canonical (.number (CoreScalar.cast 4294967296 value)) :=
  narrowing_exact_number (by decide) (by decide)

theorem widening_representation_identity {small large value : Nat}
    (range : value < small) (widths : small ≤ large) :
    encode (CoreScalar.cast large value) = encode value := by
  rw [CoreScalar.widening_identity range widths]

/- Model the checked Number helpers on mathematical integers. Byte and word
   subtraction share one negative-result guard. Only the addition limit varies.
   Native Number evaluation (including -0) and printing are separate obligations. -/
def checkedByteSum (left right : Nat) : CoreScalar.Outcome :=
  if left + right > 255 then .error .overflow else .ok (left + right)

def checkedDifference (left right : Nat) : CoreScalar.Outcome :=
  let diff := (left : Int) - right
  if diff < 0 then .error .underflow else .ok diff.toNat

theorem checked_byte_sum_agrees (left right : Nat) :
    checkedByteSum left right = CoreScalar.add 256 left right := by
  unfold checkedByteSum CoreScalar.add CoreScalar.bounded
  split <;> split <;> first | rfl | omega

theorem checked_difference_agrees (left right : Nat) :
    checkedDifference left right = CoreScalar.sub left right := by
  unfold checkedDifference CoreScalar.sub
  dsimp only
  split <;> split
  · omega
  · rfl
  · congr 1
    omega
  · omega

theorem byte_intermediates_exact {a b : Nat} (ha : a < 256) (hb : b < 256) :
    a + b ≤ safeMaximum ∧ -(safeMaximum : Int) ≤ (a : Int) - b ∧
    (a : Int) - b ≤ safeMaximum := by
  unfold safeMaximum
  omega

theorem byte_difference_then_sum (lo hi step : Nat) :
    (do
      let diff ← checkedDifference hi lo
      checkedByteSum diff step) =
    (do
      let diff ← CoreScalar.sub hi lo
      CoreScalar.add 256 diff step) := by
  simp only [checked_difference_agrees, checked_byte_sum_agrees]

/- Byte products never require binary64 rounding. The division model uses
   the remainder first, so the final quotient is always an integer. The JS
   zero-dividend case that retains the sign of zero has separate ABI tests. -/
def checkedByteProduct (a b : Nat) : CoreScalar.Outcome :=
  if a * b > 255 then .error .overflow else .ok (a * b)

theorem checked_byte_product_agrees (a b : Nat) :
    checkedByteProduct a b = CoreScalar.mul 256 a b := by
  unfold checkedByteProduct CoreScalar.mul CoreScalar.bounded
  split <;> split <;> first | rfl | omega

theorem byte_product_exact {a b : Nat} (ha : a < 256) (hb : b < 256) :
    a * b ≤ 65025 ∧ a * b ≤ safeMaximum := by
  have h : a * b ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  unfold safeMaximum
  omega

def exactQuotient (a b : Nat) : CoreScalar.Outcome :=
  if b = 0 then .error .divisionByZero
  else if a = 0 then .ok a else .ok ((a - a % b) / b)

theorem exact_quotient_agrees (a b : Nat) :
    exactQuotient a b = CoreScalar.divide a b := by
  unfold exactQuotient CoreScalar.divide
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, hb]
  simp only [ha, hb, ite_false]
  exact congrArg Except.ok Nat.div_eq_sub_mod_div.symm

theorem byte_division_parts {a b : Nat} (ha : a < 256) (hb : b < 256) (h : b ≠ 0) :
    a - a % b = b * (a / b) ∧ a / b < 256 ∧ a % b < 256 := by
  have remainder := Nat.mod_lt a (Nat.pos_of_ne_zero h)
  have quotient := Nat.div_le_self a b
  have parts := Nat.mod_add_div a b
  omega

theorem zero_divisor_traps (a : Nat) :
    exactQuotient a 0 = .error .divisionByZero ∧
    CoreScalar.remainder a 0 = .error .divisionByZero := by
  exact ⟨rfl, rfl⟩

#print axioms checked_byte_product_agrees
#print axioms byte_product_exact
#print axioms exact_quotient_agrees
#print axioms byte_division_parts
#print axioms zero_divisor_traps
#print axioms checked_byte_sum_agrees
#print axioms checked_difference_agrees
#print axioms byte_intermediates_exact
#print axioms byte_difference_then_sum
#print axioms decode_encode
#print axioms encode_injective
#print axioms strict_equality_iff
#print axioms encoded_range
#print axioms canonical_reencode
#print axioms canonical_decode_injective
#print axioms canonical_number_exact
#print axioms bigint_bounds_before_small_conversion
#print axioms narrowing_exact_number
#print axioms narrowing_u8
#print axioms narrowing_u32
#print axioms widening_representation_identity
end CoreUnsignedValues
