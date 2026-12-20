/- `for` loops over `a..b` and `a..=b` (u32 and i32) in the default emitter.
   A range is a private JS object `{ start, end }` (plus `exhausted` for
   `a..=b`), and `next` is `$range_next` / `$range_inclusive_next`. Values are
   integers, modelled on Int, which covers both u32 and i32 Numbers. Rust's
   side follows core::iter::range: `Range::next` yields `start` and steps it
   while `start < end`; `RangeInclusive::next` also sets `exhausted` when it
   yields `end`. The helpers below are line-for-line models of the emitted
   JavaScript. This is an abstract model: it does not prove the emitter, the
   printer or a JavaScript engine. tools/ranges.mjs compares native Rust and
   the emitted JS. -/
namespace ScalarRanges

structure Range where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

structure RangeInclusive where
  start : Int
  stop : Int
  exhausted : Bool
  deriving DecidableEq, Repr

/-! ## Rust (core::iter::range) -/

def rustNext (r : Range) : Option Int × Range :=
  if r.start < r.stop then (some r.start, { r with start := r.start + 1 }) else (none, r)

def rustNextInclusive (r : RangeInclusive) : Option Int × RangeInclusive :=
  if r.exhausted ∨ ¬ r.start ≤ r.stop then (none, r)
  else if r.start < r.stop then (some r.start, { r with start := r.start + 1 })
  else (some r.start, { r with exhausted := true })

/-! ## JavaScript helpers -/

/-- `if (range.start >= range.end) return null; return { value: range.start++ };` -/
def jsNext (r : Range) : Option Int × Range :=
  if r.start ≥ r.stop then (none, r) else (some r.start, { r with start := r.start + 1 })

/-- `if (range.exhausted || range.start > range.end) return null;
    if (range.start < range.end) return { value: range.start++ };
    range.exhausted = true; return { value: range.start };` -/
def jsNextInclusive (r : RangeInclusive) : Option Int × RangeInclusive :=
  if r.exhausted || decide (r.start > r.stop) then (none, r)
  else if r.start < r.stop then (some r.start, { r with start := r.start + 1 })
  else (some r.start, { r with exhausted := true })

theorem next_agrees (r : Range) : jsNext r = rustNext r := by
  unfold jsNext rustNext
  by_cases h : r.start < r.stop
  · have : ¬ r.start ≥ r.stop := by omega
    simp [h, this]
  · have : r.start ≥ r.stop := by omega
    simp [h, this]

theorem next_inclusive_agrees (r : RangeInclusive) : jsNextInclusive r = rustNextInclusive r := by
  unfold jsNextInclusive rustNextInclusive
  cases r.exhausted <;> by_cases h : r.start ≤ r.stop <;> simp_all <;> omega

/-! ## A whole loop yields exactly the range's elements -/

/-- Drain an iterator with at most `fuel` calls to `next`. -/
def drain (next : α → Option Int × α) : Nat → α → List Int
  | 0, _ => []
  | fuel + 1, r =>
    match next r with
    | (some v, r') => v :: drain next fuel r'
    | (none, _) => []

/-- Every value a `next` call yields lies in `[start, end)`, so `start++`
    stays inside u32 or i32 when both bounds do. -/
theorem next_in_bounds {r : Range} {v : Int} {r' : Range} (h : jsNext r = (some v, r')) :
    r.start ≤ v ∧ v < r.stop ∧ r'.start ≤ r.stop := by
  unfold jsNext at h
  split at h
  · cases h
  · cases h; constructor <;> simp <;> omega

/-- `count` consecutive integers from `a`. -/
def ints : Nat → Int → List Int
  | 0, _ => []
  | count + 1, a => a :: ints count (a + 1)

/-- `for i in a..b` runs its body for `a, a + 1, …, b - 1` and then stops. -/
theorem drain_range (fuel : Nat) (a b : Int) (h : (b - a).toNat ≤ fuel) :
    drain jsNext fuel ⟨a, b⟩ = ints (b - a).toNat a := by
  induction fuel generalizing a with
  | zero =>
    have hz : (b - a).toNat = 0 := by omega
    rw [hz]; rfl
  | succ fuel ih =>
    simp only [drain, jsNext]
    by_cases hab : a ≥ b
    · have hz : (b - a).toNat = 0 := by omega
      simp only [hab, ite_true, hz, ints]
    · have hn : (b - a).toNat = (b - (a + 1)).toNat + 1 := by omega
      simp only [hab, ite_false, hn, ints]
      rw [ih (a + 1) (by omega)]

/-- `for i in a..=b` runs its body for `a, …, b` (none when `a > b`), and the
    exhausted flag stops it even when `b` is the type's maximum. -/
theorem drain_inclusive (fuel : Nat) (a b : Int) (h : (b - a).toNat + 1 ≤ fuel) :
    drain jsNextInclusive fuel ⟨a, b, false⟩ = ints (b - a + 1).toNat a := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    simp only [drain, jsNextInclusive]
    by_cases hab : a > b
    · have hz : (b - a + 1).toNat = 0 := by omega
      simp only [Bool.false_or, hab, decide_true, ite_true, hz, ints]
    · by_cases hlt : a < b
      · have hn : (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 := by omega
        simp only [Bool.false_or, hab, decide_false, hlt, ite_true, Bool.false_eq_true, ite_false, hn, ints]
        rw [ih (a + 1) (by omega)]
      · have h1 : (b - a + 1).toNat = 1 := by omega
        simp only [Bool.false_or, hab, decide_false, hlt, Bool.false_eq_true, ite_false, h1, ints]
        cases fuel with
        | zero => rfl
        | succ fuel => simp [drain, jsNextInclusive]

#print axioms next_agrees
#print axioms next_inclusive_agrees
#print axioms next_in_bounds
#print axioms drain_range
#print axioms drain_inclusive
end ScalarRanges
