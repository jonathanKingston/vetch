/- Iterator adapters a `for` loop drives in the default emitter: `.rev()` of
   `a..b` / `a..=b`, `(a..b).step_by(n)`, `slice::Iter` over scalars and
   `.enumerate()`. Each is a private JS object; the helpers below are
   line-for-line models of the emitted JavaScript (`$range_next_back`,
   `$range_inclusive_next_back`, `$step_by_next`, `$slice_next`,
   `$enumerate_next` on its non-overflowing path). Values are integers, modelled on Int, which covers u32,
   i32 and the emitter's 32-bit usize. Rust's side follows core: `next_back` on
   ranges (core::iter::range), `StepBy` yielding `a, a + n, a + 2n, …` below
   `b`, and slice/enumerate yielding the items in order with their index.
   This is an abstract model: it does not prove the emitter, the printer or a
   JavaScript engine. tools/iterators.mjs compares native Rust and the emitted
   JS. -/
namespace ScalarIterators

structure Range where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

structure RangeInclusive where
  start : Int
  stop : Int
  exhausted : Bool
  deriving DecidableEq, Repr

/-- Drain an iterator with at most `fuel` calls to `next`. -/
def drain (next : α → Option β × α) : Nat → α → List β
  | 0, _ => []
  | fuel + 1, r =>
    match next r with
    | (some v, r') => v :: drain next fuel r'
    | (none, _) => []

/-! ## `.rev()` -/

/-- core::iter::range `Range::next_back`. -/
def rustNextBack (r : Range) : Option Int × Range :=
  if r.start < r.stop then (some (r.stop - 1), { r with stop := r.stop - 1 }) else (none, r)

/-- `if (range.start >= range.end) return null; return { value: --range.end };` -/
def jsNextBack (r : Range) : Option Int × Range :=
  if r.start ≥ r.stop then (none, r) else (some (r.stop - 1), { r with stop := r.stop - 1 })

theorem next_back_agrees (r : Range) : jsNextBack r = rustNextBack r := by
  unfold jsNextBack rustNextBack
  by_cases h : r.start < r.stop
  · have : ¬ r.start ≥ r.stop := by omega
    simp [h, this]
  · have : r.start ≥ r.stop := by omega
    simp [h, this]

/-- core::iter::range `RangeInclusive::next_back`. -/
def rustNextBackInclusive (r : RangeInclusive) : Option Int × RangeInclusive :=
  if r.exhausted ∨ ¬ r.start ≤ r.stop then (none, r)
  else if r.start < r.stop then (some r.stop, { r with stop := r.stop - 1 })
  else (some r.stop, { r with exhausted := true })

/-- `if (range.exhausted || range.start > range.end) return null;
    if (range.start < range.end) return { value: range.end-- };
    range.exhausted = true; return { value: range.end };` -/
def jsNextBackInclusive (r : RangeInclusive) : Option Int × RangeInclusive :=
  if r.exhausted || decide (r.start > r.stop) then (none, r)
  else if r.start < r.stop then (some r.stop, { r with stop := r.stop - 1 })
  else (some r.stop, { r with exhausted := true })

theorem next_back_inclusive_agrees (r : RangeInclusive) :
    jsNextBackInclusive r = rustNextBackInclusive r := by
  unfold jsNextBackInclusive rustNextBackInclusive
  cases r.exhausted <;> by_cases h : r.start ≤ r.stop <;> simp_all <;> omega

/-- Every value `next_back` yields lies in `[start, end)` and `end` stays at or
    above `start`, so `--end` never leaves the element type. -/
theorem next_back_in_bounds {r : Range} {v : Int} {r' : Range} (h : jsNextBack r = (some v, r')) :
    r.start ≤ v ∧ v < r.stop ∧ r.start ≤ r'.stop := by
  unfold jsNextBack at h
  split at h
  · cases h
  · cases h
    refine ⟨by omega, by omega, ?_⟩
    show r.start ≤ r.stop - 1
    omega

/-- `count` consecutive integers counting down from `b`. -/
def downFrom : Nat → Int → List Int
  | 0, _ => []
  | count + 1, b => b :: downFrom count (b - 1)

/-- `for i in (a..b).rev()` runs its body for `b - 1, …, a` and then stops. -/
theorem drain_rev (fuel : Nat) (a b : Int) (h : (b - a).toNat ≤ fuel) :
    drain jsNextBack fuel ⟨a, b⟩ = downFrom (b - a).toNat (b - 1) := by
  induction fuel generalizing b with
  | zero =>
    have hz : (b - a).toNat = 0 := by omega
    rw [hz]; rfl
  | succ fuel ih =>
    simp only [drain, jsNextBack]
    by_cases hab : a ≥ b
    · have hz : (b - a).toNat = 0 := by omega
      simp only [hab, ite_true, hz, downFrom]
    · have hn : (b - a).toNat = (b - 1 - a).toNat + 1 := by omega
      simp only [hab, ite_false, hn, downFrom]
      rw [ih (b - 1) (by omega)]

/-! ## `.step_by(n)` -/

/-- The values `StepBy` yields from `a..b` with step `n > 0`. -/
def stepped : Nat → Int → Int → Int → List Int
  | 0, _, _, _ => []
  | fuel + 1, a, b, n => if a < b then a :: stepped fuel (a + n) b n else []

structure Stepped where
  start : Int
  stop : Int
  step : Int
  deriving DecidableEq, Repr

/-- `if (range.start >= range.end) return null; const value = range.start;
    range.start = range.end - value > range.step ? value + range.step : range.end;
    return { value };` -/
def jsStepNext (r : Stepped) : Option Int × Stepped :=
  if r.start ≥ r.stop then (none, r)
  else (some r.start,
    { r with start := if r.stop - r.start > r.step then r.start + r.step else r.stop })

/-- `start + step` is only computed when it stays below `end`, so it never
    leaves the element type. -/
theorem step_next_in_bounds {r : Stepped} {v : Int} {r' : Stepped}
    (h : jsStepNext r = (some v, r')) : r.start ≤ v ∧ v < r.stop ∧ r'.start ≤ r.stop := by
  unfold jsStepNext at h
  split at h
  · cases h
  · cases h
    refine ⟨Int.le_refl _, by omega, ?_⟩
    show (if r.stop - r.start > r.step then r.start + r.step else r.stop) ≤ r.stop
    split <;> omega

/-- `for i in (a..b).step_by(n)` runs its body for `a, a + n, …` while below
    `b` (`$step_by` has already panicked on `n = 0`). Clamping `start` to `end`
    ends the loop exactly where the unbounded sum would. -/
theorem drain_step_by (fuel : Nat) (a b n : Int) :
    drain jsStepNext fuel ⟨a, b, n⟩ = stepped fuel a b n := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    simp only [drain, jsStepNext, stepped]
    by_cases hab : a ≥ b
    · have : ¬ a < b := by omega
      simp only [hab, ite_true, this, ite_false]
    · have hlt : a < b := by omega
      simp only [hab, ite_false, hlt, ite_true]
      by_cases hs : b - a > n
      · simp only [hs, ite_true]
        rw [ih (a + n)]
      · simp only [hs, ite_false]
        congr 1
        cases fuel with
        | zero => rfl
        | succ fuel =>
          have : ¬ a + n < b := by omega
          simp [drain, jsStepNext, stepped, this]

/-! ## `slice::Iter` and `.enumerate()` -/

structure SliceIter where
  array : List Int
  index : Nat
  deriving DecidableEq, Repr

/-- `if (iter.index >= iter.array.length) return null;
    return { value: iter.array[iter.index++] };` -/
def jsSliceNext (it : SliceIter) : Option Int × SliceIter :=
  if h : it.index < it.array.length then (some (it.array[it.index]'h), { it with index := it.index + 1 })
  else (none, it)

/-- `for x in &items` runs its body once per element, in order. -/
theorem drain_slice (items : List Int) (i fuel : Nat) (h : items.length - i ≤ fuel) :
    drain jsSliceNext fuel ⟨items, i⟩ = items.drop i := by
  induction fuel generalizing i with
  | zero =>
    have : items.length ≤ i := by omega
    simp [drain, List.drop_eq_nil_of_le this]
  | succ fuel ih =>
    simp only [drain, jsSliceNext]
    by_cases hi : i < items.length
    · simp only [hi, dite_true]
      rw [ih (i + 1) (by omega), List.drop_eq_getElem_cons hi]
    · have : items.length ≤ i := by omega
      simp [hi, List.drop_eq_nil_of_le this]

structure Enumerate (α : Type) where
  inner : α
  count : Nat

/-- Model the non-overflowing path of `$enumerate_next`. The emitter
    additionally traps if an item is present at the 32-bit count limit.
    That boundary is tested against the emitted helper in Node. -/
def jsEnumerateNext (next : α → Option Int × α) (e : Enumerate α) :
    Option (Nat × Int) × Enumerate α :=
  match next e.inner with
  | (some v, inner) => (some (e.count, v), ⟨inner, e.count + 1⟩)
  | (none, inner) => (none, ⟨inner, e.count⟩)

/-- `.enumerate()` pairs the inner iterator's items with their positions. -/
theorem drain_enumerate (next : α → Option Int × α) (fuel : Nat) (it : α) (c : Nat) :
    drain (jsEnumerateNext next) fuel ⟨it, c⟩
      = ((drain next fuel it).zipIdx c).map (fun p => (p.2, p.1)) := by
  induction fuel generalizing it c with
  | zero => rfl
  | succ fuel ih =>
    simp only [drain, jsEnumerateNext]
    cases hn : next it with
    | mk o it' =>
      cases o with
      | none => rfl
      | some v =>
        simp only [List.zipIdx_cons, List.map_cons]
        rw [ih it' (c + 1)]

#print axioms next_back_agrees
#print axioms next_back_inclusive_agrees
#print axioms next_back_in_bounds
#print axioms drain_rev
#print axioms step_next_in_bounds
#print axioms drain_step_by
#print axioms drain_slice
#print axioms drain_enumerate
end ScalarIterators
