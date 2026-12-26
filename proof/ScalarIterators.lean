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

/-! ## Checked byte folds and filtered counts

This is a model of the shared Core loop for a stable byte slice and a pure
predicate. Its trace records each read, including the byte whose addition
traps. The two moduli describe the accumulator and the target `usize`.
The proof starts after recognition of the iterator, closure and checked
operations. It does not validate LLBC, a library implementation of `fold`,
the printed JavaScript or a host runtime. -/
namespace ByteCount

abbrev Byte := BitVec 8

/-- Test, read, add a zero or one, then advance the cursor. On exit the
accumulator is cast to usize. An error reports the index of the first trap. -/
def run (count size : Nat) (keep : Byte → Bool) (xs : List Byte) (i total : Nat) :
    List (Byte × Nat) × Except Nat Nat :=
  if hi : i < xs.length then
    let x := xs[i]
    let n := total + if keep x then 1 else 0
    let rest := if n < count ∧ i + 1 < size then run count size keep xs (i + 1) n
                else ([], .error i)
    ((x, i) :: rest.1, rest.2)
  else ([], .ok (total % size))
termination_by xs.length - i

variable {count size i total : Nat} {keep : Byte → Bool} {xs : List Byte}

/-- Every fitting prefix is consumed in order, one read and one index
increment per byte, with an accumulator increment only on matches. -/
theorem consume_prefix (hs : xs.length < size) (ys tail : List Byte) (split : xs.drop i = ys ++ tail)
    (fits : total + (ys.filter keep).length < count) :
    let rest := run count size keep xs (i + ys.length) (total + (ys.filter keep).length)
    run count size keep xs i total = (ys.zipIdx i ++ rest.1, rest.2) := by
  induction ys generalizing i total with
  | nil => simp
  | cons x ys ih =>
    have hi : i < xs.length := by
      have := congrArg List.length split
      simp at this
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons_append] at split
    obtain ⟨rfl, rest⟩ := List.cons.inj split
    have hit : ((xs[i] :: ys).filter keep).length =
        (if keep xs[i] then 1 else 0) + (ys.filter keep).length := by
      cases h : keep xs[i] <;> simp [h, Nat.add_comm]
    rw [hit, ← Nat.add_assoc] at fits
    specialize ih (i := i + 1) (total := total + if keep xs[i] then 1 else 0) rest fits
    have hnext : (total + if keep xs[i] then 1 else 0) < count ∧ i + 1 < size := by omega
    dsimp only
    rw [run, dite_eq_left hi]
    simp only [hnext, and_self, ite_true, ih, hit, List.zipIdx_cons, List.length_cons, List.cons_append,
      Nat.add_assoc, Nat.add_comm 1]

theorem success (hs : xs.length < size) (width : count ≤ size)
    (fits : total + ((xs.drop i).filter keep).length < count) :
    run count size keep xs i total =
      ((xs.drop i).zipIdx i, .ok (total + ((xs.drop i).filter keep).length)) := by
  rw [consume_prefix hs (xs.drop i) [] (by simp) fits]
  have endIndex : ¬ i + (xs.drop i).length < xs.length := by simp; omega
  rw [run, dite_eq_right endIndex, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fits width)]
  simp

/-- Exactly the first match after filling the accumulator traps, before the
next cursor advance. No later byte is read. -/
theorem first_trap (hs : xs.length < size) (ys : List Byte) (b : Byte) (tail : List Byte)
    (split : xs.drop i = ys ++ b :: tail) (matchByte : keep b = true)
    (full : total + (ys.filter keep).length + 1 = count) :
    run count size keep xs i total = ((ys ++ [b]).zipIdx i, .error (i + ys.length)) := by
  have rest : xs.drop (i + ys.length) = b :: tail := by
    rw [← List.drop_drop, split]
    simp
  have hi : i + ys.length < xs.length := by
    have := congrArg List.length rest
    simp at this
    omega
  have eq : xs[i + ys.length] = b := by
    rw [List.drop_eq_getElem_cons hi] at rest
    exact (List.cons.inj rest).1
  rw [consume_prefix (keep := keep) hs ys _ split (by omega), run, dite_eq_left hi]
  simp [eq, matchByte, full, List.zipIdx_append]

private theorem split_match (keep : Byte → Bool) (zs : List Byte) (n : Nat)
    (h : n < (zs.filter keep).length) :
    ∃ ys b tail, zs = ys ++ b :: tail ∧ keep b = true ∧ (ys.filter keep).length = n := by
  induction zs generalizing n with
  | nil => simp at h
  | cons x zs ih =>
    by_cases hx : keep x = true
    · simp [hx] at h
      cases n with
      | zero => exact ⟨[], x, zs, rfl, hx, rfl⟩
      | succ n =>
        obtain ⟨ys, b, tail, rfl, hb, hn⟩ := ih n (by omega)
        exact ⟨x :: ys, b, tail, rfl, hb, by simp [hx, hn]⟩
    · simp [hx] at h
      obtain ⟨ys, b, tail, rfl, hb, hn⟩ := ih n h
      exact ⟨x :: ys, b, tail, rfl, hb, by simp [hx, hn]⟩

/-- If the mathematical answer overflows from a legal start, the checked
loop reads through the first excess match and stops at that exact index. -/
theorem overflow (hs : xs.length < size) (start : total < count)
    (over : count ≤ total + ((xs.drop i).filter keep).length) :
    ∃ ys b tail, xs.drop i = ys ++ b :: tail ∧ keep b = true ∧
      total + (ys.filter keep).length + 1 = count ∧
      run count size keep xs i total = ((ys ++ [b]).zipIdx i, .error (i + ys.length)) := by
  obtain ⟨ys, b, tail, split, hb, hn⟩ := split_match keep (xs.drop i) (count - total - 1) (by omega)
  exact ⟨ys, b, tail, split, hb, by omega, first_trap hs ys b tail split hb (by omega)⟩

/-- Both zero-based folds (`u32` or `usize`) and filter/count are safe
on slices of length at most `u32::MAX`, including every suffix. -/
theorem from_zero (hs : xs.length < 2^32) (hw : 2^32 ≤ count) (width : count ≤ size) :
    run count size keep xs i 0 = ((xs.drop i).zipIdx i, .ok ((xs.drop i).filter keep).length) := by
  have h := List.length_filter_le keep (xs.drop i)
  rw [List.length_drop] at h
  simpa using success (xs := xs) (i := i) (total := 0) (keep := keep) (by omega) width (by omega)

/-- The short-input branch of bytecount 0.6.9 on wasm32 and the default
x86_64 target. The 32-byte test has no active body on either target. Only
wasm32 dispatches at 16 bytes. Leave both SIMD and word loads unmodeled. -/
def countFallback (wasm : Bool) (xs : List Byte) (needle : Byte) :
    Option (List (Byte × Nat) × Except Nat Nat) :=
  let size := if wasm then 2^32 else 2^64
  if wasm ∧ 16 ≤ xs.length then none
  else if (if wasm then 4 else 8) ≤ xs.length then none
  else some (run size size (· == needle) xs 0 0)

/-- Precisely the inputs for which the dispatcher reaches the safe fold.
The modeled result includes every read, in order, and the exact count. -/
theorem count_fallback_iff (wasm : Bool) (xs : List Byte) (needle : Byte) :
    countFallback wasm xs needle = some (xs.zipIdx 0, .ok (xs.count needle)) ↔
      xs.length < (if wasm then 4 else 8) := by
  have width : 2^32 ≤ (if wasm then 2^32 else 2^64 : Nat) := by split <;> decide
  by_cases small : xs.length < (if wasm then 4 else 8)
  · have short : xs.length < 16 := by split at small <;> omega
    have fits : xs.length < 2^32 := by omega
    simp [countFallback, Nat.not_le.mpr short, Nat.not_le.mpr small, small,
      from_zero fits width (Nat.le_refl _), List.count_eq_length_filter]
  · simp [countFallback, Nat.le_of_not_gt small, small]

/-- Cast to u32, perform the checked Word32 shift, then truncate back to u8. -/
def shifted (left : Bool) (b : Byte) (n : Nat) : Option Byte :=
  let wide := b.setWidth 32
  if n < 32 then some ((if left then wide <<< n else wide >>> n).setWidth 8) else none

/-- Rust checks the shift amount against the original byte width. -/
def byteShift (left : Bool) (b : Byte) (n : Nat) : Option Byte :=
  if n < 8 then some (if left then b <<< n else b >>> n) else none

theorem shift_agrees (left : Bool) (b : Byte) {n : Nat} (hn : n < 8) :
    shifted left b n = byteShift left b n := by
  have small := b.isLt
  have hw : b.toNat < 2^32 := by omega
  simp only [byteShift, hn, shifted, show n < 32 by omega, ite_true, Option.some.injEq, ← BitVec.toNat_inj]
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hw]
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) small)
  · exact Nat.mod_mod_of_dvd _ (by decide)

/-- bytecount 0.6.9 counts bytes whose top bits are not 10. This holds even
on invalid UTF-8 and makes no claim that such input represents text. -/
theorem naive_num_chars (hs : xs.length < 2^32) (target : size = 2^32 ∨ size = 2^64) :
    run size size (fun b => shifted false b 6 != some 2) xs 0 0 =
      (xs.zipIdx 0, .ok (xs.filter fun b : Byte => (b >>> (6 : Nat)) != 2).length) := by
  rw [from_zero hs (by omega) (by omega)]
  simp [shift_agrees false _ (by decide : 6 < 8), byteShift]
  rfl

-- Distinguish left-shift truncation from a comparison on the wide result.
example : shifted true 0x81 1 = some 2 := by decide +kernel
example : (shifted true 0x81 1).map BitVec.toNat ≠ some (0x81 <<< 1) := by decide +kernel
example : shifted false 0x80 6 = some 2 := by decide +kernel
-- Eight is a legal Word32 shift, but would trap on a Rust byte.
example : shifted true 1 8 ≠ byteShift true 1 8 := by decide +kernel

-- One nonmatch at the maximum still succeeds. The next match must trap
-- there, before the later match or a wrapping addition could be observed.
example : run (2^32) (2^64) (· == 7) [6, 7, 7] 0 (2^32 - 1) =
    ([(6, 0), (7, 1)], .error 1) := by simp [run]
example : run (2^32) (2^32) (· == 7) [7, 6] 1 (2^32 - 1) =
    ([(6, 1)], .ok (2^32 - 1)) := by simp [run]
example : run (2^64) (2^64) (· == 7) [7, 7, 9] 0 (2^64 - 2) =
    ([(7, 0), (7, 1)], .error 1) := by simp [run]
example : (run (2^64) (2^64) (fun b => shifted false b 6 != some 2)
    [0x7f, 0x80, 0xbf, 0xc0] 0 0).2 = .ok 2 := by simp [run, shifted]

#print axioms consume_prefix
#print axioms success
#print axioms first_trap
#print axioms overflow
#print axioms from_zero
#print axioms count_fallback_iff
#print axioms shift_agrees
#print axioms naive_num_chars

end ByteCount

/-! ## First matching byte

This model starts with an immutable byte slice and a pure predicate. The
trace records the byte and index of each read. A successful comparison
returns before the checked increment. The model does not check the LLBC
translation, the printed JavaScript, a host object or an Aeneas extraction. -/
namespace BytePosition

open ByteCount (Byte)

/-- `size` is the modulus of the target usize. An error names the index
whose increment would overflow. -/
def run (size : Nat) (test : Byte → Bool) (xs : List Byte) (i : Nat) :
    List (Byte × Nat) × Except Nat (Option Nat) :=
  if hi : i < xs.length then
    let x := xs[i]
    if test x then ([(x, i)], .ok (some i))
    else if i + 1 < size then
      let rest := run size test xs (i + 1)
      ((x, i) :: rest.1, rest.2)
    else ([(x, i)], .error i)
  else ([], .ok none)
termination_by xs.length - i

variable {size i : Nat} {test : Byte → Bool} {xs : List Byte}

theorem empty (size : Nat) (test : Byte → Bool) :
    run size test [] 0 = ([], .ok none) := by
  simp [run]

/-- On a hit the advance check is unreachable, even at the maximum index. -/
theorem hit_before_advance (hi : i < xs.length) (hit : test xs[i] = true) :
    run size test xs i = ([(xs[i], i)], .ok (some i)) := by
  rw [run, dite_eq_left hi]
  simp [hit]

/-- The suffix specification uses Lean's independent optional index.
`findIdx` returns the length on a miss, so `take` then includes all bytes. -/
private theorem suffix (hs : xs.length < size) (ys : List Byte) (split : xs.drop i = ys) :
    run size test xs i =
      ((ys.take (ys.findIdx test + 1)).zipIdx i, .ok ((ys.findIdx? test).map (i + ·))) := by
  induction ys generalizing i with
  | nil =>
    have stop : ¬ i < xs.length := by
      have := congrArg List.length split
      simp at this
      omega
    simp [run, stop]
  | cons x ys ih =>
    have hi : i < xs.length := by
      have := congrArg List.length split
      simp at this
      omega
    rw [List.drop_eq_getElem_cons hi] at split
    obtain ⟨rfl, rest⟩ := List.cons.inj split
    cases hit : test xs[i] with
    | true =>
      rw [hit_before_advance hi hit]
      simp [hit, List.findIdx_cons, List.findIdx?_cons]
    | false =>
      rw [run, dite_eq_left hi]
      have next : i + 1 < size := by omega
      specialize ih (i := i + 1) rest
      cases find : ys.findIdx? test <;>
        simp [hit, next, ih, List.findIdx_cons, List.findIdx?_cons, find,
          Nat.add_assoc, Nat.add_comm 1]

/-- For a u32-bounded length every attempted increment fits any target
with at least 32 bits. The return value and the full trace are determined. -/
theorem from_zero (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    run size test xs 0 =
      ((xs.take (xs.findIdx test + 1)).zipIdx 0, .ok (xs.findIdx? test)) := by
  simpa using suffix (test := test) (i := 0) (Nat.lt_of_lt_of_le hs hw) xs (by simp)

theorem widen (hs : xs.length < 2^32) :
    run (2^32) test xs 0 = run (2^64) test xs 0 := by
  rw [from_zero hs (by decide), from_zero hs (by decide)]

/-- A returned index is exactly the least in-bounds index passing the test. -/
theorem first_match (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    (run size test xs 0).2 = .ok (some i) ↔
      ∃ hi : i < xs.length, test xs[i] = true ∧
        ∀ j (hj : j < i), test (xs[j]'(Nat.lt_trans hj hi)) = false := by
  rw [from_zero hs hw]
  simp only [Except.ok.injEq, List.findIdx?_eq_some_iff_getElem, Bool.not_eq_true]

/-- Read through the first hit exactly once, with no later byte in the trace. -/
theorem early_exit (hs : xs.length < 2^32) (hw : 2^32 ≤ size)
    (hit : (run size test xs 0).2 = .ok (some i)) :
    (run size test xs 0).1 = (xs.take (i + 1)).zipIdx 0 := by
  rw [from_zero hs hw] at hit ⊢
  have found : xs.findIdx? test = some i := Except.ok.inj hit
  rw [(List.findIdx?_eq_some_iff_findIdx_eq.mp found).2]

theorem no_match (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    run size test xs 0 = (xs.zipIdx 0, .ok none) ↔ ∀ x ∈ xs, test x = false := by
  rw [from_zero hs hw]
  constructor
  · intro miss
    exact List.findIdx?_eq_none_iff.mp (Except.ok.inj (congrArg Prod.snd miss))
  · intro miss
    rw [List.findIdx_eq_length_of_false miss, List.take_of_length_le (Nat.le_succ _),
      List.findIdx?_eq_none_iff.mpr miss]

-- A reduced modulus exposes the order of comparison and checked advance.
example : run 2 (· == 7) [5, 7, 7] 0 =
    ([(5, 0), (7, 1)], .ok (some 1)) := by simp [run]
example : run 2 (· == 7) [5, 6, 7] 0 =
    ([(5, 0), (6, 1)], .error 1) := by simp [run]
example : run (2^64) (· != 7) [7, 7, 8, 9] 0 =
    ([(7, 0), (7, 1), (8, 2)], .ok (some 2)) := by simp [run]

#print axioms empty
#print axioms hit_before_advance
#print axioms from_zero
#print axioms widen
#print axioms first_match
#print axioms early_exit
#print axioms no_match

end BytePosition

/- The borrowed and copied byte predicates use the same shared loop. With
stable input, a copied byte has the value observed at its single read.
`every` selects all (true) or any (false). The decisive byte is the first
whose predicate differs from the empty result. This models the loop after
dispatch and callback validation, without certifying a library or engine. -/
namespace ByteDecision

open ByteCount (Byte)

def run (size : Nat) (every : Bool) (test : Byte → Bool) (xs : List Byte) (i : Nat) :
    List (Byte × Nat) × Except Nat Bool :=
  let found := BytePosition.run size (fun b => test b != every) xs i
  (found.1, found.2.map fun index => if index.isSome then !every else every)

variable {size i : Nat} {every : Bool} {test : Byte → Bool} {xs : List Byte}

/-- A decisive read returns its predicate before a possibly failing increment. -/
theorem step (hi : i < xs.length) :
    run size every test xs i =
      if test xs[i] != every then ([(xs[i], i)], .ok (test xs[i]))
      else if i + 1 < size then
        let rest := run size every test xs (i + 1)
        ((xs[i], i) :: rest.1, rest.2)
      else ([(xs[i], i)], .error i) := by
  unfold run
  rw [BytePosition.run, dite_eq_left hi]
  cases every <;> cases h : test xs[i] <;> by_cases h' : i + 1 < size <;>
    simp [h, h', Except.map]

private theorem answer (every : Bool) (test : Byte → Bool) (xs : List Byte) :
    (if (xs.findIdx? fun b => test b != every).isSome then !every else every) =
      if every then xs.all test else xs.any test := by
  induction xs with
  | nil => cases every <;> rfl
  | cons x xs ih =>
    cases every <;> cases h : test x <;> simp [List.findIdx?_cons, h] at * <;> exact ih

/-- The trace includes the first decisive byte, or the entire slice if
there is none. Every advance fits both checked target widths. -/
theorem from_zero (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    run size every test xs 0 =
      ((xs.take (xs.findIdx (fun b => test b != every) + 1)).zipIdx 0,
       .ok (if every then xs.all test else xs.any test)) := by
  unfold run
  rw [BytePosition.from_zero hs hw]
  simp only [Except.map, answer]

example : run 2 false (· == 7) [5, 7, 9] 0 =
    ([(5, 0), (7, 1)], .ok true) := by simp [run, BytePosition.run, Except.map]
example : run 2 true (· != 7) [5, 7, 9] 0 =
    ([(5, 0), (7, 1)], .ok false) := by simp [run, BytePosition.run, Except.map]

#print axioms step
#print axioms from_zero

end ByteDecision

/-! ## Last matching byte

This model of a fresh slice iterator decrements its exclusive end before
each read. It uses the same stable input and pure test as BytePosition.
It does not cover source extraction, code generation or host accesses. -/
namespace ByteRPosition

open ByteCount (Byte)

/-- A positive cursor must fit the target usize and point just past an
available byte. Reject invalid cursors explicitly. Zero never decrements. -/
def run (size : Nat) (test : Byte → Bool) (xs : List Byte) :
    Nat → List (Byte × Nat) × Except Nat (Option Nat)
  | 0 => ([], .ok none)
  | i + 1 =>
    if h : i + 1 < size ∧ i < xs.length then
      let x := xs[i]'h.2
      if test x then ([(x, i)], .ok (some i))
      else
        let rest := run size test xs i
        ((x, i) :: rest.1, rest.2)
    else ([], .error (i + 1))

variable {size k i : Nat} {test : Byte → Bool} {xs : List Byte}

theorem empty (size : Nat) (test : Byte → Bool) :
    run size test [] 0 = ([], .ok none) := by rfl

/-- After shrinking to the first k bytes, the next hit's offset j in
the reversed prefix denotes the original slice index k - 1 - j. -/
theorem scan_prefix (hk : k ≤ xs.length) (hd : k < size) :
    run size test xs k =
      ((xs.take k).zipIdx.reverse.take ((xs.take k).reverse.findIdx test + 1),
        .ok (((xs.take k).reverse.findIdx? test).map (fun j => k - 1 - j))) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have hi : k < xs.length := by omega
    specialize ih (by omega) (by omega)
    rw [run, dite_eq_left ⟨hd, hi⟩, List.take_succ_eq_append_getElem hi,
      List.zipIdx_append, List.reverse_append, List.reverse_append]
    have len : (xs.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    cases hit : test xs[k] with
    | true =>
      simp [hit, len, List.findIdx_cons, List.findIdx?_cons]
    | false =>
      cases found : (xs.take k).reverse.findIdx? test <;>
        simp [hit, len, List.findIdx_cons, List.findIdx?_cons, ih, found]
      omega

theorem from_end (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    run size test xs xs.length =
      (xs.zipIdx.reverse.take (xs.reverse.findIdx test + 1),
        .ok ((xs.reverse.findIdx? test).map (fun j => xs.length - 1 - j))) := by
  simpa using scan_prefix (test := test) (xs := xs) (Nat.le_refl _) (Nat.lt_of_lt_of_le hs hw)

theorem widen (hs : xs.length < 2^32) :
    run (2^32) test xs xs.length = run (2^64) test xs xs.length := by
  rw [from_end hs (by decide), from_end hs (by decide)]

/-- A result is exactly the greatest in-bounds index that passes. -/
theorem last_match (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    (run size test xs xs.length).2 = .ok (some i) ↔
      ∃ hi : i < xs.length, test xs[i] = true ∧
        ∀ j, i < j → ∀ hj : j < xs.length, test xs[j] = false := by
  rw [from_end hs hw]
  simp only [Except.ok.injEq, Option.map_eq_some_iff, List.findIdx?_eq_some_iff_getElem,
    List.getElem_reverse, Bool.not_eq_true]
  constructor
  · rintro ⟨j, ⟨hj, hit, later⟩, rfl⟩
    rw [List.length_reverse] at hj
    refine ⟨by omega, hit, fun m hm hl => ?_⟩
    have eq := later (xs.length - 1 - m) (by omega)
    simpa only [show xs.length - 1 - (xs.length - 1 - m) = m by omega] using eq
  · rintro ⟨hi, hit, later⟩
    have eq : xs.length - 1 - (xs.length - 1 - i) = i := by omega
    refine ⟨xs.length - 1 - i, ⟨by rw [List.length_reverse]; omega, ?_, ?_⟩, eq⟩
    · simpa only [eq] using hit
    · intro m hm
      apply later
      omega

theorem early_exit (hs : xs.length < 2^32) (hw : 2^32 ≤ size)
    (hit : (run size test xs xs.length).2 = .ok (some i)) :
    (run size test xs xs.length).1 = xs.zipIdx.reverse.take (xs.length - i) := by
  rw [from_end hs hw] at hit ⊢
  obtain ⟨j, found, rfl⟩ := Option.map_eq_some_iff.mp (Except.ok.inj hit)
  obtain ⟨hj, idx⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp found
  rw [List.length_reverse] at hj
  simp only [idx, show xs.length - (xs.length - 1 - j) = j + 1 by omega]

theorem no_match (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    run size test xs xs.length = (xs.zipIdx.reverse, .ok none) ↔ ∀ x ∈ xs, test x = false := by
  rw [from_end hs hw]
  constructor
  · intro miss
    have none := Except.ok.inj (congrArg Prod.snd miss)
    simpa [List.findIdx?_eq_none_iff] using none
  · intro miss
    have rev : ∀ x ∈ xs.reverse, test x = false := by simpa using miss
    rw [List.findIdx_eq_length_of_false rev, List.findIdx?_eq_none_iff.mpr rev,
      List.take_of_length_le (by simp)]
    rfl

example : run 8 (· == 7) [7, 6, 7, 5] 4 = ([(5, 3), (7, 2)], .ok (some 2)) := by simp [run]
example : run 8 (· == 7) [7, 6, 7, 5] 2 = ([(6, 1), (7, 0)], .ok (some 0)) := by simp [run]
example : run 4 (· != 7) [5, 7, 7] 3 = ([(7, 2), (7, 1), (5, 0)], .ok (some 0)) := by simp [run]

#print axioms empty
#print axioms scan_prefix
#print axioms from_end
#print axioms widen
#print axioms last_match
#print axioms early_exit
#print axioms no_match

end ByteRPosition

namespace ByteScan

open ByteCount (Byte)

/-- The emitted comparison carries the same byte to the upper test
when the lower test fails to decide. -/
def outside (lo hi b : Byte) : Bool :=
  if b.toNat < lo.toNat then true else decide (hi.toNat < b.toNat)

def source (lo hi b : Byte) : Bool :=
  !(decide (lo.toNat ≤ b.toNat) && decide (b.toNat ≤ hi.toNat))

theorem outside_eq (lo hi : Byte) : outside lo hi = source lo hi := by
  funext b
  by_cases low : b.toNat < lo.toNat
  · simp [outside, source, low, Nat.not_le.mpr low]
  · simp [outside, source, low, Nat.le_of_not_gt low]
    by_cases high : hi.toNat < b.toNat
    · simp [high, Nat.not_le.mpr high]
    · simp [high, Nat.le_of_not_gt high]

/-- A text search runs on UTF-8 bytes. In particular a hit can point
inside a multibyte character. -/
def bytes (s : String) : List Byte := s.toUTF8.data.toList.map UInt8.toBitVec

theorem byte_length (s : String) : (bytes s).length = s.utf8ByteSize := by
  rw [bytes, List.length_map, Array.length_toList]
  rfl

variable {s : String} {size : Nat}

theorem forward (lo hi : Byte) (hs : s.utf8ByteSize < 2^32) (hw : 2^32 ≤ size) :
    BytePosition.run size (outside lo hi) (bytes s) 0 =
      (((bytes s).take ((bytes s).findIdx (source lo hi) + 1)).zipIdx 0,
        .ok ((bytes s).findIdx? (source lo hi))) := by
  rw [outside_eq, BytePosition.from_zero (by rwa [byte_length]) hw]

theorem backward (lo hi : Byte) (hs : s.utf8ByteSize < 2^32) (hw : 2^32 ≤ size) :
    ByteRPosition.run size (outside lo hi) (bytes s) (bytes s).length =
      ((bytes s).zipIdx.reverse.take ((bytes s).reverse.findIdx (source lo hi) + 1),
        .ok (((bytes s).reverse.findIdx? (source lo hi)).map
          (fun j => s.utf8ByteSize - 1 - j))) := by
  rw [outside_eq, ByteRPosition.from_end (by rwa [byte_length]) hw, byte_length]

/-- The first equality jumps directly to the hit block. The second
comparison receives the byte from that same read, at the same index. -/
def pair (x y b : Byte) : Bool :=
  if b.toNat = x.toNat then true else decide (b.toNat = y.toNat)

def eitherByte (x y b : Byte) : Bool := b == x || b == y

theorem pair_eq (x y : Byte) : pair x y = eitherByte x y := by
  funext b
  by_cases first : b = x
  · simp [pair, eitherByte, first]
  · apply Bool.eq_iff_iff.mpr
    simp [pair, eitherByte, BitVec.toNat_inj, first]

theorem pair_duplicate (x : Byte) : pair x x = (· == x) := by
  rw [pair_eq]
  funext b
  simp [eitherByte]

variable {xs : List Byte}

theorem pair_forward (x y : Byte) (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    BytePosition.run size (pair x y) xs 0 =
      ((xs.take (xs.findIdx (eitherByte x y) + 1)).zipIdx 0,
        .ok (xs.findIdx? (eitherByte x y))) := by
  rw [pair_eq, BytePosition.from_zero hs hw]

theorem pair_backward (x y : Byte) (hs : xs.length < 2^32) (hw : 2^32 ≤ size) :
    ByteRPosition.run size (pair x y) xs xs.length =
      (xs.zipIdx.reverse.take (xs.reverse.findIdx (eitherByte x y) + 1),
        .ok ((xs.reverse.findIdx? (eitherByte x y)).map
          (fun j => xs.length - 1 - j))) := by
  rw [pair_eq, ByteRPosition.from_end hs hw]

example : (bytes "🦀a🦀").findIdx? (pair 0x80 0xa6) = some 2 := by decide +kernel

#print axioms pair_eq
#print axioms pair_duplicate
#print axioms pair_forward
#print axioms pair_backward

example : (bytes "🦀a🦀").findIdx? (· == 0xa6) = some 2 := by decide +kernel

#print axioms outside_eq
#print axioms byte_length
#print axioms forward
#print axioms backward

end ByteScan

#print axioms next_back_agrees
#print axioms next_back_inclusive_agrees
#print axioms next_back_in_bounds
#print axioms drain_rev
#print axioms step_next_in_bounds
#print axioms drain_step_by
#print axioms drain_slice
#print axioms drain_enumerate
end ScalarIterators
