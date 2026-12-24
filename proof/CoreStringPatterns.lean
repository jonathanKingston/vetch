module
public import Std
@[expose] public section

/- Content model for the literal string operations. The nonempty search
   argument works on either scalar or code-unit lists. The bridge to JS
   indexOf, Unicode representation, extraction, and Oxc are separate. -/
namespace CoreStringPatterns

variable {α : Type} [DecidableEq α]

def strip (p xs : List α) : Option (List α) :=
  if xs.take p.length = p then some (xs.drop p.length) else none

theorem strip_iff (p xs rest : List α) :
    strip p xs = some rest ↔ xs = p ++ rest := by
  constructor
  · unfold strip
    split
    · rename_i h
      intro e
      cases Option.some.inj e
      exact (List.take_append_drop p.length xs).symm.trans (by rw [h])
    · simp
  · rintro rfl
    simp [strip]

def suffix (p xs : List α) := (strip p.reverse xs.reverse).map List.reverse

theorem suffix_iff (p xs rest : List α) :
    suffix p xs = some rest ↔ xs = rest ++ p := by
  constructor
  · unfold suffix
    cases h : strip p.reverse xs.reverse with
    | none => simp
    | some ys =>
      have e := congrArg List.reverse ((strip_iff ..).mp h)
      simp at e
      simp only [Option.map_some, Option.some.injEq]
      rintro rfl
      exact e
  · rintro rfl
    simp [suffix, strip]

def splitOnce (p : List α) : List α → Option (List α × List α)
  | [] => (strip p []).map ([], ·)
  | x :: xs =>
    match strip p (x :: xs) with
    | some rest => some ([], rest)
    | none => (splitOnce p xs).map fun (before, after) => (x :: before, after)

theorem first_match (p xs before after : List α)
    (found : splitOnce p xs = some (before, after)) :
    xs = before ++ p ++ after ∧
      ∀ n < before.length, strip p (xs.drop n) = none := by
  induction xs generalizing before with
  | nil =>
    simp [splitOnce, strip] at found
    obtain ⟨rfl, rfl, rfl⟩ := found
    simp
  | cons x xs ih =>
    rw [splitOnce] at found
    cases h : strip p (x :: xs) with
    | some ys =>
      simp [h] at found
      obtain ⟨rfl, rfl⟩ := found
      simpa using (strip_iff ..).mp h
    | none =>
      cases tail : splitOnce p xs with
      | none => simp [h, tail] at found
      | some pair =>
        obtain ⟨a, b⟩ := pair
        simp [h, tail] at found
        obtain ⟨rfl, rfl⟩ := found
        obtain ⟨parts, first⟩ := ih _ tail
        constructor
        · simpa using congrArg (List.cons x) parts
        · intro n lt
          cases n with
          | zero => exact h
          | succ n => exact first n (Nat.lt_of_succ_lt_succ lt)

theorem absent (p xs : List α) :
    splitOnce p xs = none ↔ ∀ n ≤ xs.length, strip p (xs.drop n) = none := by
  induction xs with
  | nil => simp [splitOnce]
  | cons x xs ih =>
    rw [splitOnce]
    cases h : strip p (x :: xs) with
    | some ys =>
      constructor
      · simp
      · intro miss
        have := miss 0 (Nat.zero_le _)
        simp [h] at this
    | none =>
      simp only [Option.map_eq_none_iff, ih]
      constructor
      · intro miss n lt
        cases n with
        | zero => exact h
        | succ n => exact miss n (Nat.le_of_succ_le_succ lt)
      · intro miss n le
        exact miss (n + 1) (Nat.succ_le_succ le)

-- The emitted accumulator loop skips the entire first match. The output
-- list is never searched, including when the replacement contains p.
def rewrite (p to : List α) : Nat → List α → List α
  | 0, xs => xs
  | fuel + 1, xs =>
    match splitOnce p xs with
    | none => xs
    | some (a, b) => a ++ to ++ rewrite p to fuel b

def loop (p to : List α) : Nat → List α → List α → List α
  | 0, acc, xs => acc ++ xs
  | fuel + 1, acc, xs =>
    match splitOnce p xs with
    | none => acc ++ xs
    | some (a, b) => loop p to fuel (acc ++ a ++ to) b

theorem consumes_match (p xs a b : List α) (nonempty : p ≠ [])
    (found : splitOnce p xs = some (a, b)) : b.length < xs.length := by
  have length := List.length_pos_iff.mpr nonempty
  rw [(first_match _ _ _ _ found).1, List.length_append, List.length_append]
  omega

theorem loop_correct (p to xs acc : List α) (fuel : Nat) :
    loop p to fuel acc xs = acc ++ rewrite p to fuel xs := by
  induction fuel generalizing acc xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop, rewrite]
    cases splitOnce p xs <;> simp [ih]

-- A scalar starts with one non-continuation unit and may have a low
-- surrogate. Empty patterns insert at scalar boundaries, including the end.
def boundaries (to : List α) : List (List α) → List α
  | [] => to
  | chunk :: xs => to ++ chunk ++ boundaries to xs

def insertUnits (low : α → Bool) (to xs : List α) :=
  (xs.flatMap fun x => if low x then [x] else to ++ [x]) ++ to

omit [DecidableEq α] in
theorem scalar_boundaries (low : α → Bool) (to : List α) (chunks : List (List α))
    (valid : ∀ chunk ∈ chunks, (∃ x, chunk = [x] ∧ low x = false) ∨
       (∃ x y, chunk = [x,y] ∧ low x = false ∧ low y = true)) :
    insertUnits low to chunks.flatten = boundaries to chunks := by
  induction chunks with
  | nil => simp [insertUnits, boundaries]
  | cons chunk chunks ih =>
    have tail := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
    unfold insertUnits at tail ⊢
    rcases valid chunk (by simp) with ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩
    · simp [boundaries, hx, tail]
    · simp [boundaries, hx, hy, tail]

end CoreStringPatterns

#print axioms CoreStringPatterns.strip_iff
#print axioms CoreStringPatterns.suffix_iff
#print axioms CoreStringPatterns.first_match
#print axioms CoreStringPatterns.absent
#print axioms CoreStringPatterns.consumes_match
#print axioms CoreStringPatterns.loop_correct
#print axioms CoreStringPatterns.scalar_boundaries
