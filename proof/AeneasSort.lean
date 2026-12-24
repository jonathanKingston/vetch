module
public import Aeneas
@[expose] public section

/- A model of `<[T]>::sort` (Rust's stable sort) for the slice sorts Aeneas
   leaves opaque: a stable insertion sort by the `Ord` instance's `cmp`.

   The certifier links the generated `alloc.slice.Slice.sort` axiom to `sort`
   (see `bind_sort` in tools/certify_aeneas_units.py). For `u32` and `i32`,
   `sort_u32` and `sort_i32` show the result holds the numbers of
   `sortInts`, the ascending order JavaScript's
   `Array.prototype.sort.call(a, (x, y) => x - y)` leaves
   (`JsCore.sortNums`, proved equal in proof/JsCoreSort.lean). -/
namespace AeneasSort
open Aeneas Aeneas.Std Result

/-- Insert `x` after every element it is not `.lt`: a stable insertion. -/
def insertBy {T : Type} (cmp : T → T → Result Ordering) (x : T) : List T → Result (List T)
  | [] => ok [x]
  | y :: ys => do
    let o ← cmp x y
    if o = .lt then ok (x :: y :: ys) else do
      let r ← insertBy cmp x ys
      ok (y :: r)

/-- Insert the elements in order: equal elements keep their order. -/
def sortFrom {T : Type} (cmp : T → T → Result Ordering) : List T → List T → Result (List T)
  | acc, [] => ok acc
  | acc, x :: xs => do
    let acc ← insertBy cmp x acc
    sortFrom cmp acc xs

/-- `<[T]>::sort`. A comparison that fails fails the sort. -/
def sort {T : Type} (inst : core.cmp.Ord T) (s : Slice T) : Result (Slice T) := do
  let l ← sortFrom inst.cmp [] s.val
  if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail .panic

/-! ## Integers -/

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertInt x ys

def sortIntsFrom : List Int → List Int → List Int
  | acc, [] => acc
  | acc, x :: xs => sortIntsFrom (insertInt x acc) xs

/-- The ascending order of a list of integers. -/
def sortInts (l : List Int) : List Int := sortIntsFrom [] l

theorem insertBy_ok {T : Type} (cmp : T → T → Result Ordering) (key : T → Int)
    (hcmp : ∀ a b, cmp a b = ok (compare (key a) (key b))) (x : T) :
    ∀ l : List T, ∃ l', insertBy cmp x l = ok l' ∧ l'.map key = insertInt (key x) (l.map key) := by
  intro l
  induction l with
  | nil => exact ⟨[x], by simp [insertBy, insertInt]⟩
  | cons y ys ih =>
    obtain ⟨r, hr, hk⟩ := ih
    by_cases hlt : key x < key y
    · refine ⟨x :: y :: ys, ?_, ?_⟩
      · have : compare (key x) (key y) = .lt := Int.compare_eq_lt.mpr hlt
        simp [insertBy, hcmp, this]
      · simp [insertInt, hlt]
    · refine ⟨y :: r, ?_, ?_⟩
      · have : compare (key x) (key y) ≠ .lt := fun e => hlt (Int.compare_eq_lt.mp e)
        simp [insertBy, hcmp, this, hr]
      · simp [insertInt, hlt, hk]

theorem sortFrom_ok {T : Type} (cmp : T → T → Result Ordering) (key : T → Int)
    (hcmp : ∀ a b, cmp a b = ok (compare (key a) (key b))) :
    ∀ (l acc : List T), ∃ l', sortFrom cmp acc l = ok l' ∧
      l'.map key = sortIntsFrom (acc.map key) (l.map key) ∧ l'.length = acc.length + l.length := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨acc, by simp [sortFrom, sortIntsFrom]⟩
  | cons x xs ih =>
    intro acc
    obtain ⟨a, ha, hk⟩ := insertBy_ok cmp key hcmp x acc
    obtain ⟨l', hl, hk', hlen⟩ := ih a
    have hla : a.length = acc.length + 1 := by
      have := congrArg List.length hk
      simp only [List.length_map] at this
      rw [this, insertInt_length]
      simp
    refine ⟨l', ?_, ?_, ?_⟩
    · simp [sortFrom, ha, hl]
    · simp [sortIntsFrom, hk', hk]
    · simp [hlen, hla]; omega
where
  insertInt_length (x : Int) : ∀ l : List Int, (insertInt x l).length = l.length + 1
    | [] => rfl
    | y :: ys => by
      unfold insertInt
      split
      · simp
      · simp [insertInt_length x ys]

theorem sort_ok {T : Type} (inst : core.cmp.Ord T) (key : T → Int)
    (hcmp : ∀ a b, inst.cmp a b = ok (compare (key a) (key b))) (s : Slice T) :
    ∃ s', sort inst s = ok s' ∧ s'.val.map key = sortInts (s.val.map key) := by
  obtain ⟨l, hl, hk, hlen⟩ := sortFrom_ok inst.cmp key hcmp s.val []
  have hb : l.length ≤ Usize.max := by simp at hlen; rw [hlen]; exact s.property
  refine ⟨Slice.from l hb, ?_, ?_⟩
  · simp [sort, hl, hb]
  · simpa [sortInts] using hk

theorem sort_u32 (s : Slice U32) :
    ∃ s', sort core.cmp.OrdU32 s = ok s' ∧
      s'.val.map (fun x => (x.val : Int)) = sortInts (s.val.map (fun x => (x.val : Int))) :=
  sort_ok core.cmp.OrdU32 (fun x => (x.val : Int)) (fun a b => by
    simp [liftFun2, compare, compareOfLessAndEq]) s

theorem sort_i32 (s : Slice I32) :
    ∃ s', sort core.cmp.OrdI32 s = ok s' ∧
      s'.val.map (fun x => x.val) = sortInts (s.val.map (fun x => x.val)) :=
  sort_ok core.cmp.OrdI32 (fun x => x.val) (fun a b => by simp [liftFun2]) s

/-- `Vec::sort` through `DerefMut`, as Aeneas translates `values.sort(); values`. -/
def sortVec {T : Type} (inst : core.cmp.Ord T) (v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := do
  let s ← sort inst v.slice
  ok { slice := s }

theorem cmp_u32 (a b : U32) : core.cmp.OrdU32.cmp a b = ok (compare (a.val : Int) (b.val : Int)) := by
  simp [liftFun2, compare, compareOfLessAndEq]

theorem cmp_i32 (a b : I32) : core.cmp.OrdI32.cmp a b = ok (compare a.val b.val) := by
  simp [liftFun2]

theorem u32_range (x : U32) : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 4294967295 := by
  scalar_tac

theorem i32_range (x : I32) : -2147483648 ≤ x.val ∧ x.val ≤ 2147483647 := by
  scalar_tac

end AeneasSort
