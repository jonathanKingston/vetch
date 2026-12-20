import JsCoreStoreWorker

/-! Exact results on the ordinary two-property records allocated by
    callExport. Include the returned heap as well as the JS return value.
    The shared-reference case additionally calls the same checked wrapper
    with both arguments pointing to a single object. -/
namespace JsCore.Store
open RecordGuard RecordWorker Scalar Sym
open RecordEntry (first second Pair)

structure Flagged where
  number : Int
  bit : Bool
  good : 0 ≤ number ∧ number ≤ u32Max

def Flagged.input (a : Flagged) (s : Layout) : Input :=
  .record [(s.x,.num a.number),(s.y,.bool a.bit)]

def Flagged.obj (a : Flagged) (s : Layout) : Obj :=
  .record [(s.x,.num a.number),(s.y,.bool a.bit)]

def replace (a b : Pair) : Pair := ⟨b.x,a.y,b.bx,a.by'⟩
def swap (a : Pair) : Pair := ⟨a.y,a.x,a.by',a.bx⟩
def toggle (a : Flagged) : Flagged := ⟨a.number,!a.bit,a.good⟩
def copy (a b : Flagged) : Flagged := ⟨b.number,a.bit,b.good⟩

variable {p : Program} {path exportName : String} {s : Layout}

private theorem word_ok (x : Int) (good : 0 ≤ x ∧ x ≤ u32Max) : word (.num x) = true := by
  have hx : x ≤ 4294967295 := good.2
  simp [word, good.1, hx]

private theorem permits_pair (s : Layout) (a : Pair) :
    accepts s .word [a.obj s] (.ref 0) = true := by
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  simp [accepts, Pair.obj, checkedField, List.lookup, ne, word_ok _ a.bx, word_ok _ a.by']

theorem permits_flag (s : Layout) (a : Flagged) (h : Heap) (i : Nat)
    (atIndex : h[i]? = some (a.obj s)) :
    accepts s .flag h (.ref i) = true := by
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  simp [accepts, atIndex, Flagged.obj, checkedField, flagField, List.lookup, ne, word_ok _ a.good]

theorem stable_put (pass : validates p path exportName s .put = true) (a b : Pair) :
    callExport 44 p path exportName [a.input s,.num b.x] =
      .ok (.undef,[(replace a b).obj s]) := by
  obtain ⟨_,entry,work⟩ := checked pass
  rw [dispatch entry _ (vs := [.ref 0,.num b.x]) (h := [a.obj s]) rfl]
  simp [Edit.layout, Edit.form, allows, first, second, permits_pair, okTy, b.bx, inputs, workerFuel]
  apply worker_put work
  simp [setField, Pair.obj, replace, setFieldIn]

theorem stable_reload (pass : validates p path exportName s .reload = true) (a b : Pair) :
    callExport 44 p path exportName [a.input s,.num b.x] =
      .ok (.num b.x,[(replace a b).obj s]) := by
  obtain ⟨_,entry,work⟩ := checked pass
  rw [dispatch entry _ (vs := [.ref 0,.num b.x]) (h := [a.obj s]) rfl]
  simp [Edit.layout, Edit.form, allows, first, second, permits_pair, okTy, b.bx, inputs, workerFuel]
  apply worker_reload work _ _ _ _ b.bx
  · simp [setField, Pair.obj, replace, setFieldIn]
  · simp [getField, Pair.obj, replace, List.lookup]

theorem stable_exchange {reverse : Bool}
    (pass : validates p path exportName s (.exchange reverse) = true) (a : Pair) :
    callExport 44 p path exportName [a.input s] = .ok (.undef,[(swap a).obj s]) := by
  obtain ⟨_,entry,work⟩ := checked pass
  rw [dispatch entry _ (vs := [.ref 0]) (h := [a.obj s]) rfl]
  simp [Edit.layout, Edit.form, allows, first, permits_pair, inputs, workerFuel]
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  cases reverse with
  | false =>
    refine worker_exchange work _ [(replace a (swap a)).obj s] _ _ _ _ a.bx a.by' ?_ ?_ ?_ ?_ <;>
      simp [getField, setField, setFieldIn, List.lookup, Pair.obj, RecordEntry.key,
        replace, swap, ne, s.different]
  | true =>
    refine worker_exchange work _ [(replace (swap a) a).obj s] _ _ _ _ a.by' a.bx ?_ ?_ ?_ ?_ <;>
      simp [getField, setField, setFieldIn, List.lookup, Pair.obj, RecordEntry.key,
        replace, swap, ne, s.different]

theorem stable_toggle (pass : validates p path exportName s .toggle = true) (a : Flagged) :
    callExport 44 p path exportName [a.input s] = .ok (.undef,[(toggle a).obj s]) := by
  obtain ⟨_,entry,work⟩ := checked pass
  have good := permits_flag s a [a.obj s] 0 rfl
  rw [dispatch entry _ (vs := [.ref 0]) (h := [a.obj s]) rfl]
  simp [Edit.layout, Edit.form, allows, first, good, inputs, workerFuel]
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  apply worker_toggle work _ _ _ a.bit <;>
    simp [getField, setField, setFieldIn, List.lookup, Flagged.obj, toggle, ne, s.different]

theorem stable_copy (pass : validates p path exportName s .copy = true) (a b : Flagged) :
    callExport 44 p path exportName [a.input s,b.input s] =
      .ok (.undef,[(copy a b).obj s,b.obj s]) := by
  obtain ⟨_,entry,work⟩ := checked pass
  have left := permits_flag s a [a.obj s,b.obj s] 0 rfl
  have right := permits_flag s b [a.obj s,b.obj s] 1 rfl
  rw [dispatch entry _ (vs := [.ref 0,.ref 1]) (h := [a.obj s,b.obj s]) rfl]
  simp [Edit.layout, Edit.form, allows, first, second, left, right, inputs, workerFuel]
  apply worker_copy work _ _ _ _ _ b.good <;>
    simp [getField, setField, setFieldIn, List.lookup, Flagged.obj, copy]

theorem shared_copy (pass : validates p path exportName s .copy = true) (a : Flagged) :
    ∃ name, RecordEntry.boundTo p path exportName name = true ∧
      callFunction 44 p path name [.ref 0,.ref 0] [a.obj s] = .ok (.undef,[a.obj s]) := by
  obtain ⟨b,entry,work⟩ := checked pass
  refine ⟨b.entry.name, ?_, ?_⟩
  · simp only [Entry.check, Bool.and_eq_true] at entry
    exact entry.1.1.1
  · have good := permits_flag s a [a.obj s] 0 rfl
    have run := wrapper entry [a.obj s] (.ref 0) (.ref 0) (by trivial) (by trivial)
    simp [Edit.form, Edit.layout, inputs, allows, good, workerFuel] at run
    rw [run]
    apply worker_copy work _ _ _ _ _ a.good <;>
      simp [getField, setField, setFieldIn, List.lookup, Flagged.obj]

end JsCore.Store
