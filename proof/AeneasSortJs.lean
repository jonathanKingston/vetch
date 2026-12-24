import JsCoreSort
import AeneasSort

/-!
# The Rust sort model and the JavaScript sort agree

`AeneasSort` models `<[T]>::sort` for `u32` and `i32` as insertion into an
ascending list; `JsCore.sortNums` models the numeric comparator sort the
emitter prints. They are the same function on integers, so a `Vec<u32>` or
`Vec<i32>` argument sorted by the Rust model and the array the emitted export
sorts in place hold the same numbers in the same order.
-/

namespace AeneasSortJs
open Aeneas Aeneas.Std Result JsCore JsCore.SortExport

theorem insertInt_eq (x : Int) (l : List Int) : AeneasSort.insertInt x l = insertNum x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [AeneasSort.insertInt, insertNum, ih]

theorem sortIntsFrom_eq (acc l : List Int) :
    AeneasSort.sortIntsFrom acc l = l.foldl (fun acc x => insertNum x acc) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [AeneasSort.sortIntsFrom, ih, insertInt_eq]

theorem sortInts_eq (l : List Int) : AeneasSort.sortInts l = sortNums l := by
  simp [AeneasSort.sortInts, sortNums, sortIntsFrom_eq]

/-- Sorting a `Vec<u32>`: the Rust model succeeds, and the emitted export,
called on an array holding the same numbers, leaves that array holding the
numbers of the model's result. -/
theorem vec_u32 {p path publicName} (w : Witness p path publicName) (hs : w.signed = false)
    (v : alloc.vec.Vec U32) {h : Heap} {r : Nat}
    (hr : h[r]? = some (.dense (numSlots (v.val.map (fun x => (x.val : Int))))))
    (hL : v.val.length < 9007199254740992) :
    ∃ v', AeneasSort.sortVec core.cmp.OrdU32 v = ok v' ∧
      ∃ f, callExportOn f p path publicName [.ref r] h =
        .ok (.ref r, h.set r (.dense (numSlots (v'.val.map (fun x => (x.val : Int)))))) := by
  obtain ⟨s', hs', hv⟩ := AeneasSort.sort_u32 v.slice
  refine ⟨{ slice := s' }, by simp [AeneasSort.sortVec, hs'], ?_⟩
  have hok : ∀ n ∈ v.val.map (fun x => (x.val : Int)), inRange w.signed n := by
    intro n hn
    simp only [List.mem_map] at hn
    obtain ⟨x, -, rfl⟩ := hn
    rw [hs]; exact AeneasSort.u32_range x
  obtain ⟨f, hf⟩ := agrees w hr hok (by simpa using hL)
  refine ⟨f, ?_⟩
  rw [hf]
  have : (({ slice := s' } : alloc.vec.Vec U32).val.map (fun x => (x.val : Int))) =
      sortNums (v.val.map (fun x => (x.val : Int))) := by
    rw [← sortInts_eq]; exact hv
  rw [this]

/-- Sorting a `Vec<i32>`, as `vec_u32`. -/
theorem vec_i32 {p path publicName} (w : Witness p path publicName) (hs : w.signed = true)
    (v : alloc.vec.Vec I32) {h : Heap} {r : Nat}
    (hr : h[r]? = some (.dense (numSlots (v.val.map (fun x => x.val)))))
    (hL : v.val.length < 9007199254740992) :
    ∃ v', AeneasSort.sortVec core.cmp.OrdI32 v = ok v' ∧
      ∃ f, callExportOn f p path publicName [.ref r] h =
        .ok (.ref r, h.set r (.dense (numSlots (v'.val.map (fun x => x.val))))) := by
  obtain ⟨s', hs', hv⟩ := AeneasSort.sort_i32 v.slice
  refine ⟨{ slice := s' }, by simp [AeneasSort.sortVec, hs'], ?_⟩
  have hok : ∀ n ∈ v.val.map (fun x => x.val), inRange w.signed n := by
    intro n hn
    simp only [List.mem_map] at hn
    obtain ⟨x, -, rfl⟩ := hn
    rw [hs]; exact AeneasSort.i32_range x
  obtain ⟨f, hf⟩ := agrees w hr hok (by simpa using hL)
  refine ⟨f, ?_⟩
  rw [hf]
  have : (({ slice := s' } : alloc.vec.Vec I32).val.map (fun x => x.val)) =
      sortNums (v.val.map (fun x => x.val)) := by
    rw [← sortInts_eq]; exact hv
  rw [this]

/-- A certificate states only what `check` computes: that the export has the
sort shape, and with which element guard. -/
theorem witness_of {p path publicName b}
    (hc : (check p path publicName).map (·.signed) = some b) :
    ∃ w : Witness p path publicName, w.signed = b := by
  cases hw : check p path publicName with
  | none => simp [hw] at hc
  | some w => exact ⟨w, by simpa [hw] using hc⟩

theorem export_u32 {p path publicName} (hc : (check p path publicName).map (·.signed) = some false)
    (v : alloc.vec.Vec U32) {h : Heap} {r : Nat}
    (hr : h[r]? = some (.dense (numSlots (v.val.map (fun x => (x.val : Int))))))
    (hL : v.val.length < 9007199254740992) :
    ∃ v', AeneasSort.sortVec core.cmp.OrdU32 v = ok v' ∧
      ∃ f, callExportOn f p path publicName [.ref r] h =
        .ok (.ref r, h.set r (.dense (numSlots (v'.val.map (fun x => (x.val : Int)))))) := by
  obtain ⟨w, hw⟩ := witness_of hc
  exact vec_u32 w hw v hr hL

theorem export_i32 {p path publicName} (hc : (check p path publicName).map (·.signed) = some true)
    (v : alloc.vec.Vec I32) {h : Heap} {r : Nat}
    (hr : h[r]? = some (.dense (numSlots (v.val.map (fun x => x.val)))))
    (hL : v.val.length < 9007199254740992) :
    ∃ v', AeneasSort.sortVec core.cmp.OrdI32 v = ok v' ∧
      ∃ f, callExportOn f p path publicName [.ref r] h =
        .ok (.ref r, h.set r (.dense (numSlots (v'.val.map (fun x => x.val))))) := by
  obtain ⟨w, hw⟩ := witness_of hc
  exact vec_i32 w hw v hr hL

end AeneasSortJs
