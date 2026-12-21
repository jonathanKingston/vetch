import AeneasJsCoreFields
import JsCoreRecordChoice

/-! Agreement for stable own data properties, including the checked
    arithmetic failure. Live proxy observations are a separate obligation. -/
set_option Aeneas.customDoElab false

namespace AeneasJsCorePaths
open Aeneas Aeneas.Std JsCore JsCore.RecordEntry JsCore.RecordGuard JsCore.RecordWorker
open AeneasJsCoreFields JsCore.Sym

variable {p : Program} {path publicName : String} {s t : Layout} {op : JsCore.Scalar.Op}
variable {model : Result U32} {tree : Result AeneasScalar.Value}

theorem project {which : Bool} (pass : RecordProjection.validates p path publicName s which = true)
    (x y : U32) (source : tree = (do return AeneasScalar.Value.uint (← model)))
    (same : tree = .ok (.uint (pick x y which))) :
    Agrees model (callExport 42 p path publicName [(row x y).input s]) := by
  rw [RecordProjection.stable pass]
  have read : (row x y).read which = ((pick x y which).val : Int) := by cases which <;> rfl
  rw [read]
  rw [same] at source
  constructor
  · intro v good
    rw [good] at source
    have eq : pick x y which = v := by simpa [Functor.map] using source
    exact ⟨_,by rw [eq]⟩
  · intro _ bad
    rw [bad] at source
    simp [Functor.map] at source

theorem choice {yes no : Bool} (pass : RecordChoice.validates p path publicName s yes no = true)
    (x y : U32) (b : Bool)
    (source : tree = (do return AeneasScalar.Value.uint (← model)))
    (same : tree = .ok (.uint (pick x y (if b then yes else no)))) :
    Agrees model (callExport 42 p path publicName [(row x y).input s,.bool b]) := by
  rw [RecordChoice.stable pass]
  have read : (row x y).read (if b then yes else no) =
      ((pick x y (if b then yes else no)).val : Int) := by
    cases (if b then yes else no) <;> rfl
  rw [read]
  rw [same] at source
  constructor
  · intro v good
    rw [good] at source
    have eq : pick x y (if b then yes else no) = v := by simpa [Functor.map] using source
    exact ⟨_,by rw [eq]⟩
  · intro _ bad
    rw [bad] at source
    simp [Functor.map] at source

def get (a b c d : U32) (flip side : Bool) := if flip then pick c d side else pick a b side

private theorem value (a b c d : U32) (flip side : Bool) :
    (RecordPaths.selectRow (row a b) (row c d) flip).read side =
      ((get a b c d flip side).val : Int) := by
  cases flip <;> cases side <;> rfl

theorem nested {r : RecordPaths.Route}
    (pass : RecordPaths.validates p path publicName s t r op = true) (a b c d : U32)
    (source : tree = (do return AeneasScalar.Value.uint (← model)))
    (same : tree = (do return AeneasScalar.Value.uint (← operation op (get a b c d r.flip r.first) (get a b c d (!r.flip) r.last)))) :
    Agrees model (callExport 49 p path publicName [RecordPaths.arg s t (row a b) (row c d)]) := by
  rw [RecordPaths.stable pass,value,value]
  exact agrees_answer op _ _ _ (same.symm.trans source)

end AeneasJsCorePaths
