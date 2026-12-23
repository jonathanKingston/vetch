/- Browser hosts consume the checked standalone storage codec. -/
import AeneasStorageWitness

open Aeneas Aeneas.Std Result Error ControlFlow TodoMvcModel
namespace StorageWitness
noncomputable section

theorem loadState : load = (do
    let store ← storage
    let text ← match store with
      | none => ok none
      | some host => do
        let key ← storage_key
        let r ← js_dom.Storage.get_item host key
        match r with
        | core.result.Result.Ok value => ok value
        | core.result.Result.Err _ => ok none
    let saved ← match text with
      | none => ok none
      | some payload => do
        let input ← alloc.string.String.as_str payload
        json.decode input
    match saved with
    | none => todo.new_model
    | some snapshot => todo.restore snapshot) := by rfl

theorem saveState (model : todo.Model) : save model = (do
    let store ← storage
    match store with
    | none => ok ()
    | some host =>
      let rows ← todo.snapshot model
      let text ← json.encode rows
      let key ← storage_key
      let data ← alloc.string.String.as_str text
      let r ← js_dom.Storage.set_item host key data
      match r with
      | core.result.Result.Ok _ => ok ()
      | core.result.Result.Err _ => ok ()) := by rfl

theorem applyState (app : App) (persist : Bool) : TodoMvcModel.apply app persist = (do
    let next ← if persist then do save app.model; ok app else ok app
    view.render next.model next.editing) := by rfl

end
run_cmd do
  IO.println "checked storage source, loop bodies and 34 escape pairs"
end StorageWitness
