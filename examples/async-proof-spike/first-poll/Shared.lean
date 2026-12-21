import Projected
import JsCore.Reflect
import JsCoreDecide
import AeneasJsCoreCheck

open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym
set_option Aeneas.customDoElab false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace FirstPoll

def path : String := "kernel.mjs"
def entry : String := include_str "entry"
def javascript : String := include_str "kernel.mjs"

open Lean in
elab "wordChars! " doc:ident : term => do
  let .const c _ ← Elab.Term.elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal source) := d.value | throwError "expected a literal"
  return toExpr source.toList

def characters : List Char := wordChars! javascript
theorem exact_file : String.ofList characters = javascript := by rfl

def program : Program := [(path, jsCoreModule! javascript)]
theorem parses : parseProgramChars [(path, characters)] = some program := by
  check_js_parse

def reference : AeneasScalar.Tree := .ret (.wrap .add (.param 0) (.literal ⟨1, by decide⟩))
def tab : AeneasJsCoreCheck.Tab where
  names := fun _ => none
  fns := fun _ => none
  lax := false

def tree : Tree := ((symExport 1000 program path entry [.u32]).map Tree.canon).getD Tree.panic
theorem computes :
    (symExport 1000 program path entry [.u32]).map Tree.canon = some tree.canon := by
  decide_closed_kernel

theorem checked : AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)
    (AeneasJsCoreCheck.params 1) reference tree = true := by
  decide_closed_kernel

theorem plus_one (x : U32) : AeneasScalar.evalCalls AeneasJsCoreCheck.noCalls
    [.uint x] [] reference = .ok (.uint (Verification.nextWord x)) := by
  simp [reference, AeneasScalar.evalCalls, AeneasScalar.evalExpr, AeneasScalar.evalWrapping]
  rfl

theorem shared_result (x : U32) : ∃ fuel h,
    callExport fuel program path entry [.num x.val] =
      .ok (.num (Verification.nextWord x).val, h) := by
  obtain ⟨fuel, w, h, result, ret⟩ :=
    (AeneasJsCoreCheck.export_sound computes tab AeneasJsCoreCheck.noCalls
      (AeneasJsCoreCheck.noCalls_ok tab (fun _ => rfl)) 1 checked [.uint x]
      (by simp [AeneasJsCoreRead.Good]) rfl).1 _ (plus_one x)
  rw [ret.1 _ rfl] at result
  exact ⟨fuel, h, result⟩

/-- A fresh poll on the exact shared module. Event zero from phase zero
    returns phase two (Ready), requests no wake and yields the same word. -/
theorem polls (x : U32) :
    String.ofList characters = javascript ∧
    parseProgramChars [(path, characters)] = some program ∧
    (∃ h, callExport 200 program path (entry ++ "_step") [.num 0, .num 0] = .ok (.num 2, h)) ∧
    (∃ h, callExport 200 program path (entry ++ "_wake") [.num 0, .num 0] = .ok (.bool false, h)) ∧
    ∃ y : U32, ∃ fuel h, y.val = (x.val + 1) % 4294967296 ∧
      run x tagOffset .start original.ops = some (.done x y) ∧
      run x tagOffset .start derived.ops = some (.done x y) ∧
      observe.observe x = .ok (.Ready y) ∧ callExport fuel program path
      entry [.num x.val] = .ok (.num y.val, h) := by
  obtain ⟨f, h, res⟩ := shared_result x
  obtain ⟨eq, done, observer⟩ := reduce_poll x
  exact ⟨exact_file, parses, ⟨_, rfl⟩, ⟨_, rfl⟩, Verification.nextWord x, f, h,
    Verification.nextWord_value x, eq.trans done, done, observer, res⟩

#print axioms exact_file
#print axioms parses
#print axioms plus_one
#print axioms shared_result
#print axioms polls
end FirstPoll
