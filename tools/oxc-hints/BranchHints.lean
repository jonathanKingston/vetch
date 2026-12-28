import Lean
import JsCore.Reflect
import JsCoreDecide
import OxcHints.Funs

open JsCore JsCore.Parse
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
The two generated Aeneas functions call the explicit external unit model.
Check the parsed shared module on the entire public input domain. Keep
the two JS results separate to expose any observed panic or missing value.
-/
namespace HintCheck

def javascript : String := include_str "oxc-hints.mjs"

-- Reflect the literal once. The kernel checks its exact contents before
-- parsing, without repeatedly decoding the string inside the parser proof.
open Lean in
elab "literalChars! " doc:ident : term => do
  let .const c _ ← Elab.Term.elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal source) := d.value | throwError "expected a literal"
  return toExpr source.toList

def characters : List Char := literalChars! javascript

theorem exact_file : String.ofList characters = javascript := by rfl

def program : Program := [("hints", jsCoreModule! javascript)]

theorem parses : parseProgramChars [("hints", characters)] = some program := by
  check_js_parse

def observed (symbol : String) (arg : Bool) : Option Bool :=
  match callExport 350 program "hints" symbol [.bool arg] with
  | .ok (.bool b, _) => some b
  | _ => none

open HintModel

theorem likely_js :
    observed "likely" false = some false ∧ observed "likely" true = some true := by
  decide_closed_kernel

theorem likely_correct (x : Bool) :
    branch_hints.likely x = .ok x ∧ observed "likely" x = some x := by
  constructor
  · cases x <;> simp [branch_hints.likely, core.hint.cold_path]
  · cases x
    · exact likely_js.left
    · exact likely_js.right

theorem unlikely_js :
    observed "unlikely" false = some false ∧ observed "unlikely" true = some true := by
  decide_closed_kernel

theorem unlikely_correct (x : Bool) :
    branch_hints.unlikely x = .ok x ∧ observed "unlikely" x = some x := by
  constructor
  · cases x <;> simp [branch_hints.unlikely, core.hint.cold_path]
  · cases x
    · exact unlikely_js.left
    · exact unlikely_js.right

end HintCheck

#print axioms core.hint.cold_path
#print axioms HintCheck.exact_file
#print axioms HintCheck.parses
#print axioms HintCheck.likely_correct
#print axioms HintCheck.unlikely_correct
