import Lean
import JsCore.Reflect
import JsCoreDecide
import HexProof

/-! Parse and execute the exact shared-emitter artifact. -/
open JsCore JsCore.Parse
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace VsimdCheck

def javascript : String := include_str "vsimd.mjs"

-- Hand the kernel literal characters. The exact_file proof below must still
-- bind their order and spelling to the bytes that passed the native replay.
open Lean in
elab "literalChars! " doc:ident : term => do
  let .const c _ ← Elab.Term.elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal source) := d.value | throwError "expected a literal"
  return toExpr source.toList

def characters : List Char := literalChars! javascript

theorem exact_file : String.ofList characters = javascript := by rfl

def program : Program := [("vsimd", jsCoreModule! javascript)]

theorem parses : parseProgramChars [("vsimd", characters)] = some program := by
  check_js_parse

def observed (x : Nat) : Option Int :=
  match callExport 350 program "vsimd" "unhex" [.num x] with
  | .ok (.num v, _) => some v
  | _ => none

open HexModel

def checkByte (x : Nat) : Bool :=
  observed x == some (Int.ofNat (hexValue x))

end VsimdCheck

#print axioms VsimdCheck.exact_file
#print axioms VsimdCheck.parses
