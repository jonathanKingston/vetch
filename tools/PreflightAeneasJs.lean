import JsCoreParse
import AeneasJsCoreCheck
import Lean.Data.Json

/-!
Development diagnostics only. The fixture driver appends one small executable
per freshly exported Aeneas model. A single Lean interpreter then checks many
JavaScript variants. This file neither loads source-equation proofs nor
generates certificates. The kernel gate still checks both independently.
-/

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000

namespace Preflight
open JsCore JsCore.Scalar JsCore.Sym

abbrev Check := Program → Bool → String

def scalar (program : Program) (entry exported : String) (args : List Ty)
    (accept : Tree → Bool) (bound : Option Nat) (checkOffset : Bool) : String := Id.run do
  let computed := (symExport 1000 program entry exported args).map Tree.canon
  let tree := computed.getD Tree.panic
  if let some i := bound then
    if !AeneasJsCoreCheck.guardedLiteral tree i then return "guard"
  if computed != some tree.canon then return "symbolic"
  if !accept tree then return "mismatch"
  if checkOffset && !AeneasJsCoreCheck.guardedOffset tree then return "offset"
  return "ok"

-- Map probes supply the concrete store check. Scalar batches need no map imports.
def maps (storeAt : Heap → Nat → Nat → Bool) (program : Program) (r w : Nat)
    (accept : Program → String) : String := Id.run do
  let some (p, heap) := (instantiate 1000 program).toOption | return "instantiate"
  if !storeAt heap r w then return "store"
  return accept p

structure Request where
  model : Nat
  entry : String
  path : String
  offset : Bool
  deriving Lean.FromJson

def run (checks : Array Check) (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "expected a preflight request list")
  let requests ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let requests ← IO.ofExcept (Lean.fromJson? (α := Array Request) requests)
  for ⟨i, entry, path, offset⟩ in requests do
    let some check := checks[i]? | throw (IO.userError "unknown preflight model")
    let text ← IO.FS.readFile path
    let result := match JsCore.Parse.parseProgram [(entry, text)] with
      | none => "parse"
      | some program => check program offset
    IO.println result
  return 0
end Preflight

open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Sym AeneasJsCoreScalar
open JsCore.Scalar hiding Tree
