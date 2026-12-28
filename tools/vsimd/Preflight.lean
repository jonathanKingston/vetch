import Lean.Data.Json
import VsimdHex
import JsCoreParse

/-!
Diagnostic only. Run the newly generated Aeneas function on every byte once.
Interpret the original module and each edit on the same domain. A parser
failure or a missing entry point is a broken test, never a wrong value.
-/
open Aeneas Aeneas.Std JsCore

private def expected (x : Fin 256) : IO Nat :=
  match (HexModel.hex.unhex (U8.ofNatCore x.val x.isLt)).match with
  | .ok v => pure v.val
  | _ => throw (IO.userError s!"unhex failed at {x.val}")

def main (files : List String) : IO UInt32 := do
  let values ← (List.finRange 256).mapM expected
  for file in files do
    let some p := Parse.parseProgram [("vsimd", ← IO.FS.readFile file)]
      | throw (IO.userError "invalid lookup module")
    let mut differences := []
    for (v, x) in values.zipIdx do
      match callExport 350 p "vsimd" "unhex" [.num x] with
      | .ok (.num r, _) => if r != v then differences := x :: differences
      | .error .thrown => differences := x :: differences
      | _ => throw (IO.userError s!"unsupported lookup at {x}")
    IO.println (Lean.toJson differences.reverse).compress
  return 0
