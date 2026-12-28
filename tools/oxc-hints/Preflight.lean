import OxcHints.Funs
import JsCoreParse

/-! Diagnose the complete truth table and each branch mutation. -/
open Aeneas Aeneas.Std JsCore HintModel.branch_hints

def main (files : List String) : IO Unit := do
  for file in files do
    let some program := Parse.parseProgram [("hints", ← IO.FS.readFile file)]
      | throw (IO.userError "invalid branch-hint module")
    let mut differences := []
    for (symbol, model) in [("likely", likely), ("unlikely", unlikely)] do
      for x in [false, true] do
        let .ok expected := (model x).match
          | throw (IO.userError s!"unexpected Aeneas result at {symbol} {x}")
        let .ok (.bool observed, _) := callExport 350 program "hints" symbol [.bool x]
          | throw (IO.userError s!"unexpected JavaScript result at {symbol} {x}")
        if observed != expected then
          differences := s!"{symbol} {x}" :: differences
    IO.println s!"[{String.intercalate ", " differences.reverse}]"
