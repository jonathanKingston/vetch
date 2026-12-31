import Lean.Data.Json
import Lean.Elab.Import

open Lean

def main (paths : List String) : IO Unit := do
  let mut rows := #[]
  for path in paths do
    let source ← IO.FS.readFile path
    let (header, _, messages) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext source path)
    if messages.hasErrors then
      throw (IO.userError s!"could not parse imports in {path}")
    let imports := Lean.Elab.headerToImports header
    let modules := imports.map fun dep =>
      let leaf := match dep.module with
      | .str _ leaf => leaf
      | .num _ leaf => toString leaf
      | .anonymous => ""
      (leaf, dep.module.toString)
    rows := rows.push (toJson modules)
  IO.println (Json.arr rows).compress
