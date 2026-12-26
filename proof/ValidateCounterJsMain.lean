import JsCoreParse

/- This IO driver is not trusted. It only fails fast when a module does not
parse, and writes a certificate whose every claim is rechecked by Lean's
kernel: that the exact bytes of every module parse under `JsCore.Parse`, that
the symbolic executor `JsCore.Sym.symExport` computes the tree Aeneas exported
for the counter model from both exports, and the model theorems that follow
from the executor's soundness theorem (`CounterSpec`). No native_decide, new
axiom, or externally supplied proof is used.

usage: ValidateCounterJsMain.lean NAMESPACE CERTIFICATE.lean ENTRY (SPECIFIER FILE INCLUDE_PATH)+

The first module is the entry module; the others are the modules it imports,
keyed by the exact import specifier. INCLUDE_PATH is the path the certificate
uses to read the file again during elaboration. -/

-- Quote each parsed module once. The kernel still proves that the exact input
-- characters parse to that program before the executor uses the quoted AST.
def certificateBody (entry quoted : String) : String :=
  let e := reprStr entry
  "/-- The program the shared JsCore parser reads from those bytes. -/\n" ++
  s!"def program : Program := [{quoted}]\n\n" ++
  "theorem parses : parseProgramChars modules = some program :=\n" ++
  "  by check_js_parse\n\n" ++
  "/-- Both exports compute the counter tree Aeneas exported for the Rust source. -/\n" ++
  s!"theorem update_computes : Computes program {e} \"update\" := by decide_closed_kernel\n\n" ++
  s!"theorem update_mut_computes : Computes program {e} \"update_mut\" := by decide_closed_kernel\n\n" ++
  "theorem update_implements_model (count : U32) (increment : Bool) :\n" ++
  "    Implements (CounterModel.update_count count increment)\n" ++
  s!"      (fun fuel => callExport fuel program {e} \"update\" [.num count.val, .bool increment]) :=\n" ++
  "  update_implements update_computes count increment\n\n" ++
  "theorem update_mut_implements_model (count : U32) (increment : Bool) :\n" ++
  "    Implements (CounterModel.update_mut count increment)\n" ++
  s!"      (fun fuel => callExport fuel program {e} \"update_mut\" [.num count.val, .bool increment]) :=\n" ++
  "  update_mut_implements update_mut_computes count increment\n\n" ++
  "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
  "theorem update_rejects (inputs : List Input)\n" ++
  "    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :\n" ++
  s!"    ∃ fuel, callExport fuel program {e} \"update\" inputs = .error .thrown :=\n" ++
  "  rejects update_computes inputs bad\n\n" ++
  "theorem update_mut_rejects (inputs : List Input)\n" ++
  "    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :\n" ++
  s!"    ∃ fuel, callExport fuel program {e} \"update_mut\" inputs = .error .thrown :=\n" ++
  "  rejects update_mut_computes inputs bad\n\n" ++
  "/-- The bound proved of the model, for the shipped bytes. -/\n" ++
  "theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :\n" ++
  "    ∃ n : U32, n.val ≤ 10 ∧ ∃ fuel h,\n" ++
  s!"      callExport fuel program {e} \"update_mut\" [.num count.val, .bool increment] = .ok (.num n.val, h) :=\n" ++
  "  CounterSpec.update_mut_bounded update_mut_computes count increment valid\n\n"

def axioms (ns : String) : String :=
  String.join (["update_implements_model", "update_mut_implements_model", "update_rejects",
    "update_mut_rejects", "update_mut_bounded", "parses"].map fun t => s!"#print axioms {ns}.{t}\n")

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let ns :: output :: entry :: rest := args
    | throw (IO.userError "usage: ValidateCounterJsMain.lean NAMESPACE CERTIFICATE.lean ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let mut texts : List (String × String × String) := []
  for (spec, file, incl) in modules do
    texts := texts ++ [(spec, ← IO.FS.readFile file, incl)]
  if (JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t))).isNone then
    IO.eprintln "Counter translation validation rejected the JavaScript modules: they do not parse as JsCore."
    return 1
  let mut sources := ""
  let mut keyed : List String := []
  let mut quoted : List String := []
  let mut i := 0
  for (spec, text, incl) in texts do
    sources := sources ++
      s!"def javascript{i} : String := " ++ reprStr text ++ "\n\n" ++
      s!"def characters{i} : List Char := " ++ reprStr text.toList ++ "\n\n" ++
      s!"theorem characters_match{i} : String.ofList characters{i} = javascript{i} := by rfl\n\n" ++
      "-- Independently read the browser artifact during elaboration.\n" ++
      s!"theorem bytes_match{i} : javascript{i} = include_str {reprStr incl} := by rfl\n\n"
    keyed := keyed ++ [s!"({reprStr spec}, characters{i})"]
    quoted := quoted ++ [s!"({reprStr spec}, jsCoreModule! javascript{i})"]
    i := i + 1
  let certificate :=
    "import JsCore.Reflect\nimport JsCoreDecide\nimport CounterSpec\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n" ++
    -- A failed Computes proof must report the original kernel diagnostic.
    -- Re-evaluating it just to print the failure can exhaust runner memory.
    "set_option maxHeartbeats 50000\n\n" ++
    s!"namespace {ns}\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar CounterSpec\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    sources ++
    "def modules : List (String × List Char) := [" ++ ", ".intercalate keyed ++ "]\n\n" ++
    certificateBody entry (", ".intercalate quoted) ++
    s!"end {ns}\n" ++ axioms ns
  IO.FS.writeFile output certificate
  IO.println "Counter JavaScript parsed; generated certificate requires kernel checking."
  return 0
