import JsCoreParse

/- This IO driver is not trusted. It only fails fast when a module does not
parse, and writes a certificate whose every claim is rechecked by Lean's
kernel: that the exact bytes of every module parse under `JsCore.Parse`, that
the symbolic executor `JsCore.Sym.symExport` computes the scanner tree from the
`scan` export, and the model theorems that follow from the executor's
soundness theorem (`ScannerCheck`). No native_decide, new axiom, or externally
supplied proof is used.

usage: ValidateScannerJsMain.lean NAMESPACE CERTIFICATE.lean ENTRY (SPECIFIER FILE INCLUDE_PATH)+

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
  "/-- The `scan` export computes the scanner tree. -/\n" ++
  s!"theorem scan_computes : Computes program {e} := by decide_closed_kernel\n\n" ++
  "/-- For every byte chunk and `u32` state, the shipped module computes the\n" ++
  "    heading-marker state machine, or throws on heading-count overflow. -/\n" ++
  "theorem scan_implements_spec (bytes : List Nat) (phase headings : Nat)\n" ++
  "    (small : bytes.length ≤ u32Max) (isBytes : ∀ b ∈ bytes, b ≤ 255)\n" ++
  "    (validPhase : phase ≤ u32Max) (validHeadings : headings ≤ u32Max) :\n" ++
  s!"    Behaves program {e} bytes phase headings (ScannerJs.scanBytes bytes phase headings) :=\n" ++
  "  implements_spec scan_computes bytes phase headings small isBytes validPhase validHeadings\n\n" ++
  "/-- The shipped module implements the Aeneas model of `src/scanner.rs`. -/\n" ++
  "theorem scan_implements_model (chunk : Slice U8) (phase headings : U32)\n" ++
  "    (small : chunk.length ≤ U32.max) :\n" ++
  s!"    ModelRel program {e} chunk phase headings (MarkdownModel.scan chunk phase headings) :=\n" ++
  "  implements_model scan_computes chunk phase headings small\n\n" ++
  "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
  "theorem scan_rejects (inputs : List Input)\n" ++
  "    (bad : allOk (allocateAll [] inputs).2 (pad 3 (allocateAll [] inputs).1) [.bytes, .u32, .u32] = false) :\n" ++
  s!"    ∃ fuel, callExport fuel program {e} \"scan\" inputs = .error .thrown :=\n" ++
  "  rejects scan_computes inputs bad\n\n" ++
  "/-- With a valid phase and room for one heading per byte, the shipped module\n" ++
  "    returns normally with a phase in `0..=2`. -/\n" ++
  "theorem scan_bounded (chunk : Slice U8) (phase headings : U32)\n" ++
  "    (small : chunk.length ≤ U32.max) (valid : phase.val ≤ 2)\n" ++
  "    (room : headings.val + chunk.length ≤ U32.max) :\n" ++
  s!"    ∃ p h : Nat, p ≤ 2 ∧ Returns program {e} (ScannerValidation.bytesOf chunk) phase.val headings.val p h :=\n" ++
  "  bounded scan_computes chunk phase headings small valid room\n\n" ++
  "/-- Feeding each returned state into the next call, any chunking of a stream\n" ++
  "    gives the result of scanning the concatenated bytes. -/\n" ++
  "theorem stream_implements_spec (chunks : List (List Nat)) (phase headings : Nat)\n" ++
  "    (ok : ∀ c ∈ chunks, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255)\n" ++
  "    (validPhase : phase ≤ u32Max) (validHeadings : headings ≤ u32Max) :\n" ++
  s!"    Stream program {e} chunks phase headings (ScannerJs.scanBytes chunks.flatten phase headings) := by\n" ++
  "  rw [← ScannerSpec.scanChunks_flatten]\n" ++
  "  exact stream_spec scan_computes chunks phase headings ok validPhase validHeadings\n\n" ++
  "/-- From the initial state, the shipped module counts exactly the line-start\n" ++
  "    `# ` markers of the whole stream, however it is chunked. -/\n" ++
  "theorem stream_counts_markers (chunks : List (List Nat))\n" ++
  "    (ok : ∀ c ∈ chunks, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255) :\n" ++
  s!"    Stream program {e} chunks 0 0\n" ++
  "      (if ScannerSpec.markers true chunks.flatten ≤ u32Max then\n" ++
  "        some (ScannerSpec.endPhase 0 chunks.flatten, ScannerSpec.markers true chunks.flatten)\n" ++
  "      else none) :=\n" ++
  "  ScannerCheck.stream_counts_markers scan_computes chunks ok\n\n"

def theorems : List String :=
  ["scan_implements_spec", "scan_implements_model", "scan_rejects", "scan_bounded",
    "stream_implements_spec", "stream_counts_markers", "parses"]

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let ns :: output :: entry :: rest := args
    | throw (IO.userError "usage: ValidateScannerJsMain.lean NAMESPACE CERTIFICATE.lean ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let mut texts : List (String × String × String) := []
  for (spec, file, incl) in modules do
    texts := texts ++ [(spec, ← IO.FS.readFile file, incl)]
  if (JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t))).isNone then
    IO.eprintln "Scanner translation validation rejected the JavaScript modules: they do not parse as JsCore."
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
    "import JsCore.Reflect\nimport JsCoreDecide\nimport ScannerCheck\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n" ++
    -- A failed Computes proof must report the original kernel diagnostic.
    -- Re-evaluating it just to print the failure can exhaust runner memory.
    "set_option maxHeartbeats 50000\n\n" ++
    s!"namespace {ns}\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar ScannerCheck\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    sources ++
    "def modules : List (String × List Char) := [" ++ ", ".intercalate keyed ++ "]\n\n" ++
    certificateBody entry (", ".intercalate quoted) ++
    s!"end {ns}\n\n" ++
    String.join (theorems.map fun t => s!"#print axioms {ns}.{t}\n")
  IO.FS.writeFile output certificate
  IO.println "Scanner JavaScript parsed; generated certificate requires kernel checking."
  return 0
