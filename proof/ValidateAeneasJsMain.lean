import JsCoreParse
import Lean.Data.Json

/- This IO driver is not trusted. For a unit compiled from Aeneas trees it
selects the exports whose Rust function takes `u32`, `bool` or byte-slice
arguments, returns a `u32`, a `bool` or a record, and whose tree uses only what
`AeneasJsCoreCheck.chkT` reads (scalar arithmetic, conditions, byte reads,
records, loops and calls to loops), and writes a certificate whose every claim
is rechecked by Lean's kernel:

* the exact bytes of every module parse under `JsCore.Parse`;
* the symbolic executor reads a tree from the export (`_computes`);
* the checker relates that tree to the tree the unit's artifact proves equal
  to the Rust function (`_checks`);
* the export agrees with the Rust function (`AeneasJsCoreCheck.export_agrees`,
  proved once for every tree the checker accepts), and refuses other inputs.

Exports outside that subset are listed, not certified. No proof in the
certificate is specific to the program.

With `--lax`, JavaScript `+` may stand for any checked Rust addition, and the
certificate then claims nothing about overflow. Without it (the default), `+`
is accepted only where a comparison the code has just made bounds the left
operand below `u32::MAX` and the right one is `1`, so overflow is still claimed
to throw everywhere.

usage: ValidateAeneasJsMain.lean [--lax] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json
         MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+ -/

open Lean

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

/-- Tags of the expressions `AeneasJsCoreCheck.readE` reads. -/
partial def exprOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] | .arr #[.str "literal", _]
  | .arr #[.str "boolean", _] | .arr #[.str "byte_literal", _] | .arr #[.str "unit"] => true
  | .arr #[.str "enum_literal", _, _] => true
  | .arr #[.str "not", a] => exprOk a
  | .arr #[.str "cast", .str t, a] => (t == "usize" || t == "u32" || t == "u8") && exprOk a
  | .arr #[.str "byte_slice_len", .arr #[.str "param", _]] => true
  | .arr #[.str "field", _, _, .arr #[.str "local", _]] => true
  | .arr #[.str t, a, b] =>
    ["less", "greater", "less_equal", "greater_equal", "equal", "different"].contains t &&
      exprOk a && exprOk b
  | _ => false

/-- A record literal whose fields are expressions or record literals. -/
partial def recordOk : Json → Bool
  | .arr #[.str "record", _, .arr es] => es.all recordOk
  | e => exprOk e

/-- A value `readR` reads: a record literal, an option or an expression. -/
def valueOk : Json → Bool
  | .arr #[.str "record", _, .arr es] => es.all recordOk
  | .arr #[.str "some", e] => exprOk e
  | .arr #[.str "none", _] => true
  | .arr #[.str "result_ok", _, e] | .arr #[.str "result_err", _, e] => exprOk e
  | e => exprOk e

mutual
/-- Tags of the loop steps `chkS` reads. -/
partial def stepOk : Json → Bool
  | .arr #[.str "continue", .arr es] => es.all exprOk
  | .arr #[.str "done", e] => valueOk e
  | .arr #[.str "branch", c, y, n] => exprOk c && stepOk y && stepOk n
  | .arr #[.str "bind", _, v, b] => boundOk v && stepOk b
  | .arr #[.str "panic"] => true
  | _ => false

/-- Tags of the bound values `chkB` reads. -/
partial def boundOk : Json → Bool
  | .arr #[.str "ret", e] => valueOk e
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] => exprOk a && exprOk b
  | .arr #[.str "byte_slice_get", .arr #[.str "param", _], i] => exprOk i
  | .arr #[.str "loop", _, _, .arr init, body] => init.all exprOk && stepOk body
  | .arr #[.str "call", .str _, .arr args] => args.all exprOk
  | .arr #[.str "branch", c, y, n] => exprOk c && boundOk y && boundOk n
  | _ => false
end

/-- Tags of the trees `chkT` reads. -/
partial def treeOk : Json → Bool
  | .arr #[.str "ret", e] => valueOk e
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] => exprOk a && exprOk b
  | .arr #[.str "branch", c, y, n] => exprOk c && treeOk y && treeOk n
  | .arr #[.str "bind", _, v, body] => boundOk v && treeOk body
  | .arr #[.str "panic"] => true
  | .arr #[.str "loop", _, _, .arr init, body] => init.all exprOk && stepOk body
  | .arr #[.str "call", .str _, .arr args] => args.all exprOk
  | .arr #[.str "match_option", .arr #[.str "local", _], n, s] => treeOk n && treeOk s
  | .arr #[.str "match_result", .arr #[.str "local", _], o, e] => treeOk o && treeOk e
  | .arr #[.str "match_enum", _, s, .arr arms] => exprOk s && arms.all fun
    | .arr #[_, t] => treeOk t
    | _ => false
  | _ => false

structure Param where
  ty : String     -- JsCore type
  lean : String   -- Lean binder type
  value : String  -- AeneasScalar value constructor
  bytes : Bool := false

def param? : Json → Option Param
  | .str "u32" => some ⟨".u32", "U32", "AeneasScalar.Value.uint", false⟩
  | .str "bool" => some ⟨".bool", "Bool", "AeneasScalar.Value.boolean", false⟩
  | .str "u8" => some ⟨".u8", "U8", "AeneasScalar.Value.byte", false⟩
  | .str "byte_slice" => some ⟨".bytes", "Slice U8", "AeneasScalar.Value.bytes", true⟩
  | _ => none

/-- How the artifact encodes a result, when the checker relates it. -/
def encoder? (art : String) (multi : Bool) : Json → Option String
  | .str "u32" => some "AeneasScalar.Value.uint"
  | .str "bool" => some "AeneasScalar.Value.boolean"
  | .str "u8" => some "AeneasScalar.Value.byte"
  | .str "unit" => some "AeneasScalar.Value.unit"
  | j => match j.getObjValAs? Nat "record", j.getObjValAs? Nat "enum", j.getObjValAs? String "option" with
    | .ok i, _, _ => if multi then some s!"{art}.encodeRecord{i}" else none
    | _, .ok i, _ => if multi then some s!"{art}.encodeEnum{i}" else none
    | _, _, .ok "u32" => some "(AeneasScalar.encodeOption AeneasScalar.Value.uint)"
    | _, _, .ok "bool" => some "(AeneasScalar.encodeOption AeneasScalar.Value.boolean)"
    | _, _, _ => none

def ident (index : Nat) (exported : String) : String :=
  s!"e{index}_{exported}".map fun c => if c.isAlphanum then c else '_'

def certificateFor (art : String) (multi : Bool) (depth : Nat) (entry exported callee : String) (index : Nat)
    (params : List Param) (enc : String) : String :=
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let program := if multi then s!"{art}.program{index}" else s!"{art}.program"
  let source := if multi then s!"{art}.source_eq{index}" else s!"{art}.source_eq"
  let names := (List.range params.length).map (s!"p{·}")
  let binders := " ".intercalate ((params.zip names).map fun (p, n) => s!"({n} : {p.lean})") ++
    String.join ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"\n    (small_{n} : ({n}.val.length : Int) ≤ u32Max)" else none)
  let smalls := ", ".intercalate ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"small_{n}" else none)
  let values := ", ".intercalate ((params.zip names).map fun (p, n) => s!"{p.value} {n}")
  let args := s!"([{values}].map AeneasJsCoreRead.input)"
  let tys := ", ".intercalate (params.map (·.ty))
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  let good := s!"(by simp [AeneasJsCoreRead.Good{if smalls.isEmpty then "" else ", " ++ smalls}])"
  let agrees := if multi then
      s!"  AeneasJsCoreCheck.export_agrees {id}_computes tab {art}.calls fns_ok {depth} {id}_checks [{values}]\n"
    else
      s!"  AeneasJsCoreCheck.export_agrees_single {id}_computes tab (fun _ => rfl) {depth} {id}_checks [{values}]\n"
  s!"/-- The tree the symbolic executor reads from the export `{exported}`. -/\n" ++
  s!"def {id}_tree : Tree := ((symExport 1000 program {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
  s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
  "  decide +kernel\n\n" ++
  s!"/-- The checker relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
  s!"theorem {id}_checks : AeneasJsCoreCheck.chkT tab (AeneasJsCoreCheck.calleeAt tab {depth})\n" ++
  s!"    (AeneasJsCoreCheck.params {params.length}) [] [] 0 {program} {id}_tree = true := by\n" ++
  "  decide +kernel\n\n" ++
  s!"/-- Calling `{exported}` returns what `{callee}` returns, and throws where it panics. -/\n" ++
  s!"theorem {id}_agrees {binders} :\n" ++
  s!"    (∀ r, {model} = .ok r →\n" ++
  s!"      ∃ fuel w h, callExport fuel program {e} {x} {args} = .ok (w, h) ∧\n" ++
  s!"        AeneasJsCoreCheck.Returns tab ({enc} r) w h) ∧\n" ++
  s!"    (∀ err, {model} = .fail err → AeneasJsCoreCheck.Claim tab.lax err →\n" ++
  s!"      ∃ fuel, callExport fuel program {e} {x} {args} = .error .thrown) :=\n" ++
  agrees ++
  s!"    {good} rfl {enc} ({source} " ++ " ".intercalate names ++ ")\n\n" ++
  "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
  s!"theorem {id}_rejects (inputs : List Input)\n" ++
  s!"    (bad : allOk (allocateAll [] inputs).2 (pad {params.length} (allocateAll [] inputs).1) [{tys}] = false) :\n" ++
  s!"    ∃ fuel, callExport fuel program {e} {x} inputs = .error .thrown :=\n" ++
  s!"  rejects_of {id}_computes inputs bad\n\n"

/-- The table of record field names, inlined callees and whether unchecked `+` is accepted. -/
def tableFor (art : String) (multi : Bool) (records : List (List String)) (functions : List (String × Nat))
    (lax : Bool) : String :=
  let names := String.join (records.zipIdx.map fun (fs, i) =>
    s!"    if i = {i} then some {reprStr fs} else\n")
  let fns := if multi then
      "  fns := fun f =>\n" ++ String.join (functions.map fun (f, i) =>
        s!"    if f = {reprStr f} then some {art}.program{i} else\n") ++ "    none\n"
    else "  fns := fun _ => none\n"
  "/-- Record field names, the functions calls may inline, and whether JavaScript `+`\n" ++
  "may stand for a checked Rust addition (then overflow is not claimed to throw). -/\n" ++
  "def tab : AeneasJsCoreCheck.Tab where\n" ++
  (if records.isEmpty then "  names := fun _ => none\n" else "  names := fun i =>\n" ++ names ++ "    none\n") ++
  fns ++
  s!"  lax := {lax}\n\n"

/-- Each inlined callee computes as its artifact tree. -/
def fnsOkFor (art : String) (functions : List (String × Nat × Nat)) : String :=
  let each := String.join (functions.map fun (f, i, arity) =>
    s!"theorem fn_ok{i} (vs : List AeneasScalar.Value) :\n" ++
    s!"    {art}.calls {reprStr f} vs = .fail .undef ∨\n" ++
    s!"      {art}.calls {reprStr f} vs = AeneasScalar.evalCalls {art}.calls vs [] {art}.program{i} := by\n" ++
    s!"  rw [{art}.calls_lookup{i}]; unfold {art}.callDecoder{i}; split\n" ++
    s!"  · exact .inr ({art}.source_eq{i}" ++ String.join ((List.range arity).map fun _ => " _") ++ ").symm\n" ++
    "  · exact .inl rfl\n\n")
  let cases := String.join (functions.map fun (f, i, _) =>
    s!"  by_cases h{i} : f = {reprStr f}\n" ++
    s!"  · subst h{i}; simp [tab] at h; subst h; exact fn_ok{i} vs\n")
  each ++
  s!"theorem fns_ok : AeneasJsCoreCheck.FnsOk tab {art}.calls := by\n" ++
  "  intro f t h vs\n" ++ cases ++
  "  simp [tab, " ++ ", ".intercalate (functions.map fun (_, i, _) => s!"h{i}") ++ "] at h\n\n"

def main (args : List String) : IO UInt32 := do
  let lax := args.head? == some "--lax"
  let args := if lax then args.drop 1 else args
  let ns :: output :: artModule :: artFile :: unitFile :: manifestFile :: entry :: rest := args
    | throw (IO.userError "usage: ValidateAeneasJsMain.lean [--lax] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let artText ← IO.FS.readFile artFile
  let multi := (artText.splitOn "namespace AeneasCallsArtifact").length > 1
  let art := if multi then "AeneasCallsArtifact" else "AeneasScalarArtifact"
  let unit ← IO.ofExcept (Json.parse (← IO.FS.readFile unitFile))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestFile))
  let functions ← IO.ofExcept (unit.getObjValAs? (Array Json) "functions")
  let exports ← IO.ofExcept (manifest.getObjValAs? (Array Json) "exports")
  let records : List (List String) := match unit.getObjValAs? (Array Json) "records" with
    | .ok rs => rs.toList.map fun r => match r.getObjValAs? (Array Json) "fields" with
      | .ok fs => fs.toList.filterMap fun f => (f.getObjValAs? String "name").toOption
      | .error _ => []
    | .error _ => []
  let mut callees : List (String × Nat × Nat) := []
  let mut i := 0
  for fn in functions do
    let name ← IO.ofExcept (fn.getObjValAs? String "name")
    let ps ← IO.ofExcept (fn.getObjValAs? (Array Json) "parameters")
    callees := callees ++ [(name, i, ps.size)]
    i := i + 1
  let mut texts : List (String × String × String) := []
  for (spec, file, incl) in modules do
    texts := texts ++ [(spec, ← IO.FS.readFile file, incl)]
  if (JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t))).isNone then
    IO.eprintln "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore."
    return 1
  let depth := functions.size
  let mut body := ""
  let mut certified : List String := []
  let mut skipped : List String := []
  let mut axioms : List String := []
  for ex in exports do
    let exported ← IO.ofExcept (ex.getObjValAs? String "name")
    let index ← IO.ofExcept (ex.getObjValAs? Nat "function")
    let some fn := functions[index]? | throw (IO.userError s!"export {exported} names a missing function")
    let callee ← IO.ofExcept (fn.getObjValAs? String "name")
    let ps ← IO.ofExcept (fn.getObjValAs? (Array Json) "parameters")
    let result ← IO.ofExcept (fn.getObjVal? "result")
    let tree ← IO.ofExcept (fn.getObjVal? "body")
    let params := ps.toList.filterMap param?
    if params.length != ps.size then
      skipped := skipped ++ [s!"{exported}: a parameter is not u32, u8, bool or a byte slice"]
    else if let some enc := encoder? art multi result then
      if !treeOk tree then
        skipped := skipped ++ [s!"{exported}: the tree uses something the checker does not cover yet"]
      else
        body := body ++ certificateFor art multi depth entry exported callee index params enc
        certified := certified ++ [exported]
        let id := ident index exported
        axioms := axioms ++ [s!"{id}_agrees", s!"{id}_rejects"]
    else
      skipped := skipped ++ [s!"{exported}: the result is not u32, u8, bool, unit, a record, a field-less enum or an option of u32 or bool"]
  let mut sources := ""
  let mut keyed : List String := []
  let mut k := 0
  for (spec, text, incl) in texts do
    sources := sources ++
      s!"def javascript{k} : String := " ++ reprStr text ++ "\n\n" ++
      s!"def characters{k} : List Char := " ++ reprStr text.toList ++ "\n\n" ++
      s!"theorem characters_match{k} : String.ofList characters{k} = javascript{k} := by rfl\n\n" ++
      "-- Independently read the browser artifact during elaboration.\n" ++
      s!"theorem bytes_match{k} : javascript{k} = include_str {reprStr incl} := by rfl\n\n"
    keyed := keyed ++ [s!"({reprStr spec}, characters{k})"]
    k := k + 1
  let skippedText := String.join (skipped.map fun s => s!"-- Not certified: {s}\n")
  let table := tableFor art multi records (callees.map fun (f, i, _) => (f, i)) lax
  let fnsOk := if multi && !certified.isEmpty then fnsOkFor art callees else ""
  let certificate :=
    s!"import JsCoreParse\nimport AeneasJsCoreCheck\nimport {artModule}\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n" ++
    -- A refuted `decide +kernel` makes the elaborator re-reduce the claim to word its error,
    -- which can exhaust memory; a heartbeat cap makes it fall back to the kernel error.
    "set_option maxHeartbeats 50000\n\n" ++
    s!"namespace {ns}\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    sources ++
    "def modules : List (String × List Char) := [" ++ ", ".intercalate keyed ++ "]\n\n" ++
    "/-- The program the shared JsCore parser reads from those bytes. -/\n" ++
    "def program : Program := (parseProgramChars modules).getD []\n\n" ++
    "theorem parses : parseProgramChars modules = some program :=\n" ++
    "  eq_some_getD (by decide +kernel)\n\n" ++
    skippedText ++ (if skipped.isEmpty then "" else "\n") ++
    table ++ fnsOk ++
    body ++
    s!"end {ns}\n" ++ String.join (axioms.map fun t => s!"#print axioms {ns}.{t}\n")
  IO.FS.writeFile output certificate
  IO.println s!"Aeneas exports certified: {certified.length} ({", ".intercalate certified}); not certified: {skipped.length}."
  for s in skipped do IO.println s!"  not certified: {s}"
  return 0
