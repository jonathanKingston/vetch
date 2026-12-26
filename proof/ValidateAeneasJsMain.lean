import JsCoreParse
import JsCoreSym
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

For a unary String identity, the executable TextMove witness checks the
guard and exact return path directly. It proves agreement for Unicode scalar
sequences and rejection of missing or non-string inputs in JsCore.

Other exports are listed as uncertified. No proof in the
certificate is specific to the program.

With `--lax`, JavaScript `+` may stand for any checked Rust addition, and the
certificate then claims nothing about overflow. Without it (the default), `+`
is accepted only where a comparison the code has just made bounds the left
operand below `u32::MAX` and the right one is `1`, so overflow is still claimed
to throw everywhere.

With `--direct-kernel` the closed execution and translation goals use the
same decidable proof term, without a second evaluation for diagnostics.

With `--reflect-program`, strict closed-call certificates may prove several
exports of the same standalone module against one kernel-checked syntax tree.
It leaves the choice of execution and translation tactics unchanged.

usage: ValidateAeneasJsMain.lean [--lax] [--reflect-program] [--direct-kernel|--reflected-kernel] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json
         MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+ -/

open Lean

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

/-- A record place: a parameter, a local, or a field of one. -/
partial def placeOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] => true
  | .arr #[.str "field", _, _, b] => placeOk b
  | _ => false

/-- Tags of the expressions `AeneasJsCoreCheck.readE` reads. -/
partial def exprOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] | .arr #[.str "literal", _]
  | .arr #[.str "boolean", _] | .arr #[.str "byte_literal", _] | .arr #[.str "unit"] => true
  | .arr #[.str "u64_literal", _] => true
  | .arr #[.str "enum_literal", _, _] => true
  | .arr #[.str "not", a] | .arr #[.str "bit_not", a] | .arr #[.str "enum_tag", _, a] => exprOk a
  | .arr #[.str "cast", .str t, a] => (t == "usize" || t == "u32" || t == "u8" || t == "u64") && exprOk a
  | .arr #[.str "narrow_long", .str t, a] => (t == "u32" || t == "u8") && exprOk a
  | .arr #[.str "byte_slice_len", .arr #[.str "param", _]] => true
  | .arr #[.str "field", _, _, b] => placeOk b
  | .arr #[.str t, a, b] =>
    ["less", "greater", "less_equal", "greater_equal", "equal", "different", "bit_and", "bit_or", "bit_xor",
      "wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_shl", "wrapping_shr",
      "u64_less", "u64_greater", "u64_less_equal", "u64_greater_equal"].contains t &&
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
  | .arr #[.str "assert_fail"] => true
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] | .arr #[.str "div", a, b] | .arr #[.str "rem", a, b]
  | .arr #[.str "mul", a, b] =>
    exprOk a && exprOk b
  | .arr #[.str "byte_slice_get", .arr #[.str "param", _], i] => exprOk i
  | .arr #[.str "shl", a, b] | .arr #[.str "shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "u8_add", a, b] | .arr #[.str "u8_sub", a, b] | .arr #[.str "u8_mul", a, b]
  | .arr #[.str "u8_div", a, b] | .arr #[.str "u8_rem", a, b] => exprOk a && exprOk b
  | .arr #[.str "u64_add", a, b] | .arr #[.str "u64_sub", a, b] | .arr #[.str "u64_mul", a, b]
  | .arr #[.str "u64_wrapping_mul", a, b] | .arr #[.str "u64_xor", a, b]
  | .arr #[.str "u64_shl", a, b] | .arr #[.str "u64_shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "loop", _, _, .arr init, body] => init.all exprOk && stepOk body
  | .arr #[.str "call", .str _, .arr args] => args.all exprOk
  | .arr #[.str "branch", c, y, n] => exprOk c && boundOk y && boundOk n
  -- `format!`: displayed arguments, then the template applied to them.
  | .arr #[.str "u32_to_string", a] | .arr #[.str "bool_to_string", a] => exprOk a
  | .arr #[.str "i32_to_string", .arr #[.str "param", .num _]]
  | .arr #[.str "str_to_string", .arr #[.str "param", .num _]] => true
  | .arr #[.str "format", .arr _, .arr args] => args.all exprOk
  | _ => false
end

/-- Tags of the trees `chkT` reads. -/
partial def treeOk : Json → Bool
  | .arr #[.str "ret", e] => valueOk e
  | .arr #[.str "word_array_get", .arr es,
      .arr #[.str "cast", .str "usize", .arr #[.str "literal", n]]] =>
    es.all exprOk && n.getNat?.toOption.any (fun i => i < es.size && i < 2^32)
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] | .arr #[.str "div", a, b] | .arr #[.str "rem", a, b]
  | .arr #[.str "mul", a, b] =>
    exprOk a && exprOk b
  | .arr #[.str "shl", a, b] | .arr #[.str "shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "u8_add", a, b] | .arr #[.str "u8_sub", a, b] | .arr #[.str "u8_mul", a, b]
  | .arr #[.str "u8_div", a, b] | .arr #[.str "u8_rem", a, b] => exprOk a && exprOk b
  | .arr #[.str "u64_add", a, b] | .arr #[.str "u64_sub", a, b] | .arr #[.str "u64_mul", a, b]
  | .arr #[.str "u64_wrapping_mul", a, b] | .arr #[.str "u64_xor", a, b]
  | .arr #[.str "u64_shl", a, b] | .arr #[.str "u64_shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "u32_to_string", a] => exprOk a
  | .arr #[.str "i32_to_string", .arr #[.str "param", .num _]] => true
  -- `text.parse().unwrap_or(fallback)` of two parameters.
  | .arr #[.str "parse_or", .bool _, .arr #[.str "param", .num _], .arr #[.str "param", .num _]] => true
  -- `vec![a, b]` and `vec![v; n]` of `u32`.
  | .arr #[.str "vector_list", .str "u32", .arr es] => es.all exprOk
  | .arr #[.str "vector_repeat", .str "u32", a, b] => exprOk a && exprOk b
  | .arr #[.str "branch", c, y, n] => exprOk c && treeOk y && treeOk n
  | .arr #[.str "bind", _, v, body] => boundOk v && treeOk body
  | .arr #[.str "panic"] | .arr #[.str "assert_fail"] => true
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
  /-- A record parameter: its record id (passed as an object of its named fields). -/
  record : Option Nat := none
  /-- A payload enum parameter: its record id (passed as `{ $tag, key: field, … }`). -/
  pay : Option Nat := none
  /-- An `i32` parameter (passed as a number; read by `to_string` and `parse`). -/
  signed : Bool := false
  /-- A `&str` parameter (passed as a string; read by `format!` and `parse`). -/
  text : Bool := false

def param? : Json → Option Param
  | .str "u32" => some ⟨".u32", "U32", "AeneasScalar.Value.uint", false, none, none, false, false⟩
  | .str "bool" => some ⟨".bool", "Bool", "AeneasScalar.Value.boolean", false, none, none, false, false⟩
  | .str "u8" => some ⟨".u8", "U8", "AeneasScalar.Value.byte", false, none, none, false, false⟩
  | .str "u64" => some ⟨".u64", "U64", "AeneasScalar.Value.long", false, none, none, false, false⟩
  | .str "i32" => some { ty := ".i32", lean := "I32", value := "AeneasScalar.Value.signed", signed := true }
  | .str "str" => some { ty := ".text", lean := "Str", value := "AeneasScalar.Value.str", text := true }
  | .str "byte_slice" => some ⟨".bytes", "Slice U8", "AeneasScalar.Value.bytes", true, none, none, false, false⟩
  | _ => none

/-- A record parameter of `u32`/`bool` fields with distinct names (`records` holds
each record's name and its fields' names and types). -/
def recordParam? (art : String) (records : List (String × List (String × String))) : Json → Option Param
  | j => match j.getObjValAs? Nat "record" with
    | .ok id => match records[id]? with
      | some (name, fields) =>
        let fty : String → Option String
          | "u32" => some ".u32"
          | "bool" => some ".bool"
          | _ => none
        match fields.mapM fun (f, t) => (fty t).map fun t => s!"({reprStr f}, {t})" with
        | some fs => if fields.isEmpty || (fields.map (·.1)).eraseDups.length != fields.length then none
          else some ⟨s!".obj [{", ".intercalate fs}]", s!"_root_.{name}", s!"{art}.encodeRecord{id}", false, some id, none, false, false⟩
        | none => none
      | none => none
    | .error _ => none

/-- A payload enum parameter whose variants' fields are `u32`/`bool` (`views`
gives each payload enum record's variants with the slots their keys read). -/
def payParam? (art : String) (records : List (String × List (String × String)))
    (views : List (Nat × List (String × List (String × Nat)))) : Json → Option Param
  | j => match j.getObjValAs? Nat "record" with
    | .ok id => match records[id]?, views.lookup id with
      | some (name, fields), some variants =>
        let scalar (slot : Nat) := match fields[slot]? with
          | some (_, "u32") | some (_, "bool") => true
          | _ => false
        if variants.all (fun (_, keys) => keys.all fun (_, slot) => slot != 0 && scalar slot) then
          some { ty := s!"(AeneasJsCoreCheck.payTy tab {id})", lean := s!"_root_.{name}",
                 value := s!"{art}.encodeRecord{id}", pay := some id }
        else none
      | _, _ => none
    | .error _ => none

/-- The codec of a scalar `Result` payload. -/
def scalarEnc? : String → Option String
  | "u32" => some "AeneasScalar.Value.uint"
  | "bool" => some "AeneasScalar.Value.boolean"
  | "u8" => some "AeneasScalar.Value.byte"
  | "u64" => some "AeneasScalar.Value.long"
  | _ => none

/-- How the artifact encodes a result, when the checker relates it. -/
def encoder? (art : String) (multi : Bool) : Json → Option String
  | .str "u32" => some "AeneasScalar.Value.uint"
  | .str "bool" => some "AeneasScalar.Value.boolean"
  | .str "u8" => some "AeneasScalar.Value.byte"
  | .str "u64" => some "AeneasScalar.Value.long"
  | .str "unit" => some "AeneasScalar.Value.unit"
  | .str "string" => some "AeneasScalar.Value.string"
  | .str "i32" => some "AeneasScalar.Value.signed"
  | j => if (j.getObjValAs? String "vector").toOption == some "u32" then
      some "(AeneasScalar.encodeVector .u32 AeneasScalar.Value.uint)" else
    match j.getObjValAs? (Array String) "result" with
    | .ok #[ok, err] => match scalarEnc? ok, scalarEnc? err with
      | some a, some b => some s!"(AeneasScalar.encodeResult {a} {b})"
      | _, _ => none
    | _ => match j.getObjValAs? Nat "record", j.getObjValAs? Nat "enum", j.getObjValAs? String "option" with
      | .ok i, _, _ => if multi then some s!"{art}.encodeRecord{i}" else none
      | _, .ok i, _ => if multi then some s!"{art}.encodeEnum{i}" else none
      | _, _, .ok "u32" => some "(AeneasScalar.encodeOption AeneasScalar.Value.uint)"
      | _, _, .ok "bool" => some "(AeneasScalar.encodeOption AeneasScalar.Value.boolean)"
      | _, _, _ => none

def ident (index : Nat) (exported : String) : String :=
  s!"e{index}_{exported}".map fun c => if c.isAlphanum then c else '_'

private def simpleIdentifier (n : String) : Bool :=
  match n.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')

/-- The same functional result can describe two exchange orders, a fresh
    product or a returned state. Take the ordered write hint only from the
    selected original LLBC body. The Rust reader checks the loan, exact
    assignments and bindings. This driver is outside the trusted proof. -/
private def writeHint? (manifest : Json) (callee : String) : Option (List Nat) := do
  let [_,fn] := callee.splitOn "." | none
  let artifacts ← (manifest.getObjVal? "source_artifacts").toOption
  let raw ← (artifacts.getObjValAs? String "llbc").toOption
  let llbc ← (Json.parse raw).toOption
  let source ← (llbc.getObjVal? "translated").toOption
  let crate ← (source.getObjValAs? String "crate_name").toOption
  let decls ← (source.getObjValAs? (Array Json) "fun_decls").toOption
  let ident := fun (s : String) => Json.mkObj [("Ident",.arr #[.str s, toJson (0 : Nat)])]
  let part := fun (parent : Json) (s : String) =>
    Json.mkObj [("Untagged", Json.mkObj [("parent", parent), ("elem", ident s)])]
  let functions := decls.toList.filterMap (fun slot => (slot.getObjVal? "Ok").toOption)
  let [decl] := functions.filter (fun d =>
    ((d.getObjVal? "item_meta").bind (·.getObjVal? "name")).toOption ==
      some (part (part .null crate) fn)) | none
  let body ← (decl.getObjVal? "body").toOption
  let structured ← (body.getObjVal? "Structured").toOption
  let block ← (structured.getObjVal? "body").toOption
  let stmts ← (block.getObjValAs? (Array Json) "statements").toOption
  let mut order := []
  for stmt in stmts do
    let kind ← (stmt.getObjVal? "kind").toOption
    if let .ok (.arr #[lhs,_]) := kind.getObjVal? "Assign" then
      let target ← (lhs.getObjVal? "kind").toOption
      if let .ok (.arr #[_,last]) := target.getObjVal? "Projection" then
        let .arr #[.null,field] ← (last.getObjVal? "Field").toOption | none
        order := order ++ [← field.getNat?.toOption]
  return order

/-- Generate an exact wrapper, write schedule, return value and heap
    theorem for the checked two-field plans. Select by source roles only.
    A parser or kernel failure is never a successful negative control. -/
private def storesFor? (art entry exported callee : String) (index : Nat)
    (unit manifest : Json) (ps : Array Json) (result tree : Json) (direct : Bool) :
    Option (String × List String) := do
  let .arr #[.str "ret",expr] := tree | none
  let some row := ps[0]? | none
  let i ← (row.getObjValAs? Nat "record").toOption
  let target ← (unit.getObjVal? "source_target").toOption
  guard ((target.getObjValAs? Nat "pointer_bytes").toOption == some 8)
  let records ← (unit.getObjValAs? (Array Json) "records").toOption
  let record ← records[i]?
  let ty ← (record.getObjValAs? String "name").toOption
  let #[fst,snd] ← (record.getObjValAs? (Array Json) "fields").toOption | none
  let x ← (fst.getObjValAs? String "name").toOption
  let y ← (snd.getObjValAs? String "name").toOption
  guard (simpleIdentifier x && simpleIdentifier y && x != y &&
    (callee.splitOn ".").all simpleIdentifier && (ty.splitOn ".").all simpleIdentifier &&
    (fst.getObjValAs? String "ty").toOption == some "u32")
  let tail ← (snd.getObjValAs? String "ty").toOption
  let writes ← writeHint? manifest callee
  let param := fun (n : Nat) => Json.arr #[.str "param",toJson n]
  let field := fun (n k : Nat) => Json.arr #[.str "field",toJson i,toJson k,param n]
  let pair := fun (a b : Json) => Json.arr #[.str "record",toJson i,.arr #[a,b]]
  let id := ident index exported
  let layout := id ++ "_layout"
  let path := reprStr entry
  let key := reprStr exported
  let words := s!"(AeneasJsCoreFields.row p0.{x} p0.{y})"
  let scalar := "(AeneasJsCoreFields.row p1 p1)"
  let flagged := fun (p : String) =>
    s!"(⟨{p}.{x}.val, {p}.{y}, AeneasJsCoreSound.u32_bounds {p}.{x}⟩ : Store.Flagged)"
  let (edit,argument,encoded,rcv,res,inputs,output,extra) ←
    if ps == #[row] && tail == "u32" && result == row && expr == param 0 && writes.isEmpty then
      some ("transfer","",s!".record {i} [.uint p0.{x},.uint p0.{y}]",words,"",
        s!"[{words}.input {layout}]",s!"(.ref 0,[{words}.obj {layout}])","")
    else if ps == #[row] && tail == "u32" && result == row && expr == pair (field 0 1) (field 0 0) then do
      let val := s!".record {i} [.uint p0.{y},.uint p0.{x}]"
      let dst := s!"(Store.swap {words}).obj {layout}"
      match writes with
      | [] => some ("fresh","",val,words,"",s!"[{words}.input {layout}]",
          s!"(.ref 2,[{words}.obj {layout},RecordReturn.packed {words},{dst}])","")
      | [0,1] | [1,0] =>
        some ("exchange","",val,words,"",s!"[{words}.input {layout}]",
          s!"(.undef,[{dst}])",if writes == [1,0] then " true" else " false")
      | _ => none
    else if ps == #[row,.str "u32"] && tail == "u32" then do
      let args := s!"[{words}.input {layout},.num p1.val]"
      let after := s!"(Store.replace {words} {scalar}).obj {layout}"
      if result == row && writes == [0] && expr == pair (param 1) (field 0 1) then
        some ("put"," (p1 : U32)",s!".record {i} [.uint p1,.uint p0.{y}]",words,scalar,args,
          s!"(.undef,[{after}])","")
      else if result == .str "u32" && expr == param 1 then
        match writes with
        | [0] => some ("reload"," (p1 : U32)",".uint p1",words,scalar,args,
            s!"(.num p1.val,[{after}])","")
        | [] => some ("argument"," (p1 : U32)",".uint p1",words,scalar,args,
            s!"(.num p1.val,[{words}.obj {layout}])","")
        | _ => none
      else none
    else if tail == "bool" && result == row then do
      let a := flagged "p0"
      let b := flagged "p1"
      if ps == #[row,.str "u32"] && writes == [0] && expr == pair (param 1) (field 0 1) then
        some ("putFlag"," (p1 : U32)",s!".record {i} [.uint p1,.boolean p0.{y}]",a,scalar,
          s!"[{a}.input {layout},.num p1.val]",s!"(.undef,[(Flagged.replace {a} {scalar}).obj {layout}])","")
      else if ps == #[row] && writes == [1] &&
          expr == pair (field 0 0) (.arr #[.str "not",field 0 1]) then
        some ("toggle","",s!".record {i} [.uint p0.{x},.boolean (!p0.{y})]",a,"",
          s!"[{a}.input {layout}]",s!"(.undef,[(Store.toggle {a}).obj {layout}])","")
      else if ps == #[row,row] && writes == [0] && expr == pair (field 1 0) (field 0 1) then
        some ("copy",s!" (p1 : _root_.{ty})",s!".record {i} [.uint p1.{x},.boolean p0.{y}]",a,b,
          s!"[{a}.input {layout},{b}.input {layout}]",
          s!"(.undef,[(Store.copy {a} {b}).obj {layout},{b}.obj {layout}])","")
      else none
    else none
  let model := if edit == "fresh" || edit == "argument" || edit == "transfer" then "RecordReturn" else "Store"
  let kind := if extra.isEmpty then "." ++ edit else "(." ++ edit ++ extra ++ ")"
  let fuel := if model == "Store" then 44 else 42
  let form := if edit == "copy" then "across" else if res.isEmpty then "same" else "scalar"
  let validation := if edit == "putFlag" then s!"Flagged.validatesPut program {path} {key} {layout}"
    else s!"{model}.validates program {path} {key} {layout} {kind}"
  let agreement := if edit == "putFlag" then "Flagged.stablePut" else s!"{model}.stable_{edit}"
  let denial := if edit == "putFlag" then s!"Flagged.deniesPut (s := {layout})"
    else s!"{model}.denies (s := {layout}) ({if model == "Store" then "edit" else "kind"} := {kind})"
  let guardName := if model == "Store" then
      s!"Store.accepted {layout} .{if tail == "bool" then "flag" else "word"}"
    else s!"RecordEntry.accepted {layout}"
  let encoder := if result == row then s!"{art}.encodeRecord{i}" else "AeneasScalar.Value.uint"
  let arg := if argument.isEmpty then "" else " p1"
  let tactic := if direct then "decide_closed_kernel" else "decide +kernel"
  let proof :=
    s!"def {layout} : RecordGuard.Layout := ⟨{reprStr x},{reprStr y},by decide +kernel,by decide +kernel⟩\n\n" ++
    s!"def {id}_valid : Bool := {validation}\n\n" ++
    s!"theorem {id}_record :\n    {id}_valid = true := by\n  {tactic}\n\n" ++
    s!"theorem {id}_agrees (p0 : _root_.{ty}){argument} :\n" ++
    s!"    ((do return {encoder} (← _root_.{callee} p0{arg})) : Result AeneasScalar.Value) = .ok ({encoded}) ∧\n" ++
    s!"    callExport {fuel} program {path} {key} {inputs} = .ok {output} := by\n" ++
    s!"  refine ⟨({art}.source_eq{index} p0{arg}).symm.trans ?_, ?_⟩\n" ++
    s!"  · simp [{art}.program{index}, AeneasScalar.evalCalls, AeneasScalar.evalExpr, {art}.encodeRecord{i}]\n" ++
    s!"  · exact {agreement} (s := {layout}) {id}_record {rcv}{if res.isEmpty then "" else " " ++ res}\n\n" ++
    s!"theorem {id}_rejects (inputs : List Input) (bad : {guardName} .{form} inputs = false) :\n" ++
    s!"    callExport {fuel} program {path} {key} inputs = .error .thrown :=\n" ++
    s!"  {denial} {id}_record inputs bad\n\n"
  let claims := [s!"{id}_agrees",s!"{id}_rejects"]
  if edit != "copy" then return (proof,claims)
  let shared :=
    s!"theorem {id}_shared (p0 : _root_.{ty}) :\n" ++
    s!"    ∃ n, RecordEntry.boundTo program {path} {key} n = true ∧\n" ++
    s!"      callFunction 44 program {path} n [.ref 0,.ref 0] [{rcv}.obj {layout}] = .ok (.undef,[{rcv}.obj {layout}]) :=\n" ++
    s!"  Store.shared_copy (s := {layout}) {id}_record {rcv}\n\n"
  return (proof ++ shared,claims ++ [s!"{id}_shared"])

/-- Resolve layouts by the IDs in the selected function. A root alone can
    number its records differently from the same root in a larger unit. -/
private def pathRow? (rows : Array Json) (i : Nat) (field : Json) :
    Option (String × String × String) := do
  let row ← rows[i]?
  let ty ← (row.getObjValAs? String "name").toOption
  let #[fst,snd] ← (row.getObjValAs? (Array Json) "fields").toOption | none
  let x ← (fst.getObjValAs? String "name").toOption
  let y ← (snd.getObjValAs? String "name").toOption
  guard ((ty.splitOn ".").all simpleIdentifier && simpleIdentifier x && simpleIdentifier y &&
    x != y && #[fst,snd].all (fun f => (f.getObjVal? "ty").toOption == some field))
  return (ty,x,y)

private def pathProof? (parsed : JsCore.Program) (art entry exported callee : String) (index : Nat) (unit : Json)
    (ps : Array Json) (result tree : Json) (direct : Bool) : Option (String × List String) := do
  guard (result == .str "u32" && (callee.splitOn ".").all simpleIdentifier)
  let rows ← (unit.getObjValAs? (Array Json) "records").toOption
  let first ← ps[0]?
  let i ← (first.getObjValAs? Nat "record").toOption
  let id := ident index exported
  let path := reprStr entry
  let key := reprStr exported
  let tactic := if direct then "decide_closed_kernel" else "decide +kernel"
  let layout := fun (name x y : String) =>
    s!"def {name} : RecordGuard.Layout := ⟨{reprStr x},{reprStr y},by decide +kernel,by decide +kernel⟩\n"
  let validation := fun (term : String) =>
    s!"def {id}_valid : Bool := {term}\n\ntheorem {id}_record :\n    {id}_valid = true := by\n  {tactic}\n\n"
  let claims := [s!"{id}_agrees",s!"{id}_rejects"]
  let parent := id ++ "_parent"
  let leaf := id ++ "_leaf"
  let param := fun (n : Nat) => Json.arr #[.str "param",toJson n]
  let field := fun (row n : Nat) (v : Json) => Json.arr #[.str "field",toJson row,toJson n,v]
  let row := Json.mkObj [("record",toJson i)]
  -- A live entry binds one local before calling its unary worker. Leave
  -- the initializer to the proof so bypassing the decoder fails the same
  -- claim. The kernel rechecks each resolved body against the exact bytes.
  if ps == #[row] && (unit.getObjVal? "source_target").isOk == false then
    let (ty,x,y) ← pathRow? rows i (.str "u32")
    let which ← if tree == .arr #[.str "ret",field i 0 (param 0)] then some false
      else if tree == .arr #[.str "ret",field i 1 (param 0)] then some true else none
    let m ← parsed.lookup entry
    let (fn,_) ← m.exports.find? (·.2 == exported)
    let entryFn ← m.function? fn
    let [.decl _ [(_,some _)], .ret (some (.call _ [_]))] := entryFn.body | none
    let proof := layout leaf x y ++
      validation s!"RecordProjection.validates program {path} {key} {leaf} {which}" ++
      s!"theorem {id}_agrees (p0 : _root_.{ty}) :\n" ++
      s!"    AeneasJsCoreFields.Agrees (_root_.{callee} p0)\n" ++
      s!"      (callExport 42 program {path} {key} [(AeneasJsCoreFields.row p0.{x} p0.{y}).input {leaf}]) :=\n" ++
      s!"  AeneasJsCorePaths.project {id}_record p0.{x} p0.{y} ({art}.source_eq{index} p0) (by\n" ++
      s!"    simp [{art}.program{index}, {art}.encodeRecord{i}, AeneasScalar.evalCalls,\n" ++
      "      AeneasScalar.evalExpr, AeneasJsCoreFields.pick])\n\n" ++
      s!"theorem {id}_rejects (inputs : List Input) (bad : RecordEntry.accepted {leaf} .same inputs = false) :\n" ++
      s!"    callExport 42 program {path} {key} inputs = .error .thrown :=\n" ++
      s!"  RecordProjection.denies {id}_record inputs bad\n\n"
    return (proof,claims)
  let target ← (unit.getObjVal? "source_target").toOption
  guard ((target.getObjValAs? Nat "pointer_bytes").toOption == some 8)
  if ps == #[row,.str "bool"] then
    let (ty,x,y) ← pathRow? rows i (.str "u32")
    let .arr #[.str "branch",test,yArm,nArm] := tree | none
    guard (test == param 1)
    let which := fun (a : Json) =>
      if a == .arr #[.str "ret",field i 0 (param 0)] then some false
      else if a == .arr #[.str "ret",field i 1 (param 0)] then some true else none
    let yes ← which yArm
    let no ← which nArm
    guard (yes != no)
    let proof := layout leaf x y ++
      validation s!"RecordChoice.validates program {path} {key} {leaf} {yes} {no}" ++
      s!"theorem {id}_agrees (p0 : _root_.{ty}) (p1 : Bool) :\n" ++
      s!"    AeneasJsCoreFields.Agrees (_root_.{callee} p0 p1)\n" ++
      s!"      (callExport 42 program {path} {key} [(AeneasJsCoreFields.row p0.{x} p0.{y}).input {leaf},.bool p1]) :=\n" ++
      s!"  AeneasJsCorePaths.choice {id}_record p0.{x} p0.{y} p1 ({art}.source_eq{index} p0 p1) (by\n" ++
      s!"    cases p1 <;> simp [{art}.program{index}, {art}.encodeRecord{i}, AeneasScalar.evalCalls,\n" ++
      "      AeneasScalar.evalCondition, AeneasScalar.evalExpr, AeneasJsCoreFields.pick])\n\n" ++
      s!"theorem {id}_rejects (inputs : List Input) (bad : RecordChoice.accepted {leaf} inputs = false) :\n" ++
      s!"    callExport 42 program {path} {key} inputs = .error .thrown :=\n" ++
      s!"  RecordChoice.denies {id}_record inputs bad\n\n"
    return (proof,claims)
  guard (ps == #[row] && rows.size == 2 && i < 2)
  let j := 1 - i
  let (ty,a,b) ← pathRow? rows i (Json.mkObj [("record",toJson j)])
  let (_,x,y) ← pathRow? rows j (.str "u32")
  let .arr #[.str op,l,r] := tree | none
  guard (op == "add" || op == "sub")
  let projection := fun (expr : Json) => do
    let .arr #[.str "field",_,_,base] := expr | none
    let side ← if base == field i 0 (param 0) then some false
      else if base == field i 1 (param 0) then some true else none
    let last ← if expr == field j 0 base then some false
      else if expr == field j 1 base then some true else none
    return (side,last)
  let (flip,left) ← projection l
  let (other,right) ← projection r
  guard (flip != other)
  let terms := s!"p0.{a}.{x} p0.{a}.{y} p0.{b}.{x} p0.{b}.{y}"
  let proof := layout parent a b ++ layout leaf x y ++
    validation s!"RecordPaths.validates program {path} {key} {parent} {leaf} ⟨{flip},{left},{right}⟩ .{op}" ++
    s!"theorem {id}_agrees (p0 : _root_.{ty}) :\n" ++
    s!"    AeneasJsCoreFields.Agrees (_root_.{callee} p0)\n" ++
    s!"      (callExport 49 program {path} {key} [RecordPaths.arg {parent} {leaf}\n" ++
    s!"        (AeneasJsCoreFields.row p0.{a}.{x} p0.{a}.{y}) (AeneasJsCoreFields.row p0.{b}.{x} p0.{b}.{y})]) :=\n" ++
    s!"  AeneasJsCorePaths.nested {id}_record {terms} ({art}.source_eq{index} p0) (by\n" ++
    s!"    simp [{art}.program{index}, {art}.encodeRecord{i}, {art}.encodeRecord{j}, AeneasScalar.evalCalls,\n" ++
    "      AeneasScalar.evalExpr, AeneasJsCorePaths.get, AeneasJsCoreFields.operation, AeneasJsCoreFields.pick])\n\n" ++
    s!"theorem {id}_rejects (inputs : List Input) (bad : RecordPaths.accepted {parent} {leaf} inputs = false) :\n" ++
    s!"    callExport 49 program {path} {key} inputs = .error .thrown :=\n" ++
    s!"  RecordPaths.denies {id}_record inputs bad\n\n"
  return (proof,claims)

/-- Select exactly the two-word source shape and its operand positions.
    The generated proof must resolve the decoder, observer(s), helper and
    public entry from the exact JS, then reduce the current source equation. -/
def recordFor? (art entry exported callee : String) (index : Nat) (unit : Json)
    (ps : Array Json) (result tree : Json) (direct : Bool) : Option (String × List String) := do
  guard (result == .str "u32" && (callee.splitOn ".").all simpleIdentifier)
  let target ← (unit.getObjVal? "source_target").toOption
  guard ((target.getObjValAs? Nat "pointer_bytes").toOption == some 8)
  let #[row] ← (unit.getObjValAs? (Array Json) "records").toOption | none
  let ty ← (row.getObjValAs? String "name").toOption
  guard ((ty.splitOn ".").all simpleIdentifier)
  let #[fst,snd] ← (row.getObjValAs? (Array Json) "fields").toOption | none
  let x ← (fst.getObjValAs? String "name").toOption
  let y ← (snd.getObjValAs? String "name").toOption
  let tail ← (snd.getObjValAs? String "ty").toOption
  guard (simpleIdentifier x && simpleIdentifier y && x != y &&
    (fst.getObjValAs? String "ty").toOption == some "u32" && (tail == "u32" || tail == "bool"))
  let .arr #[.str op,a,b] := tree | none
  guard (op == "add" || op == "sub")
  let record := Json.mkObj [("record",toJson (0 : Nat))]
  let field := fun (n i : Nat) =>
    Json.arr #[.str "field",toJson (0 : Nat),toJson i,.arr #[.str "param",toJson n]]
  let operand := fun (t : Json) (n : Nat) =>
    if t == field n 0 then some false else if t == field n 1 then some true else none
  let l ← operand a 0
  let (kind,r,additional,arguments,values) ←
    if ps == #[record] then do
      let right ← operand b 0
      guard (l != right)
      some ("same",right,"","",s!"p0.{x} p0.{y}")
    else if ps == #[record,record] then do
      let right ← operand b 1
      some ("across",right,s!" (p1 : _root_.{ty})"," p1",s!"p1.{x} p1.{y}")
    else if ps == #[record,.str "u32"] && b == .arr #[.str "param",toJson (1 : Nat)] then
      some ("scalar",false," (p1 : U32)"," p1","p1 p1")
    else none
  let id := ident index exported
  let path := reprStr entry
  let key := reprStr exported
  let layout := id ++ "_layout"
  let tactic := if direct then "decide_closed_kernel" else "decide +kernel"
  if tail == "bool" then
    guard (kind == "across" && !l && !r)
    let flag := fun (v : String) =>
      s!"(⟨{v}.{x}.val, {v}.{y}, AeneasJsCoreSound.u32_bounds {v}.{x}⟩ : Store.Flagged)"
    let first := flag "p0"
    let second := flag "p1"
    let relate := fun (v heap : String) =>
      s!"  apply AeneasJsCoreFields.agrees_answer .{op} p0.{x} {v}.{x} {heap}\n" ++
      s!"  refine Eq.trans ?_ ({art}.source_eq{index} p0 {v})\n" ++
      s!"  simp [{art}.program{index}, AeneasScalar.evalCalls, AeneasScalar.evalExpr, {art}.encodeRecord0,\n" ++
      "    AeneasJsCoreFields.operation]\n\n"
    let proof :=
      s!"def {layout} : RecordGuard.Layout := ⟨{reprStr x},{reprStr y},by decide +kernel,by decide +kernel⟩\n\n" ++
      s!"def {id}_valid : Bool := Flagged.validates program {path} {key} {layout} .{op}\n\n" ++
      s!"theorem {id}_record :\n    {id}_valid = true := by\n  {tactic}\n\n" ++
      s!"theorem {id}_agrees (p0 p1 : _root_.{ty}) :\n" ++
      s!"    AeneasJsCoreFields.Agrees (_root_.{callee} p0 p1)\n" ++
      s!"      (callExport 43 program {path} {key} [{first}.input {layout},{second}.input {layout}]) := by\n" ++
      s!"  rw [Flagged.stable (s := {layout}) (op := .{op}) {id}_record {first} {second}]\n" ++
      relate "p1" s!"[{first}.obj {layout},{second}.obj {layout}]" ++
      s!"theorem {id}_rejects (inputs : List Input) (bad : Store.accepted {layout} .flag .across inputs = false) :\n" ++
      s!"    callExport 43 program {path} {key} inputs = .error .thrown :=\n" ++
      s!"  Flagged.denies (s := {layout}) (op := .{op}) {id}_record inputs bad\n\n" ++
      s!"theorem {id}_shared (p0 : _root_.{ty}) :\n" ++
      s!"    ∃ n, RecordEntry.boundTo program {path} {key} n = true ∧\n" ++
      s!"      AeneasJsCoreFields.Agrees (_root_.{callee} p0 p0)\n" ++
      s!"        (callFunction 43 program {path} n [.ref 0,.ref 0] [{first}.obj {layout}]) := by\n" ++
      s!"  obtain ⟨n,found,run⟩ := Flagged.shared (s := {layout}) (op := .{op}) {id}_record {first}\n" ++
      "  refine ⟨n,found,?_⟩\n  rw [run]\n" ++
      relate "p0" s!"[{first}.obj {layout}]"
    return (proof,[s!"{id}_agrees",s!"{id}_rejects",s!"{id}_shared"])
  let first := s!"(AeneasJsCoreFields.row p0.{x} p0.{y})"
  let last := s!"(AeneasJsCoreFields.row {values})"
  let proof := s!"def {layout} : RecordGuard.Layout := ⟨{reprStr x},{reprStr y},by decide +kernel,by decide +kernel⟩\n\n" ++
    s!"def {id}_valid : Bool := RecordEntry.validates program {path} {key} {layout} .{kind}\n" ++
    s!"  (RecordEntry.key {layout} {l}) (RecordEntry.key {layout} {r}) .{op}\n\n" ++
    s!"theorem {id}_record :\n    {id}_valid = true := by\n  {tactic}\n\n" ++
    s!"theorem {id}_agrees (p0 : _root_.{ty}){additional} :\n" ++
    s!"    AeneasJsCoreFields.Agrees (_root_.{callee} p0{arguments})\n" ++
    s!"      (callExport (RecordEntry.fuel .{kind}) program {path} {key}\n" ++
    s!"        (RecordEntry.arguments {layout} {first} {last} .{kind})) :=\n" ++
    s!"  AeneasJsCoreFields.agrees (s := {layout}) (form := .{kind}) (op := .{op})\n" ++
    s!"    {l} {r} {id}_record p0.{x} p0.{y} {values} ({art}.source_eq{index} p0{arguments}) (by\n      simp [{art}.program{index}, AeneasScalar.evalCalls, AeneasScalar.evalExpr, {art}.encodeRecord0,\n        AeneasJsCoreFields.operation, AeneasJsCoreFields.rhs, AeneasJsCoreFields.pick])\n\n" ++
    s!"theorem {id}_rejects (inputs : List Input)\n" ++
    s!"    (bad : RecordEntry.accepted {layout} .{kind} inputs = false) :\n" ++
    s!"    callExport (RecordEntry.fuel .{kind}) program {path} {key} inputs = .error .thrown :=\n" ++
    s!"  RecordEntry.denies (k := RecordEntry.key {layout} {l}) (l := RecordEntry.key {layout} {r})\n" ++
    s!"    (op := .{op}) {id}_record inputs bad\n\n"
  let claims := [s!"{id}_agrees", s!"{id}_rejects"]
  if kind != "across" then return (proof,claims)
  let aliasProof :=
    s!"theorem {id}_shared (p0 : _root_.{ty}) :\n" ++
    s!"    ∃ n, RecordEntry.boundTo program {path} {key} n = true ∧\n" ++
    s!"      AeneasJsCoreFields.Agrees (_root_.{callee} p0 p0)\n" ++
    s!"        (callFunction (RecordEntry.fuel .across) program {path} n [.ref 0, .ref 0]\n" ++
    s!"          [{first}.obj {layout}]) :=\n" ++
    s!"  AeneasJsCoreFields.agrees_shared (s := {layout}) (op := .{op})\n" ++
    s!"    {l} {r} {id}_record p0.{x} p0.{y} ({art}.source_eq{index} p0 p0) (by\n      simp [{art}.program{index}, AeneasScalar.evalCalls, AeneasScalar.evalExpr, {art}.encodeRecord0,\n        AeneasJsCoreFields.operation, AeneasJsCoreFields.pick])\n\n"
  return (proof ++ aliasProof,claims ++ [s!"{id}_shared"])

def certificateFor (art : String) (multi : Bool) (depth : Nat) (entry exported callee : String) (index : Nat)
    (params : List Param) (enc : String) (direct : Bool) (preflight : Bool := false)
    (bound : Option Nat := none) : String :=
  let decision := if direct then "decide_closed_kernel" else "decide +kernel"
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let program := if multi then s!"{art}.program{index}" else s!"{art}.program"
  let source := if multi then s!"{art}.source_eq{index}" else s!"{art}.source_eq"
  let names := (List.range params.length).map (s!"p{·}")
  let binders := " ".intercalate ((params.zip names).map fun (p, n) => s!"({n} : {p.lean})") ++
    String.join ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"\n    (small_{n} : ({n}.val.length : Int) ≤ u32Max)"
      -- ECMAScript strings hold at most 2^53 - 1 code units.
      else if p.text then some s!"\n    (short_{n} : (JsCore.utf16 ((AeneasBorrowedText.decode {n}).getD \"\")).length < 9007199254740992)"
      else none)
  let smalls := ", ".intercalate ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"small_{n}" else none)
  let values := ", ".intercalate ((params.zip names).map fun (p, n) => s!"{p.value} {n}")
  let args := s!"([{values}].map AeneasJsCoreRead.input)"
  let tys := ", ".intercalate (params.map (·.ty))
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  let good := s!"(by simp [AeneasJsCoreRead.Good{if smalls.isEmpty then "" else ", " ++ smalls}])"
  -- Record and payload enum parameters: the claim passes each record as an object
  -- of its named fields and each payload enum as `{ $tag, key: field, … }`
  -- (`inputK`); the checker sees their fields as the object's properties.
  let records := params.any fun p => p.record.isSome || p.pay.isSome || p.signed || p.text
  let ids := ", ".intercalate (params.map fun p => match p.record, p.pay with
    | some r, _ => s!".record {r}"
    | _, some r => s!".pay {r}"
    | none, none => if p.signed then ".signed" else if p.text then ".text" else ".plain")
  let args := if records then s!"(List.zipWith (AeneasJsCoreCheck.inputK tab) [{ids}] [{values}])" else args
  let checked := if records then s!"AeneasJsCoreCheck.chkTopK tab (AeneasJsCoreCheck.calleeAt tab {depth})\n    [{ids}]"
    else s!"AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab {depth})\n    (AeneasJsCoreCheck.params {params.length})"
  let goodR := String.join ((params.zip names).map fun (p, n) => match p.record, p.pay with
    | some _, _ => "(.cons ⟨_, _, rfl, rfl, rfl, by decide, by simp [AeneasJsCoreCheck.GoodF]⟩ "
    | _, some _ => s!"(.cons (by cases {n} <;> exact ⟨_, rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, by decide +kernel,\n" ++
        "      by decide, by decide, by decide +kernel, by simp [AeneasJsCoreCheck.SlotsOk, AeneasJsCoreCheck.GoodF,\n" ++
        "        AeneasJsCoreCheck.ftyOf, AeneasJsCoreCheck.dty, AeneasJsCoreCheck.defOk]⟩) "
    | none, none => if p.signed then "(.cons ⟨_, rfl⟩ " else if p.text then s!"(.cons ⟨_, rfl, short_{n}⟩ " else s!"(.cons (by simp [AeneasJsCoreCheck.GoodK, AeneasJsCoreRead.Good" ++
        (if p.bytes then s!", small_{n}" else "") ++ "]) ") ++ ".nil" ++
    String.join (params.map fun _ => ")")
  let agrees := if records then
      s!"  AeneasJsCoreCheck.export_agrees_k {id}_computes tab {art}.calls fns_ok {depth} [{ids}] {id}_checks [{values}]\n"
    else if multi then
      s!"  AeneasJsCoreCheck.export_agrees {id}_computes tab {art}.calls fns_ok {depth} {id}_checks [{values}]\n"
    else
      s!"  AeneasJsCoreCheck.export_agrees_single {id}_computes tab (fun _ => rfl) {depth} {id}_checks [{values}]\n"
  let good := if records then goodR ++ "\n   " else good
  let rejects := if records then
      "/- Wrong record arguments are not claimed to be refused yet (the executor's refusal\n" ++
      "theorem covers scalar and byte-slice parameters only). -/\n\n"
    else
      "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
      s!"theorem {id}_rejects (inputs : List Input)\n" ++
      s!"    (bad : allOk (allocateAll [] inputs).2 (pad {params.length} (allocateAll [] inputs).1) [{tys}] = false) :\n" ++
      s!"    ∃ fuel, callExport fuel program {e} {x} inputs = .error .thrown :=\n" ++
      s!"  rejects_of {id}_computes inputs bad\n\n"
  if preflight then
    s!"def probe : Preflight.Check := fun program offset =>\n" ++
    s!"  Preflight.scalar program {e} {x} [{tys}]\n" ++
    s!"    (fun t => {checked} {program} t) ({reprStr bound}) offset\n"
  else
  s!"/-- The tree the symbolic executor reads from the export `{exported}`. -/\n" ++
  s!"def {id}_tree : Tree := ((symExport 1000 program {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
  s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
  s!"  {decision}\n\n" ++
  s!"/-- The checker relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
  s!"theorem {id}_checks : {checked} {program} {id}_tree = true :=" ++
  (if direct then s!" by\n  {decision}\n\n"
   else "\n  AeneasJsCoreCheck.of_kernelOnly (by decide +kernel)\n\n") ++
  s!"/-- Calling `{exported}` returns what `{callee}` returns, and throws where it panics. -/\n" ++
  s!"theorem {id}_agrees {binders} :\n" ++
  s!"    (∀ r, {model} = .ok r →\n" ++
  s!"      ∃ fuel w h, callExport fuel program {e} {x} {args} = .ok (w, h) ∧\n" ++
  s!"        AeneasJsCoreCheck.Returns tab ({enc} r) w h) ∧\n" ++
  s!"    (∀ err, {model} = .fail err → AeneasJsCoreCheck.Claim tab.lax err →\n" ++
  s!"      ∃ fuel, callExport fuel program {e} {x} {args} = .error .thrown) :=\n" ++
  agrees ++
  s!"    {good} rfl {enc} ({source} " ++ " ".intercalate names ++ ")\n\n" ++
  rejects

/-- A checked identity has a narrower domain than a symbolic text language.
    Tie both the exact parsed wrapper and its resolved worker to the original
    source equation. The returned value of a mutable loan cannot grant ABI
    authority here. The emitter checks that separately in Charon. -/
def textMoveFor (art entry exported callee : String) (index : Nat) : String :=
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let proof := s!"((JsCore.TextMove.check program {e} {x}).get {id}_move)"
  s!"theorem {id}_move : (JsCore.TextMove.check\n" ++
  s!"    program {e} {x}).isSome = true := by\n" ++
  "  decide +kernel\n\n" ++
  s!"theorem {id}_agrees (s : _root_.String) :\n" ++
  s!"    ((do return AeneasScalar.Value.string (← _root_.{callee} s)) : Aeneas.Std.Result AeneasScalar.Value) =\n" ++
  s!"      .ok (.string s) ∧ callExport 24 program {e} {x} [.str s] = .ok (.str s, []) := by\n" ++
  "  constructor\n" ++
  s!"  · rw [← {art}.source_eq{index} s]\n" ++
  s!"    simp [{art}.program{index}, AeneasScalar.evalCalls, AeneasScalar.evalExpr]\n" ++
  s!"  · exact JsCore.TextMove.agrees {proof} s\n\n" ++
  s!"theorem {id}_rejects (inputs : List Input)\n" ++
  "    (bad : JsCore.TextMove.hasString (allocateAll [] inputs).1 = false) :\n" ++
  s!"    callExport 24 program {e} {x} inputs = .error .thrown :=\n" ++
  s!"  JsCore.TextMove.rejects {proof} inputs bad\n\n"

/-- A parameter of a function taking a `BTreeMap<String, u32>`: its JsCore
type, the checker's entry for it, its Lean type, its Aeneas value, its
JavaScript value, extra binders and hypotheses, and the proof relating the two. -/
structure MapParam where
  ty : String
  ent : String
  lean : String
  value : String
  js : String
  extra : String
  rel : String

def mapParam? (R W : Nat) (i : Nat) : Json → Option MapParam
  | .str "text_map" => some ⟨s!".mapToken {R} {W}", ".tmap []", "(AeneasTextMap.Map _root_.String U32)",
      s!"AeneasScalar.Value.textMap p{i}", s!".ref t{i}", s!"(t{i} : Nat)",
      s!"(AeneasJsCoreMaps.rel_map map_p{i} small_p{i} len_p{i})"⟩
  | .str "str" => some ⟨".text", s!".js (.param {i}) .str", "Aeneas.Std.Str", s!"AeneasScalar.Value.str p{i}",
      s!".str s{i}", s!"(s{i} : _root_.String) (dec_p{i} : AeneasBorrowedText.decode p{i} = some s{i})\n" ++
      s!"    (size_p{i} : s{i}.toByteArray.size ≤ U32.max)", s!"(AeneasJsCoreMaps.rel_str rfl dec_p{i} size_p{i})"⟩
  | .str "bool" => some ⟨".bool", s!".js (.param {i}) .bool", "Bool", s!"AeneasScalar.Value.boolean p{i}",
      s!".bool p{i}", "", "(AeneasJsCoreMaps.rel_bool rfl)"⟩
  | .str "u32" => some ⟨".u32", s!".js (.param {i}) .u32", "U32", s!"AeneasScalar.Value.uint p{i}",
      s!".num p{i}.val", "", "(AeneasJsCoreMaps.rel_u32 rfl)"⟩
  | _ => none

/-- A function taking one `BTreeMap<String, u32>` (`&mut`, so Aeneas returns
`(r, map)`), or `BTreeMap::new()`: the map checker's certificate on the
instantiated program, whose `$maps` record is at `R` and `WeakMap` at `W`. -/
def mapCertFor? (art entry exported callee : String) (index : Nat) (R W : Nat)
    (ps : Array Json) (result : Json) (direct : Bool) (preflight : Bool := false) : Option (String × List String) := do
  let decision := if direct then "decide_closed_kernel" else "decide +kernel"
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let program := s!"{art}.program{index}"
  let source := s!"{art}.source_eq{index}"
  let probe := s!"def probe : Preflight.Check := fun program _ =>\n  Preflight.maps AeneasJsCoreMaps.storeAt program {R} {W} fun iprog =>\n    "
  if ps.isEmpty && result == .str "text_map" then
    if preflight then
      return (probe ++ s!"if AeneasJsCoreMaps.newMapShape iprog {e} {x} {R} then \"ok\" else \"mismatch\"\n", [])
    let model := s!"_root_.{callee}"
    return (s!"/-- The export is `BTreeMap::new()`'s shape: a fresh token mapped to a fresh `Map`. -/\n" ++
      s!"theorem {id}_checks : AeneasJsCoreMaps.newMapShape iprog\n    {e} {x} {R} = true := by\n" ++
      s!"  {decision}\n\n" ++
      s!"/-- Calling `{x}` returns a fresh token whose `Map` holds the entries of the map `{callee}`\n" ++
      "returns, and keeps every other object. -/\n" ++
      s!"theorem {id}_agrees (h : Heap) (fs : List (Name × Value)) (es : List (Nat × Value))\n" ++
      s!"    (hR : h[{R}]? = some (.record fs)) (hW : fs.lookup \"u32\" = some (.ref {W}))\n" ++
      s!"    (hWm : h[{W}]? = some (.weakMap es)) :\n" ++
      s!"    ∃ en, {model} = .ok en ∧ ∃ f t h', callExportWith f iprog {e} {x} [] h = .ok (.ref t, h') ∧\n" ++
      s!"      mapEntries ⟨[.ref t], h', 0⟩ {W} 0 = some (AeneasJsCoreMaps.encMap en) ∧\n" ++
      s!"      (∀ a o, a < h.length → a ≠ {W} → h[a]? = some o → h'[a]? = some o) :=\n" ++
      s!"  AeneasJsCoreMaps.newMap_agrees {id}_checks {art}.calls rfl {source} h {W} fs es hR hW hWm\n\n" ++
      s!"/-- In particular on the heap the loaded program starts from. -/\n" ++
      s!"theorem {id}_loaded : ∃ en, {model} = .ok en ∧ ∃ f t h', callExportWith f iprog {e} {x} [] iheap = .ok (.ref t, h') ∧\n" ++
      s!"    mapEntries ⟨[.ref t], h', 0⟩ {W} 0 = some (AeneasJsCoreMaps.encMap en) := by\n" ++
      "  obtain ⟨fs, es, hR, hW, hWm⟩ := AeneasJsCoreMaps.storeAt_spec maps_store\n" ++
      s!"  obtain ⟨en, he, f, t, h', hc, hm, -⟩ := {id}_agrees iheap fs es hR hW hWm\n" ++
      "  exact ⟨en, he, f, t, h', hc, hm⟩\n\n",
      [s!"{id}_agrees", s!"{id}_loaded"])
  let maps := (ps.toList.zipIdx.filter fun (p, _) => p == .str "text_map").map (·.2)
  let [I] := maps | none
  let k ← (result.getObjValAs? Nat "record").toOption
  let params ← (ps.toList.zipIdx.mapM fun (p, i) => mapParam? R W i p)
  let n := params.length
  let names := (List.range n).map (s!"p{·}")
  let tys := ", ".intercalate (params.map (·.ty))
  let penv := ", ".intercalate (params.map (·.ent))
  let jsargs := ", ".intercalate (params.map (·.js))
  if preflight then
    return (probe ++ s!"Preflight.scalar iprog {e} {x} [{tys}]\n" ++
            s!"      (fun t => AeneasJsCoreMaps.chk {W} {I} [{penv}] [] 0 {program} t) none false\n", [])
  let ctx := s!"(⟨[{jsargs}], h0, 0⟩ : Ctx)"
  let binders := " ".intercalate ((params.zip names).map fun (p, nm) => s!"({nm} : {p.lean})") ++
    String.join (params.filterMap fun p => if p.extra.isEmpty then none else some s!"\n    {p.extra}")
  let hyps := s!"(map_p{I} : mapEntries {ctx} {W} {I} = some (AeneasJsCoreMaps.encMap p{I}))\n" ++
    s!"    (small_p{I} : AeneasJsCoreMaps.SmallKeys p{I}) (len_p{I} : p{I}.length ≤ U32.max)"
  let agree := String.join (params.map fun p => s!"(AeneasJsCoreMaps.agree_cons {p.rel} ") ++
    "(AeneasJsCoreMaps.agree_nil _ _ _ _)" ++ String.join (params.map fun _ => ")")
  let enc := s!"{art}.encodeRecord{k}"
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  return (s!"/-- The tree the symbolic executor reads from the export `{exported}` of the loaded program. -/\n" ++
    s!"def {id}_tree : Tree := ((symExport 1000 iprog {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
    s!"theorem {id}_computes :\n    (symExport 1000 iprog {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
    s!"  {decision}\n\n" ++
    s!"/-- The map checker relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
    s!"theorem {id}_checks : AeneasJsCoreMaps.chk {W} {I}\n    [{penv}] [] 0 {program} {id}_tree = true :=" ++
    (if direct then s!" by\n  {decision}\n\n" else "\n  AeneasJsCoreCheck.of_kernelOnly (by decide +kernel)\n\n") ++
    s!"/-- Calling `{exported}` with a token whose `Map` holds the entries of `p{I}` returns what\n" ++
    s!"`{callee}` returns and leaves the `Map` holding the map it returns; where Rust fails, it throws. -/\n" ++
    s!"theorem {id}_agrees {binders} (h0 : Heap)\n    {hyps}\n" ++
    s!"    (guards : allOk h0 (pad {n} [{jsargs}]) [{tys}] = true) :\n" ++
    s!"    (∀ r, {model} = .ok r → ∃ pid x en, {enc} r = .record pid [x, .textMap en] ∧\n" ++
    s!"      ∃ m f w h, mapRef {ctx} {W} {I} = some m ∧\n" ++
    s!"        callExportWith f iprog {e} {x} [{jsargs}] h0 = .ok (w, h) ∧ AeneasJsCoreMaps.Returned h0 m x en w h) ∧\n" ++
    s!"    (∀ err, {model} = .fail err → err ≠ .undef →\n" ++
    s!"      ∃ f, callExportWith f iprog {e} {x} [{jsargs}] h0 = .error .thrown) :=\n" ++
    s!"  AeneasJsCoreMaps.map_export_agrees {id}_computes {W} {I} [{penv}] {id}_checks {art}.calls _ {enc}\n" ++
    s!"    ({source} " ++ " ".intercalate names ++ s!") [{jsargs}] h0 guards\n    {agree}\n\n",
    [s!"{id}_agrees"])

/-- A parameter of a function taking a `&mut String` cell: its JsCore type, the
cell checker's entry for it, its Lean type, its JavaScript value, extra binders
and hypotheses, and the proof relating the two. -/
structure CellParam where
  ty : String
  ent : String
  lean : String
  js : String
  extra : String
  rel : String

def cellParam? (I : Nat) (i : Nat) : Json → Option CellParam
  | .str "string" => if i = I then some ⟨".cell", s!"⟨.pfield {i} \"value\", .string⟩", "_root_.String", ".ref a",
      "(a : Nat) (fs : List (Name × Value))",
      s!"(by simp [AeneasJsCoreCells.Rel, evalE, fieldOf, hrec, hval])"⟩
    -- An owned `String` argument: a JavaScript string.
    else some ⟨".text", s!"⟨.param {i}, .string⟩", "_root_.String", s!".str p{i}", "", "rfl"⟩
  | .str "str" => some ⟨".text", s!"⟨.param {i}, .str⟩", "Aeneas.Std.Str", s!".str s{i}",
      s!"(s{i} : _root_.String) (dec_p{i} : AeneasBorrowedText.decode p{i} = some s{i})",
      s!"⟨s{i}, rfl, dec_p{i}⟩"⟩
  | .str "bool" => some ⟨".bool", s!"⟨.param {i}, .bool⟩", "Bool", s!".bool p{i}", "", "rfl"⟩
  | _ => none

/-- The guard types `cellParam? I` gives the parameters. -/
def cellTys (I : Nat) (ps : Array Json) : Option (List JsCore.Scalar.Ty) :=
  ps.toList.zipIdx.mapM fun (p, i) => match p with
    | .str "string" => some (if i = I then .cell else .text)
    | .str "str" => some .text
    | .str "bool" => some .bool
    | _ => none

/-- A function returning a `String` whose strings it may lend to functions
editing them (`AeneasJsCoreCells.chkK`): its certificate. -/
def retCertFor? (art entry exported callee : String) (index : Nat) (ps : Array Json) (result : Json)
    (direct : Bool) (depth : Nat) (preflight : Bool := false) : Option (String × List String) := do
  unless result == .str "string" do none
  let params ← ps.toList.zipIdx.mapM fun (p, i) => cellParam? ps.size i p
  let decision := if direct then "decide_closed_kernel" else "decide +kernel"
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let n := params.length
  let names := (List.range n).map (s!"p{·}")
  let tys := ", ".intercalate (params.map (·.ty))
  let penv := ", ".intercalate (params.map (·.ent))
  if preflight then
    return (s!"def probe : Preflight.Check := fun program offset =>\n" ++
      s!"  Preflight.scalar program {e} {x} [{tys}]\n" ++
      s!"    (fun t => AeneasJsCoreCells.chkK tab.fns {depth} [{penv}] [] {art}.program{index} t AeneasJsCoreCells.leafRet) none offset\n", [])
  let jsargs := ", ".intercalate (params.map (·.js))
  let binders := " ".intercalate ((params.zip names).map fun (p, nm) => s!"({nm} : {p.lean})") ++
    String.join (params.filterMap fun p => if p.extra.isEmpty then none else some s!"\n    {p.extra}")
  let agree := String.join (params.map fun p => s!"(.cons {p.rel} ") ++ ".nil" ++ String.join (params.map fun _ => ")")
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  return (s!"/-- The tree the symbolic executor reads from the export `{exported}`. -/\n" ++
    s!"def {id}_tree : Tree := ((symExport 1000 program {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
    s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
    s!"  {decision}\n\n" ++
    s!"/-- The string checker, inlining calls, relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
    s!"theorem {id}_checks :\n    AeneasJsCoreCells.chkK tab.fns {depth} [{penv}] [] {art}.program{index} {id}_tree AeneasJsCoreCells.leafRet = true := by\n" ++
    s!"  {decision}\n\n" ++
    s!"/-- Where `{callee}` returns `s`, calling `{exported}` returns `s`; every object is kept. -/\n" ++
    s!"theorem {id}_agrees {binders} (h0 : Heap)\n" ++
    s!"    (guards : allOk h0 (pad {n} [{jsargs}]) [{tys}] = true) :\n" ++
    s!"    ∀ s, {model} = .ok s → ∃ f h, callExportWith f program {e} {x} [{jsargs}] h0 = .ok (.str s, h) ∧\n" ++
    s!"      ∀ b o, b < h0.length → h0[b]? = some o → h[b]? = some o :=\n" ++
    s!"  AeneasJsCoreCells.ret_export_agrees {id}_computes tab.fns {depth} [{penv}] {id}_checks {art}.calls fns_ok _\n" ++
    s!"    ({art}.source_eq{index} " ++ " ".intercalate names ++ s!") [{jsargs}] h0 guards\n    {agree}\n\n",
    [s!"{id}_agrees"])

/-- A function editing one `&mut String` (Aeneas returns the edited `String`):
the cell checker's certificate. JavaScript takes the cell as a record whose
`value` field holds the string, writes it and returns `undefined`. -/
def cellCertFor? (art entry exported callee : String) (index : Nat) (ps : Array Json) (result : Json)
    (direct : Bool) (preflight : Bool := false) : Option (String × List String) := do
  unless result == .str "string" do none
  let cells := (ps.toList.zipIdx.filter fun (p, _) => p == .str "string").map (·.2)
  let [I] := cells | none
  let params ← ps.toList.zipIdx.mapM fun (p, i) => cellParam? I i p
  let decision := if direct then "decide_closed_kernel" else "decide +kernel"
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let n := params.length
  let names := (List.range n).map (s!"p{·}")
  let tys := ", ".intercalate (params.map (·.ty))
  let penv := ", ".intercalate (params.map (·.ent))
  if preflight then
    return (s!"def probe : Preflight.Check := fun program offset =>\n" ++
      s!"  Preflight.scalar program {e} {x} [{tys}]\n" ++
      s!"    (fun t => AeneasJsCoreCells.chk [{penv}] {I} [] {art}.program{index} t) none offset\n", [])
  let jsargs := ", ".intercalate (params.map (·.js))
  let binders := " ".intercalate ((params.zip names).map fun (p, nm) => s!"({nm} : {p.lean})") ++
    String.join (params.filterMap fun p => if p.extra.isEmpty then none else some s!"\n    {p.extra}")
  let agree := String.join (params.map fun p => s!"(.cons {p.rel} ") ++ ".nil" ++ String.join (params.map fun _ => ")")
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  return (s!"/-- The tree the symbolic executor reads from the export `{exported}`. -/\n" ++
    s!"def {id}_tree : Tree := ((symExport 1000 program {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
    s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
    s!"  {decision}\n\n" ++
    s!"/-- The cell checker relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
    s!"theorem {id}_checks :\n    AeneasJsCoreCells.chk [{penv}] {I} [] {art}.program{index} {id}_tree = true := by\n" ++
    s!"  {decision}\n\n" ++
    s!"/-- Calling `{exported}` with a cell (the record at `a`) holding `p{I}` returns `undefined`\n" ++
    s!"and leaves in the cell the string `{callee}` returns; every other object is kept. -/\n" ++
    s!"theorem {id}_agrees {binders} (h0 : Heap)\n" ++
    s!"    (hrec : h0[a]? = some (.record fs)) (hval : fs.lookup \"value\" = some (.str p{I}))\n" ++
    s!"    (guards : allOk h0 (pad {n} [{jsargs}]) [{tys}] = true) :\n" ++
    s!"    ∃ s, {model} = .ok s ∧ ∃ f h, callExportWith f program {e} {x} [{jsargs}] h0 = .ok (.undef, h) ∧\n" ++
    s!"      h[a]? = some (.record (setFieldIn fs \"value\" (.str s))) ∧\n" ++
    s!"      ∀ b o, b < h0.length → b ≠ a → h0[b]? = some o → h[b]? = some o :=\n" ++
    s!"  AeneasJsCoreCells.cell_export_agrees {id}_computes {I} [{penv}] {id}_checks {art}.calls _\n" ++
    s!"    ({art}.source_eq{index} " ++ " ".intercalate names ++ s!") [{jsargs}] h0 guards\n    {agree} rfl hrec\n\n",
    [s!"{id}_agrees"])

/-- The `$maps` record and its `u32` `WeakMap` in the loaded program, if any. -/
def mapsStore? (p : JsCore.Program) (path : String) : Option (JsCore.Program × JsCore.Heap × Nat × Nat) := do
  let (ip, ih) ← (JsCore.instantiate 1000 p).toOption
  let m ← ip.lookup path
  let .ref r ← m.globals.lookup "$maps" | none
  let .record fs ← ih[r]? | none
  let .ref w ← fs.lookup "u32" | none
  return (ip, ih, r, w)

/-- A Rust `values.sort(); values` over `Vec<u32>` or `Vec<i32>`. The exact
export shape is checked by `JsCore.SortExport.check`; the Rust function is
proved equal to the sort model `AeneasSort.sortVec` (its `<[T]>::sort` axiom is
linked to `AeneasSort.sort`), and `AeneasSortJs` proves the two sorts agree. -/
def sortFor (entry exported callee : String) (index : Nat) (signed : Bool) : String :=
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let (elem, inst, key, thm) := if signed then ("I32", "OrdI32", "(fun x => x.val)", "export_i32")
    else ("U32", "OrdU32", "(fun x => (x.val : Int))", "export_u32")
  let short := callee.splitOn "." |>.getLast!
  let ns := (callee.splitOn ".").head!
  s!"theorem {id}_sort : (JsCore.SortExport.check\n" ++
  s!"    program {e} {x}).map (·.signed) = some {signed} := by\n" ++
  "  decide +kernel\n\n" ++
  "set_option maxHeartbeats 400000 in\n" ++
  s!"theorem {id}_model (v : alloc.vec.Vec {elem}) :\n" ++
  s!"    _root_.{callee} v = AeneasSort.sortVec core.cmp.{inst} v := by\n" ++
  s!"  simp [_root_.{callee}, AeneasSort.sortVec, lift, alloc.vec.Vec.deref_mut,\n" ++
  s!"    _root_.{ns}.alloc.slice.Slice.sort]\n\n" ++
  s!"/-- `{short}` succeeds, and the export, called on an array holding the same\n" ++
  "numbers, sorts that array in place to the numbers of the Rust result. -/\n" ++
  s!"theorem {id}_agrees (v : alloc.vec.Vec {elem}) \{h : Heap} \{r : Nat}\n" ++
  s!"    (hr : h[r]? = some (.dense (numSlots (v.val.map {key}))))\n" ++
  "    (hL : v.val.length < 9007199254740992) :\n" ++
  s!"    ∃ v', _root_.{callee} v = .ok v' ∧\n" ++
  s!"      ∃ f, JsCore.SortExport.callExportOn f program {e} {x} [.ref r] h =\n" ++
  s!"        .ok (.ref r, h.set r (.dense (numSlots (v'.val.map {key})))) := by\n" ++
  s!"  rw [{id}_model]\n" ++
  s!"  exact AeneasSortJs.{thm} {id}_sort v hr hL\n\n"

/-- The table of record field names, inlined callees and whether unchecked `+` is accepted. -/
def tableFor (art : String) (multi : Bool) (records : List (List String)) (functions : List (String × Nat))
    (lax : Bool) (views : List (Nat × List (String × List (String × Nat))) := [])
    (defaults : List (Nat × List String) := []) : String :=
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
  s!"  lax := {lax}\n" ++
  (if views.isEmpty then "" else "  views := fun i =>\n" ++ String.join (views.map fun (i, v) =>
    s!"    if i = {i} then some {reprStr v} else\n") ++ "    none\n") ++
  (if defaults.isEmpty then "" else "  defaults := fun i =>\n" ++ String.join (defaults.map fun (i, ds) =>
    s!"    if i = {i} then some [{", ".intercalate ds}] else\n") ++ "    none\n") ++ "\n"

/-- Each inlined callee computes as its artifact tree. -/
def fnsOkFor (art : String) (functions : List (String × Nat × Nat)) (hasCallOk : Nat → Bool := fun _ => false) : String :=
  let each := String.join (functions.map fun (f, i, arity) =>
    s!"theorem fn_ok{i} (vs : List AeneasScalar.Value) :\n" ++
    s!"    {art}.calls {reprStr f} vs = .fail .undef ∨\n" ++
    s!"      {art}.calls {reprStr f} vs = AeneasScalar.evalCalls {art}.calls vs [] {art}.program{i} := by\n" ++
    (if hasCallOk i then s!"  exact {art}.call_ok{i} vs\n\n" else
    s!"  rw [{art}.calls_lookup{i}]; unfold {art}.callDecoder{i}; split\n" ++
    s!"  · exact .inr ({art}.source_eq{i}" ++ String.join ((List.range arity).map fun _ => " _") ++ ").symm\n" ++
    "  · exact .inl rfl\n\n"))
  let cases := String.join (functions.map fun (f, i, _) =>
    s!"  by_cases h{i} : f = {reprStr f}\n" ++
    s!"  · subst h{i}; simp [tab] at h; subst h; exact fn_ok{i} vs\n")
  each ++
  s!"theorem fns_ok : AeneasJsCoreCheck.FnsOk tab {art}.calls := by\n" ++
  "  intro f t h vs\n" ++ cases ++
  "  simp [tab, " ++ ", ".intercalate (functions.map fun (_, i, _) => s!"h{i}") ++ "] at h\n\n"

/-- An extra, non-vacuous bounds claim for a single byte-slice parameter
read at a literal u32 widened to usize. The checked tree binds the index. -/
def firstByteIndex? (ps : Array Json) (body : Json) : Option Nat := do
  let #[.str "byte_slice"] := ps | none
  let .arr #[.str "bind", .str "u8", read, _] := body | none
  let .arr #[.str "byte_slice_get", .arr #[.str "param", p], pos] := read | none
  guard (p.getNat?.toOption == some 0)
  let .arr #[.str "cast", .str "usize", .arr #[.str "literal", n]] := pos | none
  n.getNat?.toOption

def byteBoundsFor (art : String) (multi : Bool) (entry exported id : String) (index n : Nat) : String :=
  let program := if multi then s!"{art}.program{index}" else s!"{art}.program"
  s!"theorem {id}_index : AeneasJsCoreCheck.firstByteIndex {program} = some {n} := by rfl\n\n" ++
  s!"theorem {id}_guard : AeneasJsCoreCheck.guardedLiteral\n" ++
  s!"    {id}_tree {n} = true := by\n  decide +kernel\n\n" ++
  s!"theorem {id}_short (xs : List Nat) (short : xs.length ≤ {n}) :\n" ++
  s!"    ∃ fuel, callExport fuel program {reprStr entry} {reprStr exported} [.bytes xs] = .error .thrown :=\n" ++
  s!"  AeneasJsCoreCheck.export_short_slice {id}_computes {id}_guard (by decide +kernel) xs short\n\n"

/-- Reuse the generated record layouts and validator definition verbatim. Give
the validator the parsed program as an argument, omitting all theorems. -/
private def recordProbe (id proof : String) : IO String := do
  let [defs, _] := proof.splitOn s!"theorem {id}_record :"
    | throw (IO.userError "unexpected record check layout")
  unless defs.contains s!"def {id}_valid : Bool :=" do
    throw (IO.userError "missing record validation expression")
  return "section\nvariable (program : Program)\n" ++ defs ++ "end\n" ++
    s!"def probe : Preflight.Check := fun program _ => if {id}_valid program then \"ok\" else \"record\"\n"

private def generate (args : List String) (preflight : Bool) : IO UInt32 := do
  let lax := args.head? == some "--lax"
  let args := if lax then args.drop 1 else args
  let quoteProgram := args.head? == some "--reflect-program"
  let args := if quoteProgram then args.drop 1 else args
  let single := args.head? == some "--reflected-kernel"
  let reflected := quoteProgram || single
  let direct := single || args.head? == some "--direct-kernel"
  let args := if direct then args.drop 1 else args
  let ns :: output :: artModule :: artFile :: unitFile :: manifestFile :: entry :: rest := args
    | throw (IO.userError "usage: ValidateAeneasJsMain.lean [--lax] [--reflect-program] [--direct-kernel|--reflected-kernel] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let artText ← IO.FS.readFile artFile
  let multi := (artText.splitOn "namespace AeneasCallsArtifact").length > 1
  let art := if multi then "AeneasCallsArtifact" else "AeneasScalarArtifact"
  let unit ← IO.ofExcept (Json.parse (← IO.FS.readFile unitFile))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestFile))
  let functions ← IO.ofExcept (unit.getObjValAs? (Array Json) "functions")
  let exports ← IO.ofExcept (manifest.getObjValAs? (Array Json) "exports")
  if single && (quoteProgram || exports.size != 1) then
    throw (IO.userError "--reflected-kernel requires one export and implies --reflect-program")
  -- A sort is bound to the generated vector model directly. It has no
  -- scalar call tree. Still require exactly one export and the actual module.
  let vectorSort := (manifest.getObjVal? "sort").isOk &&
    (manifest.getObjValAs? String "boundary").toOption == some "checked_rust_vector" &&
    functions.size == 1 && exports.size == 1
  if reflected && (lax || preflight || (!multi && !vectorSort) || exports.isEmpty ||
      modules.length != 1 || modules.head?.map Prod.fst != some entry) then
    throw (IO.userError "reflection requires strict closed-call exports and one standalone module")
  if preflight && ((!multi && !vectorSort) || exports.size != 1 || modules.length != 1) then
    throw (IO.userError "preflight requires one closed-call fixture export and one standalone module")
  let typed : List (String × List (String × String)) := match unit.getObjValAs? (Array Json) "records" with
    | .ok rs => rs.toList.map fun r =>
      ((r.getObjValAs? String "name").toOption.getD "", match r.getObjValAs? (Array Json) "fields" with
        | .ok fs => fs.toList.filterMap fun f => match f.getObjValAs? String "name", f.getObjValAs? String "ty" with
          | .ok n, .ok t => some (n, t)
          | .ok n, .error _ => some (n, "")
          | _, _ => none
        | .error _ => [])
    | .error _ => []
  let records : List (List String) := typed.map fun (_, fs) => fs.map (·.1)
  -- Payload enum views from the manifest: variant `V`'s field `i` reads the
  -- record slot named `V_i`, as the emitter reads it.
  let viewSpecs := (manifest.getObjValAs? (Array Json) "payload_views").toOption.getD #[]
  let mut views : List (Nat × List (String × List (String × Nat))) := []
  for spec in viewSpecs do
    let id ← IO.ofExcept (spec.getObjValAs? Nat "record")
    let vs ← IO.ofExcept (spec.getObjValAs? (Array (String × Array String)) "variants")
    let some fields := records[id]? | throw (IO.userError "payload view names an unknown record")
    let mut variants := []
    for (variant, keys) in vs do
      let mut shown := []
      for (key, k) in keys.toList.zipIdx do
        let some slot := fields.findIdx? (· == s!"{variant}_{k}")
          | throw (IO.userError "payload view field has no record slot")
        shown := shown ++ [(key, slot)]
      variants := variants ++ [(variant, shown)]
    views := views ++ [(id, variants)]
  -- What each slot of a payload enum record holds when its variant does not use
  -- it, as the exporter encodes it (slot 0 is the tag).
  let defaults : List (Nat × List String) := views.filterMap fun (id, _) => do
    let (_, fields) ← typed[id]?
    let ds ← fields.mapM fun (_, t) => match t with
      | "u32" => some ".lit 0"
      | "bool" => some ".boolean false"
      | _ => none
    return (id, ds)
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
  let some parsed := JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t)) | do
    IO.eprintln "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore."
    return 1
  let depth := functions.size
  let store := mapsStore? parsed entry
  let mut needsMaps := false
  let mut mapCount := 0
  let mut body := ""
  let mut certified : List String := []
  let mut skipped : List String := []
  let mut axioms : List String := []
  let mut needsText := false
  let mut needsStore := false
  let mut needsRecord := false
  let mut needsPaths := false
  let mut needsSort := false
  let mut needsCells := false
  for ex in exports do
    let exported ← IO.ofExcept (ex.getObjValAs? String "name")
    let index ← IO.ofExcept (ex.getObjValAs? Nat "function")
    let some fn := functions[index]? | throw (IO.userError s!"export {exported} names a missing function")
    let callee ← IO.ofExcept (fn.getObjValAs? String "name")
    let ps ← IO.ofExcept (fn.getObjValAs? (Array Json) "parameters")
    let result ← IO.ofExcept (fn.getObjVal? "result")
    let tree ← IO.ofExcept (fn.getObjVal? "body")
    let params := ps.toList.filterMap fun p => (param? p).or (if multi then (payParam? art typed views p).or (recordParam? art typed p) else none)
    -- Only the ordinary record ABI may use field, store or path certificates.
    if let .ok spec := manifest.getObjVal? "sort" then
      let element ← IO.ofExcept (spec.getObjValAs? String "element")
      unless element == "u32" || element == "i32" do throw (IO.userError "sort element is not u32 or i32")
      needsSort := true
      let signed := element == "i32"
      body := body ++ (if preflight then
        s!"def probe : Preflight.Check := fun program _ =>\n" ++
        s!"  if (JsCore.SortExport.check program {reprStr entry} {reprStr exported}).map (·.signed) == some {signed} then \"ok\" else \"sort\"\n"
        else sortFor entry exported callee index signed)
      certified := certified ++ [exported]
      axioms := axioms ++ [s!"{ident index exported}_agrees"]
    else if multi && ps == #[.str "string"] && result == .str "string" &&
        tree == Json.arr #[.str "ret", .arr #[.str "param", toJson (0 : Nat)]] then
      needsText := true
      body := body ++ (if preflight then
        s!"def probe : Preflight.Check := fun program _ =>\n  if (JsCore.TextMove.check program {reprStr entry} {reprStr exported}).isSome then \"ok\" else \"move\"\n"
        else textMoveFor art entry exported callee index)
      certified := certified ++ [exported]
      let id := ident index exported
      axioms := axioms ++ [s!"{id}_agrees", s!"{id}_rejects"]
    else if let some (storeProof,claims) := (if multi && views.isEmpty then
        storesFor? art entry exported callee index unit manifest ps result tree direct else none) then
      needsStore := true
      needsRecord := true
      body := body ++ (← if preflight then recordProbe (ident index exported) storeProof else pure storeProof)
      certified := certified ++ [exported]
      axioms := axioms ++ claims
    else if let some (pathProof,claims) := (if multi && views.isEmpty then
        pathProof? parsed art entry exported callee index unit ps result tree direct else none) then
      needsPaths := true
      body := body ++ (← if preflight then recordProbe (ident index exported) pathProof else pure pathProof)
      certified := certified ++ [exported]
      axioms := axioms ++ claims
    else if let some (recordProof,claims) := (if multi && views.isEmpty then
        recordFor? art entry exported callee index unit ps result tree direct else none) then
      needsRecord := true
      body := body ++ (← if preflight then recordProbe (ident index exported) recordProof else pure recordProof)
      certified := certified ++ [exported]
      axioms := axioms ++ claims
    else if let some (mapProof, claims) := (if multi then store.bind fun (_, _, r, w) =>
        (mapCertFor? art entry exported callee index r w ps result direct preflight).map fun (pr, cl) =>
          (if needsMaps || preflight then pr else
            "/-- The program after loading: module constants such as `$maps` are evaluated. -/\n" ++
            "def iprog : Program := ((instantiate 1000 program).toOption.map (·.1)).getD []\n\n" ++
            "def iheap : Heap := ((instantiate 1000 program).toOption.map (·.2)).getD []\n\n" ++
            s!"/-- `$maps` is the record at {r}; its `u32` field is the `WeakMap` at {w}. -/\n" ++
            s!"theorem maps_store : AeneasJsCoreMaps.storeAt iheap {r} {w} = true := by\n" ++
            "  decide +kernel\n\n" ++ pr, cl)
        else none) then
      needsMaps := true
      mapCount := mapCount + 1
      body := body ++ mapProof
      certified := certified ++ [exported]
      axioms := axioms ++ claims
    else if let some (cellProof, claims) := (if multi then
        -- A cell export when the JavaScript guards its `String` argument as a cell.
        let cells := (ps.toList.zipIdx.filter fun (p, _) => p == .str "string").map (·.2)
        let isCell := match cells with
          | [I] => ((cellTys I ps).bind fun tys => JsCore.Sym.symExport 1000 parsed entry exported tys).isSome
          | _ => false
        if isCell then cellCertFor? art entry exported callee index ps result direct preflight
        else if ps.contains (.str "string") then retCertFor? art entry exported callee index ps result direct 4 preflight
        else none
        else none) then
      needsCells := true
      body := body ++ cellProof
      certified := certified ++ [exported]
      axioms := axioms ++ claims
    else if params.length != ps.size then
      skipped := skipped ++ [s!"{exported}: a parameter is not u32, u8, u64, bool, a byte slice, a record of u32 and bool fields or a payload enum of such fields"]
    else if let some enc := encoder? art multi result then
      if !treeOk tree then
        skipped := skipped ++ [s!"{exported}: the tree uses something the checker does not cover yet"]
      else
        body := body ++ certificateFor art multi depth entry exported callee index params enc direct
          preflight (firstByteIndex? ps tree)
        certified := certified ++ [exported]
        let id := ident index exported
        axioms := axioms ++ [s!"{id}_agrees"] ++
          (if params.any (fun p => p.record.isSome || p.pay.isSome || p.signed || p.text) then [] else [s!"{id}_rejects"])
        if let some n := firstByteIndex? ps tree then
          unless preflight do
            body := body ++ byteBoundsFor art multi entry exported id index n
          axioms := axioms ++ [s!"{id}_short"]
    else
      skipped := skipped ++ [s!"{exported}: the result is not u32, u8, u64, bool, unit, a record, a field-less enum, an option of u32 or bool or a result of u32, u8 or bool"]
  let table := tableFor art multi records (callees.map fun (f, i, _) => (f, i)) lax views defaults
  if preflight then
    unless certified.length == 1 && skipped.isEmpty do
      throw (IO.userError s!"{entry}: unsupported preflight input: {skipped}")
    -- Keep the exporter's printed trees, including call names and literal
    -- widths. No source equations, proofs or byte certificates go in this file.
    let trees := (artText.splitOn "\n").filter (·.startsWith "def program")
    unless trees.length == (if vectorSort then 0 else depth) && trees.zipIdx.all (fun (t, i) => t.startsWith s!"def program{i} : Tree := ") do
      throw (IO.userError "incomplete preflight source trees")
    IO.FS.writeFile output (s!"namespace {ns}\nnamespace {art}\nopen AeneasScalar\n" ++
      "\n".intercalate trees ++ s!"\nend {art}\n" ++ table ++ body ++ s!"end {ns}\n")
    return 0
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
  let fnsOk := if multi && certified.length > mapCount then fnsOkFor art callees (fun i => (artText.splitOn s!"theorem call_ok{i} ").length > 1) else ""
  let certificate :=
    (if direct then "import JsCoreDecide\n" else "") ++
    (if reflected then "import JsCore.Reflect\n" else "") ++
    (if needsStore then "import JsCoreRecordReturn\n" else "") ++
    (if needsPaths then "import AeneasJsCorePaths\n" else "") ++
    (if needsRecord then "import AeneasJsCoreFields\nimport JsCoreFlagged\n" else "") ++
    (if needsText then "import JsCoreText\n" else "") ++
    (if needsMaps then "import AeneasJsCoreMaps\n" else "") ++
    (if needsSort then "import AeneasSortJs\n" else "") ++
    (if needsCells then "import AeneasJsCoreCells\n" else "") ++
    s!"import JsCoreParse\nimport AeneasJsCoreCheck\nimport {artModule}\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n" ++
    -- A single reflected export still carries all the other functions in the file.
    -- Allow room to elaborate the character list and its equality to the exact bytes.
    (if single then "set_option maxHeartbeats 200000\n\n"
     else "set_option maxHeartbeats 50000\n\n") ++
    s!"namespace {ns}\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    sources ++
    "def modules : List (String × List Char) := [" ++ ", ".intercalate keyed ++ "]\n\n" ++
    "/-- The program the shared JsCore parser reads from those bytes. -/\n" ++
    (if reflected then s!"def program : Program := [({reprStr entry}, jsCoreModule! javascript0)]\n\n"
     else "def program : Program := (parseProgramChars modules).getD []\n\n") ++
    "theorem parses : parseProgramChars modules = some program :=\n" ++
    (if reflected then "  by check_js_parse\n\n" else "  eq_some_getD (by decide +kernel)\n\n") ++
    -- Keep the original cap for every semantic claim. A refuted `decide +kernel`
    -- can otherwise exhaust memory when producing the diagnostic.
    (if single then "set_option maxHeartbeats 50000\n\n" else "") ++
    skippedText ++ (if skipped.isEmpty then "" else "\n") ++
    table ++ fnsOk ++
    body ++
    s!"end {ns}\n" ++ (if reflected then s!"#print axioms {ns}.parses\n" else "") ++
    String.join (axioms.map fun t => s!"#print axioms {ns}.{t}\n")
  IO.FS.writeFile output certificate
  IO.println s!"Aeneas exports certified: {certified.length} ({", ".intercalate certified}); not certified: {skipped.length}."
  for s in skipped do IO.println s!"  not certified: {s}"
  return 0

/-- Share generation work only. Each reflected request still has a separate
certificate and kernel invocation. Diagnostic preflight never emits certificates. -/
def main (args : List String) : IO UInt32 := do
  let preflight := args.head? == some "--preflight"
  if preflight || args.head? == some "--batch" then
    let kind := if preflight then "preflight" else "batch"
    let [_, manifest] := args | throw (IO.userError s!"expected a {kind} manifest")
    let data ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))
    let rows ← IO.ofExcept (fromJson? (α := Array (List String)) data)
    if rows.isEmpty then throw (IO.userError s!"empty {kind} manifest")
    for row in rows do
      unless preflight do
        let "--reflected-kernel" :: _ :: output :: _ := row
          | throw (IO.userError "expected a reflected request")
        if (← System.FilePath.pathExists output) then
          throw (IO.userError s!"certificate already exists: {output}")
      if (← generate row preflight) != 0 then return 1
    return 0
  generate args false
