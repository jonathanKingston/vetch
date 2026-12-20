import Lean.Data.Json
import JsCoreParse

/-!
Executable driver for `JsCore`, used by `tools/js_core_fuzz.mjs`.

Each stdin line is a JSON case
`{"modules": [[path, text], ...], "entry": path, "export": name, "args": [value, ...], "fuel": n}`
and produces one stdout line: `{"reject": true}` when parsing or a load-time
check fails, `{"fault": "stuck" | "fuel"}`, `{"throw": true}`, or
`{"value": value}`. Values are `{"t": "num", "v": n}`, `"bool"`, `"str"`,
`"undef"`, `"null"`, `{"t": "bytes", "v": [..]}`, `{"t": "record", "v": [[key, value], ..]}`,
`{"t": "array", "v": [value, ..]}` (outputs only), `{"t": "error"}` and,
past a depth of 8, `{"t": "deep"}`.

This driver is not trusted: it only feeds the specification and reports its
answers.
-/
open Lean JsCore

namespace JsCoreRun

partial def decodeInput (j : Json) : Except String Input := do
  let t ← j.getObjValAs? String "t"
  match t with
  | "num" => return .num (← j.getObjValAs? Int "v")
  | "bool" => return .bool (← j.getObjValAs? Bool "v")
  | "str" => return .str (← j.getObjValAs? String "v")
  | "undef" => return .undef
  | "null" => return .null
  | "bytes" => return .bytes (← j.getObjValAs? (List Nat) "v")
  | "bigint" => match (← j.getObjValAs? String "v").toInt? with
    | some n => return .big n
    | none => throw "malformed bigint"
  | "record" =>
      let fields ← j.getObjValAs? (List (String × Json)) "v"
      return .record (← fields.mapM fun (k, v) => do return (k, ← decodeInput v))
  | other => throw s!"unknown value tag {other}"

def tagged (t : String) (v : Option Json := none) : Json :=
  match v with
  | some v => Json.mkObj [("t", t), ("v", v)]
  | none => Json.mkObj [("t", t)]

def encode (h : Heap) : Nat → Value → Json
  | 0, _ => tagged "deep"
  | _ + 1, .num n => tagged "num" (toJson n)
  | _ + 1, .bool b => tagged "bool" (toJson b)
  | _ + 1, .str s => tagged "str" (toJson s)
  | _ + 1, .undef => tagged "undef"
  | _ + 1, .null => tagged "null"
  | _ + 1, .big n => tagged "bigint" (toJson (toString n))
  | d + 1, .ref a => match h[a]? with
    | some (.bytes cs) => tagged "bytes" (toJson cs)
    | some (.dense fields) =>
        tagged "array" (Json.arr (fields.map fun (_, v) => encode h d v).toArray)
    | some (.record fields) =>
        tagged "record" (Json.arr (fields.map fun (k, v) => Json.arr #[toJson k, encode h d v]).toArray)
    | some (.error _) => tagged "error"
    | some (.map es) =>
        tagged "map" (Json.arr (es.map fun (k, v) => Json.arr #[encode h d k, encode h d v]).toArray)
    | some (.weakMap _) => tagged "weakmap"
    | none => tagged "dangling"

def runCase (line : String) : Except String Json := do
  let j ← Json.parse line
  let modules ← j.getObjValAs? (List (String × String)) "modules"
  let entry ← j.getObjValAs? String "entry"
  let exported ← j.getObjValAs? String "export"
  let args ← (← j.getObjValAs? (List Json) "args").mapM decodeInput
  let fuel ← j.getObjValAs? Nat "fuel"
  match JsCore.Parse.parseProgram modules with
  | none => return Json.mkObj [("reject", true)]
  | some p =>
    match (do let (p, h) ← instantiate fuel p; callExportIn fuel p h entry exported args) with
    | .ok (v, h) => return Json.mkObj [("value", encode h 8 v)]
    | .error .thrown => return Json.mkObj [("throw", true)]
    | .error .stuck => return Json.mkObj [("fault", "stuck")]
    | .error .fuel => return Json.mkObj [("fault", "fuel")]

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := String.ofList (line.toList.filter (· != '\n'))
  if !line.isEmpty then
    match runCase line with
    | .ok j => stdout.putStrLn j.compress
    | .error e => stdout.putStrLn (Json.mkObj [("error", e)]).compress
    stdout.flush
  loop stdin stdout

end JsCoreRun

def main : IO Unit := do
  JsCoreRun.loop (← IO.getStdin) (← IO.getStdout)
