import Lean.Data.Json
import BrowserWire

/-!
The DOM boundary guards as data.

Each guard in `dom-checked.mjs` is printed from a `GuardFn` below, one `Test`
per JavaScript expression and one `Step` per statement, so the shipped text has
no hand-written guard bodies. `runFn` gives each guard a meaning over `JsVal`, a
model of the JavaScript values that reach the boundary, and
`BrowserGuardsSound.lean` proves that a guard accepts a value exactly when
`BrowserBoundary.decode` accepts the `Wire` value it denotes.

Trusted: that each `Test` prints to JavaScript with the meaning `Test.eval`
gives it (checked against Node by `tools/browser_guards_diff.mjs`), and that
boundary values are plain data (no getters, proxies or edited prototypes).
-/

namespace BrowserBoundary

/-- A JavaScript number, as far as the guards can tell numbers apart. -/
inductive JsNum where
  /-- An integral number other than `-0`, stored exactly. -/
  | int (value : Int)
  | negZero
  /-- A fractional number, `NaN` or an infinity. -/
  | frac (value : Float)

/-- A JavaScript value that can cross the DOM boundary. -/
inductive JsVal where
  | undef
  | null
  | bool (value : Bool)
  | num (value : JsNum)
  /-- A well-formed string. -/
  | str (value : String)
  /-- A string with a lone surrogate, which no Lean `String` can hold. -/
  | lone
  | arr (items : List JsVal)
  /-- A plain object: its own string-keyed data properties, each with its
      `enumerable` flag, in property order. -/
  | obj (fields : List (String × Bool × JsVal))
  | fn
  /-- A symbol or a bigint. -/
  | other

mutual
/-- The `Wire` value a JavaScript value stands for. Every own property counts,
    enumerable or not, because emitted code reads properties by name. -/
def JsVal.denote : JsVal → Wire
  | .undef => .unit
  | .null => .null
  | .bool b => .bool b
  | .num (.int z) => if 0 ≤ z then .nat z.toNat else .negative (-z).toNat
  | .num .negZero => .negZero
  | .num (.frac f) => .float f
  | .str s => .text s
  | .lone => .other
  | .arr items => .array (denoteItems items)
  | .obj fields => .object (denoteFields fields)
  | .fn => .callable
  | .other => .other

def denoteItems : List JsVal → List Wire
  | [] => []
  | v :: rest => v.denote :: denoteItems rest

def denoteFields : List (String × Bool × JsVal) → List (String × Wire)
  | [] => []
  | (k, _, v) :: rest => (k, v.denote) :: denoteFields rest
end

/-- An own property by name, enumerable or not. -/
def JsVal.get : JsVal → String → Option JsVal
  | .obj fields, key => (fields.lookup key).map (·.2)
  | _, _ => none

def JsVal.getPath (v : JsVal) : List String → Option JsVal
  | [] => some v
  | key :: rest => v.get key >>= (·.getPath rest)

/-- One JavaScript boolean expression about a value `x`. -/
inductive Test where
  /-- `Number.isInteger(x)` -/
  | isInteger
  /-- `x >= z`, only after `isInteger` -/
  | ge (z : Int)
  /-- `x <= z`, only after `isInteger` -/
  | le (z : Int)
  /-- `!Object.is(x, -0)` -/
  | notNegZero
  /-- `typeof x === "number"` -/
  | isNumber
  /-- `typeof x === "boolean"` -/
  | isBool
  /-- `typeof x === "string"` -/
  | isString
  /-- `x.isWellFormed()`, only after `isString` -/
  | wellFormed
  /-- `x === undefined` -/
  | isUndefined
  /-- `typeof x === "function"` -/
  | isFunction
  /-- `Array.isArray(x)` -/
  | isArray
  /-- A non-null, non-array object with each key as an own property. -/
  | isRecord (keys : List String)
  /-- `Object.getOwnPropertyNames(x).length === n`, only after `isRecord` -/
  | keyCount (n : Nat)
  /-- Some key is an own property, only after `isRecord` -/
  | anyKey (keys : List String)

/-- `none` marks a case the guards never reach, such as `x >= 0` on a string.
    The soundness proofs show it never happens. -/
def Test.eval : Test → JsVal → Option Bool
  | .isInteger, .num (.int _) => some true
  | .isInteger, .num .negZero => some true
  | .isInteger, _ => some false
  | .ge z, .num (.int a) => some (decide (z ≤ a))
  | .ge z, .num .negZero => some (decide (z ≤ 0))
  | .ge _, _ => none
  | .le z, .num (.int a) => some (decide (a ≤ z))
  | .le z, .num .negZero => some (decide (0 ≤ z))
  | .le _, _ => none
  | .notNegZero, .num .negZero => some false
  | .notNegZero, _ => some true
  | .isNumber, .num _ => some true
  | .isNumber, _ => some false
  | .isBool, .bool _ => some true
  | .isBool, _ => some false
  | .isString, .str _ => some true
  | .isString, .lone => some true
  | .isString, _ => some false
  | .wellFormed, .str _ => some true
  | .wellFormed, .lone => some false
  | .wellFormed, _ => none
  | .isUndefined, .undef => some true
  | .isUndefined, _ => some false
  | .isFunction, .fn => some true
  | .isFunction, _ => some false
  | .isArray, .arr _ => some true
  | .isArray, _ => some false
  | .isRecord keys, .obj fields => some (keys.all fun k => (fields.lookup k).isSome)
  | .isRecord _, _ => some false
  | .keyCount n, .obj fields => some (fields.length == n)
  | .keyCount _, _ => none
  | .anyKey keys, .obj fields => some (keys.any fun k => (fields.lookup k).isSome)
  | .anyKey _, _ => none

/-- `t₁ && t₂ && …`, stopping at the first false test. -/
def evalAll : List Test → JsVal → Option Bool
  | [], _ => some true
  | t :: rest, v => do
    if ← t.eval v then evalAll rest v else pure false

/-- A guard a step hands a value to: a named guard, or the `ok` parameter of a
    higher-order guard such as `result(ok)`. -/
inductive Ref where
  | named (name : String)
  | param

inductive Step where
  /-- `checked(value.path, tests, "label");` -/
  | check (path : List String) (tests : List Test) (label : String)
  /-- `guard(value.path);` -/
  | call (guard : Ref) (path : List String)
  /-- `for (let i = 0; i < value.path.length; i++) guard(value.path[i]);` -/
  | each (path : List String) (guard : Ref)
  /-- `if (value === null) return null;` -/
  | nullable
  /-- `if (Object.hasOwn(value, key)) yes(value.key); else no(value.other);` -/
  | branch (key : String) (yes : Ref) (other : String) (no : Ref)

inductive Body where
  /-- Run the steps and return `value`. -/
  | steps (steps : List Step)
  /-- Return `null` for `null` or for a value `inner` rejects with a
      `TypeError`, and `{ value: inner(value.key) }` otherwise. -/
  | recover (key : String) (inner : Ref)

structure GuardFn where
  name : String
  /-- Higher-order guards take the guard for their payload first. -/
  higher : Bool
  body : Body

/-- What a guard does with a value: throw a `TypeError`, or return a value. -/
inductive Outcome where
  | reject
  | accept (value : JsVal)

abbrev Table := List (String × GuardFn)

mutual
/-- Run a guard by reference. `none` is an unmodelled case or exhausted fuel;
    fuel only bounds how deeply guards call guards, not array lengths. -/
def runRef (table : Table) (param : Option GuardFn) : Nat → Ref → JsVal → Option Outcome
  | 0, _, _ => none
  | fuel + 1, .named name, v => do
    let g ← table.lookup name
    runFn table none fuel g v
  | fuel + 1, .param, v => do
    let g ← param
    runFn table none fuel g v
termination_by fuel => (fuel, 0, 0)

def runFn (table : Table) (param : Option GuardFn) (fuel : Nat) (g : GuardFn) (v : JsVal) :
    Option Outcome :=
  match g.body with
  | .steps steps => runSteps table param fuel steps v
  | .recover key inner =>
    match v with
    | .null => some (.accept .null)
    | _ => match Test.eval (.isRecord [key]) v with
      | some true => do
        let item ← v.get key
        match ← runRef table param fuel inner item with
        | .reject => some (.accept .null)
        | .accept out => some (.accept (.obj [("value", true, out)]))
      | _ => some (.accept .null)
termination_by (fuel, 2, 0)

/-- Run `steps` on `value`, which the guard returns if every step passes. -/
def runSteps (table : Table) (param : Option GuardFn) (fuel : Nat) :
    List Step → JsVal → Option Outcome
  | [], value => some (.accept value)
  | .check path tests _ :: rest, value => do
    let x ← value.getPath path
    if ← evalAll tests x then runSteps table param fuel rest value
    else some .reject
  | .call guard path :: rest, value => do
    let x ← value.getPath path
    match ← runRef table param fuel guard x with
    | .reject => some .reject
    | .accept _ => runSteps table param fuel rest value
  | .each path guard :: rest, value => do
    let x ← value.getPath path
    let .arr items := x | none
    match ← runEach table param fuel guard items with
    | false => some .reject
    | true => runSteps table param fuel rest value
  | .nullable :: rest, value => match value with
    | .null => some (.accept .null)
    | _ => runSteps table param fuel rest value
  | .branch key yes other no :: rest, value => do
    let ok ← Test.eval (.anyKey [key]) value
    let x ← value.get (if ok then key else other)
    match ← runRef table param fuel (if ok then yes else no) x with
    | .reject => some .reject
    | .accept _ => runSteps table param fuel rest value
termination_by steps => (fuel, 1, steps.length)

def runEach (table : Table) (param : Option GuardFn) (fuel : Nat) :
    Ref → List JsVal → Option Bool
  | _, [] => some true
  | guard, item :: rest => do
    match ← runRef table param fuel guard item with
    | .reject => some false
    | .accept _ => runEach table param fuel guard rest
termination_by _ items => (fuel, 0, items.length)
end

/-! ## Printing -/

def jsString (s : String) : String := "\"" ++ s ++ "\""

def jsKeys (keys : List String) : String :=
  "[" ++ ", ".intercalate (keys.map jsString) ++ "]"

def Test.js (x : String) : Test → String
  | .isInteger => s!"Number.isInteger({x})"
  | .ge z => s!"{x} >= {z}"
  | .le z => s!"{x} <= {z}"
  | .notNegZero => s!"!Object.is({x}, -0)"
  | .isNumber => s!"typeof {x} === \"number\""
  | .isBool => s!"typeof {x} === \"boolean\""
  | .isString => s!"typeof {x} === \"string\""
  | .wellFormed => s!"{x}.isWellFormed()"
  | .isUndefined => s!"{x} === undefined"
  | .isFunction => s!"typeof {x} === \"function\""
  | .isArray => s!"Array.isArray({x})"
  | .isRecord keys => s!"isRecord({x}, {jsKeys keys})"
  | .keyCount n => s!"Object.getOwnPropertyNames({x}).length === {n}"
  | .anyKey keys => s!"{jsKeys keys}.some(key => Object.hasOwn({x}, key))"

def pathJs (path : List String) : String :=
  path.foldl (fun acc key => acc ++ "." ++ key) "value"

def Ref.js : Ref → String
  | .named name => name
  | .param => "ok"

def Step.js : Step → String
  | .check path tests label =>
    let x := pathJs path
    s!"checked({x}, {" && ".intercalate (tests.map (Test.js x))}, {jsString label});"
  | .call guard path => s!"{guard.js}({pathJs path});"
  | .each path guard =>
    let x := pathJs path
    s!"for (let i = 0; i < {x}.length; i++) {guard.js}({x}[i]);"
  | .nullable => "if (value === null) return null;"
  | .branch key yes other no =>
    s!"if (Object.hasOwn(value, {jsString key})) {yes.js}(value.{key}); else {no.js}(value.{other});"

def GuardFn.js (g : GuardFn) : String :=
  let indent := if g.higher then "    " else "  "
  let body := match g.body with
    | .steps steps => (steps.map fun s => indent ++ s.js ++ "\n") ++ [indent ++ "return value;\n"]
    | .recover key inner => [
        s!"{indent}if (value === null) return null;\n",
        s!"{indent}try \{\n",
        s!"{indent}  return \{ value: {inner.js}(checked(value, {Test.js "value" (.isRecord [key])}, \"record\").{key}) };\n",
        s!"{indent}} catch (error) \{\n",
        s!"{indent}  if (error instanceof TypeError) return null;\n",
        s!"{indent}  throw error;\n",
        s!"{indent}}\n"]
  let text := String.join body
  if g.higher then
    s!"function {g.name}(ok) \{\n  return value => \{\n{text}  };\n}\n"
  else
    s!"function {g.name}(value) \{\n{text}}\n"

/-- Runtime helpers the printed guards call. -/
def guardRuntime := r#"function checked(value, valid, type) {
  if (!valid) throw new TypeError(`Invalid DOM boundary value: expected ${type}`);
  return value;
}
function isRecord(value, keys) {
  return value !== null && typeof value === "object" && !Array.isArray(value)
    && keys.every(key => Object.hasOwn(value, key));
}
"#

def tableJs (table : Table) : String :=
  guardRuntime ++ String.join (table.map (·.2.js))

/-! ## The guards -/

def guardFn (name : String) (steps : List Step) : GuardFn := ⟨name, false, .steps steps⟩

def check (tests : List Test) (label : String) : Step := .check [] tests label

def entries (gs : List GuardFn) : Table := gs.map fun g => (g.name, g)

/-- Admits `-0`, as `decodeU32` does; `i32` does not. -/
def u32Guard := guardFn "u32" [check [.isInteger, .ge 0, .le 4294967295] "u32"]
def i32Guard :=
  guardFn "i32" [check [.isInteger, .ge (-2147483648), .le 2147483647, .notNegZero] "i32"]
def f64Guard := guardFn "f64" [check [.isNumber] "f64"]
def boolGuard := guardFn "bool" [check [.isBool] "bool"]
def textGuard := guardFn "text" [check [.isString, .wellFormed] "text"]
def unitGuard := guardFn "unit" [check [.isUndefined] "unit"]
def eventCallbackGuard := guardFn "eventCallback" [check [.isFunction] "callback"]
def timerCallbackGuard := guardFn "timerCallback" [check [.isFunction] "callback"]
def fetchCallbackGuard := guardFn "fetchCallback" [check [.isFunction] "callback"]
def optionalTextGuard := guardFn "optionalText" [.nullable,
  check [.isRecord ["value"], .keyCount 1] "optional text", .call (.named "text") ["value"]]
def functionHandleGuard := guardFn "functionHandle" [
  check [.isRecord ["raw"], .keyCount 1] "function handle", .call (.named "u32") ["raw"]]
def domErrorGuard := guardFn "domError" [
  check [.isRecord ["name"], .keyCount 1] "DOM error", .call (.named "text") ["name"]]
/-- `result(ok)`: exactly one of `{ ok }`, checked by `ok`, or `{ err }`. -/
def resultGuard : GuardFn := ⟨"result", true, .steps [
  check [.isRecord [], .keyCount 1, .anyKey ["ok", "err"]] "result",
  .branch "ok" .param "err" (.named "domError")]⟩

/-- The guards for each boundary shape, before the generated record guards. -/
def baseGuards : Table := entries [u32Guard, i32Guard, f64Guard, boolGuard, textGuard, unitGuard,
  eventCallbackGuard, timerCallbackGuard, fetchCallbackGuard, optionalTextGuard, functionHandleGuard, domErrorGuard,
  resultGuard]

/-! ## JSON for `tools/browser_guards_diff.mjs`

Values are `{"t": tag}` with tag `undef`, `null`, `negZero`, `frac`, `lone`,
`fn` or `other`, or `{"t": tag, "v": payload}` for `bool`, `int` (a decimal
string), `str`, `arr` (values) and `obj` (`[key, enumerable, value]` triples).
-/

section
open Lean

partial def JsVal.fromJson (j : Json) : Except String JsVal := do
  match ← j.getObjValAs? String "t" with
  | "undef" => return .undef
  | "null" => return .null
  | "negZero" => return .num .negZero
  | "frac" => return .num (.frac 0.5)
  | "lone" => return .lone
  | "fn" => return .fn
  | "other" => return .other
  | "bool" => return .bool (← j.getObjValAs? Bool "v")
  | "int" =>
    let text ← j.getObjValAs? String "v"
    match text.toInt? with
    | some z => return .num (.int z)
    | none => throw s!"bad integer {text}"
  | "str" => return .str (← j.getObjValAs? String "v")
  | "arr" => return .arr (← (← j.getObjValAs? (List Json) "v").mapM JsVal.fromJson)
  | "obj" =>
    let fields ← j.getObjValAs? (List (List Json)) "v"
    return .obj (← fields.mapM fun
      | [k, e, v] => do return (← k.getStr?, ← e.getBool?, ← JsVal.fromJson v)
      | _ => throw "expected [key, enumerable, value]")
  | tag => throw s!"unknown value tag {tag}"

def tagged (t : String) (v : Option Json := none) : Json :=
  match v with
  | some v => Json.mkObj [("t", Json.str t), ("v", v)]
  | none => Json.mkObj [("t", Json.str t)]

partial def JsVal.toJson : JsVal → Json
  | .undef => tagged "undef"
  | .null => tagged "null"
  | .num .negZero => tagged "negZero"
  | .num (.frac _) => tagged "frac"
  | .lone => tagged "lone"
  | .fn => tagged "fn"
  | .other => tagged "other"
  | .bool b => tagged "bool" (Json.bool b)
  | .num (.int z) => tagged "int" (Json.str (toString z))
  | .str s => tagged "str" (Json.str s)
  | .arr items => tagged "arr" (Json.arr (items.map JsVal.toJson).toArray)
  | .obj fields => tagged "obj" (Json.arr (fields.map fun (k, e, v) =>
      Json.arr #[Json.str k, Json.bool e, JsVal.toJson v]).toArray)

end

end BrowserBoundary
