import Lean
import JsCoreParse
import JsCoreSym

/- Regression checks for the dense own-slot subset. The artifact certificate
runs the same parser and executor on the exact bytes of both real exports. -/
namespace JsCore.DenseTests
open Parse Sym Scalar

-- Like the artifact driver, give the kernel character lists directly instead
-- of asking it to decode UTF-8 in every small regression.
macro "chars! " text:str : term => return Lean.quote text.getString.toList

def parse (body : List Char) : Option Program :=
  parseProgramChars [("entry", chars! "export function test() {" ++ body ++ chars! "}")]

def result (p : Program) : Option Value :=
  match callExport 100 p "entry" "test" [] with
  | .ok (v, _) => some v
  | _ => none

def aliasCopy : Option Program := parseProgramChars [("entry",
  chars! "function put(a) { a[1] = 9; return void 0; }" ++
  chars! "export function test() { const a = [3, 4]; const b = [a[0], a[1]];" ++
  chars! "const alias = b; put(alias); const out = { [\"count\"]: b[1] };" ++
  chars! "return out.count; }")]

example : aliasCopy.bind result = some (.num 9) := by decide +kernel
example : (aliasCopy.bind fun p => symExport 100 p "entry" "test" []) =
    some (.ret (.lit 9)) := by decide +kernel

-- Copies do not alias, including when the initial values are identical.
def independent := parse (chars! "const a = [3]; const b = [a[0]]; b[0] = 4; return a[0];")
example : independent.bind result = some (.num 3) := by decide +kernel
example : (independent.bind fun p => symExport 100 p "entry" "test" []) =
    some (.ret (.lit 3)) := by decide +kernel

-- Replacing a slot with a reference must preserve the referenced object's
-- kind and alias. Rebinding a local must not change the original array.
def replaceKind := parse (
  chars! "let a = [3]; const r = { count: 4 }; const b = a; " ++
  chars! "a[0] = r; a = r; b[0].count = 5; return a.count;")
example : replaceKind.bind result = some (.num 5) := by decide +kernel
example : (replaceKind.bind fun p => symExport 100 p "entry" "test" []) =
    some (.ret (.lit 5)) := by decide +kernel

-- Preserve byte views when literal indices become canonical property names.
def byteRead (index : List Char) : Option Value := do
  let p ← parseProgramChars [("entry", chars! "export function test(b) { return b[" ++ index ++ chars! "]; }")]
  match callExport 100 p "entry" "test" [.bytes [7, 9]] with
  | .ok (v, _) => some v
  | _ => none

example : byteRead (chars! "0x1") = some (.num 9) := by decide +kernel
example : byteRead (chars! "2") = some .undef := by decide +kernel

-- These programs parse, but neither evaluator may assume successful execution.
def unsupported (body : List Char) : Bool :=
  match parse body with
  | none => false
  | some p =>
    match callExport 100 p "entry" "test" [] with
    | .error .stuck => (symExport 100 p "entry" "test" []).isNone
    | _ => false

example : [
    chars! "const a = [3]; a[1] = 1; return a[0];",
    chars! "const a = [3]; a.length = 0; return a[0];",
    chars! "const a = [3]; a.count = 4; return a[0];",
    chars! "const a = [3]; const b = a; b.length = 0; return a[0];",
    chars! "const a = []; return a[0];",
    chars! "const a = [3]; return a[0 - 1];",
    chars! "const a = [3]; const i = 0 - 1; return a[i];",
    chars! "const a = [3, true]; const s = void Array.prototype.sort.call(a, (x, y) => x - y); return a[0];"
  ].all unsupported = true := by decide +kernel

-- A computed index reads a dense array's slot, or `undefined` past its end;
-- `length` counts the slots.
example : (parse (chars! "const a = [3, 4]; const i = 1; return a[i];")).bind result = some (.num 4) := by
  decide +kernel
example : (parse (chars! "const a = [3, 4]; const i = 2; return a[i];")).bind result = some .undef := by
  decide +kernel
example : (parse (chars! "const a = [3, 4, 5]; return a.length;")).bind result = some (.num 3) := by
  decide +kernel

-- The numeric sort, ascending and descending, in place on every alias.
example : (parse (chars! "const a = [3, 1, 2]; const b = a; const s = void Array.prototype.sort.call(b, (x, y) => x - y); " ++
    chars! "return a[0] * 100 + a[1] * 10 + a[2];")).bind result = some (.num 123) := by decide +kernel
example : (parse (chars! "const a = [3, 1, 2]; const s = void Array.prototype.sort.call(a, (x, y) => y - x); " ++
    chars! "return a[0] * 100 + a[1] * 10 + a[2];")).bind result = some (.num 321) := by decide +kernel
-- Only the two subtractions are read as comparators.
example : parse (chars! "const a = [1]; const s = void Array.prototype.sort.call(a, (x, y) => x + y); return 0;") = none := by
  decide +kernel

-- Nonliteral or reserved keys, ambiguous void operands, missing elements,
-- dynamic stores and automatic semicolon insertion must not slip through.
example : [
    chars! "return { [\"__proto__\"]: 0 };",
    chars! "return { [\"a\"]: 1, a: 2 };",
    chars! "return { [f()]: 1 };",
    chars! "return [1,,2];",
    chars! "const a = [3]; return a[-1];",
    chars! "const a = [3]; a[0 - 1] = 2; return a[0];",
    chars! "return [1,];",
    chars! "return void f();",
    chars! "return void 0[f()];",
    chars! "return\n[1];",
    chars! "const a = [1]; const i = 0; a[i] = 2; return a[0];"
  ].all (fun body => (parse body).isNone) = true := by decide +kernel

-- Stable record guards, own properties, inherited names and shadowing.
example : (parse (chars! "const p = { x: 2 }; return !Array.isArray(p) && Object.hasOwn(p, \"x\");")).bind result =
    some (.bool true) := by decide +kernel
example : (parse (chars! "return Object.hasOwn({}, \"toString\");")).bind result =
    some (.bool false) := by decide +kernel
example : (parse (chars! "const a = [0]; return Array.isArray(a) && Object.hasOwn(a, \"length\");")).bind result =
    some (.bool true) := by decide +kernel
example : (parse (chars! "return Object.hasOwn([], \"0\");")).bind result =
    some (.bool false) := by decide +kernel
example : arrayValue [.bytes [1]] (.ref 0) = false := by decide +kernel
example : ownValue [.bytes [1]] (.ref 0) "length" = .ok false := by rfl
example : ownValue [.bytes [1]] (.ref 0) "0" = .ok true := by rfl
example (n : Int) (key : Name) : ownValue [] (.big n) key = .ok false := by rfl
example : ownValue [] .null "x" = .error .thrown := by rfl
example : (parse (chars! "const Array = {}; return Array.isArray([]);")).isNone := by decide +kernel
example : (parse (chars! "const Object = {}; return Object.hasOwn({}, \"x\");")).isNone := by decide +kernel
example : (parse (chars! "return Object.hasOwn({}, 0);")).isNone := by decide +kernel
example : (parse (chars! "return Array.isArray([], []);")).isNone := by decide +kernel

end JsCore.DenseTests
