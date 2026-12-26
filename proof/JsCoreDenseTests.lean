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

-- The concrete interpreter also handles integer own-slot reads and length.
example : (parse (chars! "const a = [3, 7]; const i = 1; return a[i] + a.length;")).bind result =
    some (.num 9) := by decide +kernel
example : (parse (chars! "const a = [3]; const alias = a; const i = 0; alias[0] = 5; return a[i];")).bind result =
    some (.num 5) := by decide +kernel
example : (parse (chars! "return [].length;")).bind result = some (.num 0) := by decide +kernel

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
    chars! "const a = [3]; const i = 4294967295; return a[i];",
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

-- A product alone can have an unmodelled sign of zero. Only immediate
-- addition of the literal +0 makes this product representable.
example : binary .mul (.num (-7)) (.num 0) = .error .stuck := by rfl
example : (parse (chars! "return -7 * 0 + 0;")).bind result = some (.num 0) := by decide +kernel
example : (parse (chars! "return 0 * -7 + 1;")).bind result = none := by decide +kernel
example : (parse (chars! "return 2147483647 * 2147483647 + 0;")).bind result =
    some (.num 4611686014132420608) := by decide +kernel
example : binary .mulAddZero (.num 9007199254740993) (.num 0) = .error .stuck := by rfl

-- At the upper boundary, an ordinary Number product rounds off the low bit.
private def limbProgram (expr : List Char) := parse
  (chars! "const a = 4294967295; const b = 4294967295; return " ++ expr ++ chars! ";")

private def limbTree (p : Program) := symExport 100 p "entry" "test" []

private def exactProduct := limbProgram (chars! "((a & 65535) * b + ((a >>> 16) * b << 16)) >>> 0")
private def roundedProduct := limbProgram (chars! "a * b >>> 0")

example : exactProduct.bind result = some (.num 1) := by decide +kernel
example : roundedProduct.bind result = some (.num 0) := by decide +kernel
example : exactProduct.bind limbTree =
    some (.ret (.toU32 (.sum .mul (.lit 4294967295) (.lit 4294967295)))) := by decide +kernel
example : roundedProduct.bind limbTree = none := by decide +kernel
example : (limbProgram (chars! "((a & 65534) * b + ((a >>> 16) * b << 16)) >>> 0")).bind limbTree =
    none := by decide +kernel
example : (limbProgram (chars! "((a & 65535) * b + ((a >>> 16) * a << 16)) >>> 0")).bind limbTree =
    none := by decide +kernel

-- (2^32 - 1)(2^32 + 1) = u64::MAX exactly. Raising the smaller factor
-- and lowering the larger by one instead produces the first overflowing value.
private def bigProduct (bound args : List Char) := parseProgramChars [("entry",
  chars! "function mul(a, b) { const s = a * b; if (s > " ++ bound ++
  chars! ") { throw new Error(\"Rust panic\"); } else {} return s; }" ++
  chars! "export function test() { return mul(" ++ args ++ chars! "); }")]

private def maxProduct := bigProduct (chars! "18446744073709551615n") (chars! "4294967295n,4294967297n")
private def tooBig := bigProduct (chars! "18446744073709551615n") (chars! "4294967296n,4294967296n")
private def widened := bigProduct (chars! "18446744073709551616n") (chars! "4294967296n,4294967296n")

example : maxProduct.bind result = some (.big 18446744073709551615) := by decide +kernel
example : ((maxProduct.bind limbTree).map Tree.canon) =
    some (.arith .mul (.big 4294967295) (.big 4294967297)) := by decide +kernel
example : checked .mul (some (.big 4294967296)) (some (.big 4294967296)) = .panic := by rfl
example : (tooBig.map fun p => match callExport 100 p "entry" "test" [] with
  | .error .thrown => true | _ => false) = some true := by decide +kernel
example : widened.bind result = some (.big 18446744073709551616) := by decide +kernel
example : widened.bind limbTree = none := by decide +kernel

/-- The emitted `% | 0` expression agrees with signed machine remainder.
The Rust overflow check for MIN % -1 belongs to the preceding guard. -/
theorem signedRemWord (x y : BitVec 32) (hy : y.toInt ≠ 0) :
    binary .remI32 (.num x.toInt) (.num y.toInt) = .ok (.num (x.srem y).toInt) := by
  have bound (z : BitVec 32) : z.toInt.natAbs ≤ 2 ^ 53 := by
    have h₁ : -2147483648 ≤ z.toInt := z.le_toInt
    have h₂ : z.toInt < 2147483648 := BitVec.toInt_lt
    omega
  rw [binary, ite_eq_left ⟨hy, bound x, bound y⟩, ← BitVec.toInt_srem]
  generalize x.srem y = r
  have bits : toUint32 r.toInt = r.toNat := by
    change (r.toInt % 2 ^ 32).toNat = r.toNat
    rw [BitVec.toInt_emod_two_pow, Int.toNat_natCast]
  change Except.ok (Value.num (ofInt32Bits ((toUint32 r.toInt ||| 0) % 4294967296))) = _
  rw [bits, Nat.or_zero, Nat.mod_eq_of_lt (show r.toNat < 4294967296 from r.isLt)]
  unfold ofInt32Bits
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> split <;> congr 2 <;> omega

example : (parse (chars! "return -7 % 3 | 0;")).bind result = some (.num (-1)) := by decide +kernel
example : (parse (chars! "return -6 % -3 | 0;")).bind result = some (.num 0) := by decide +kernel
example : (parse (chars! "return 7 % 3 | 0;")).bind limbTree =
    some (.ret (.bit .or (.rem (.lit 7) (.lit 3)) (.lit 0))) := by decide +kernel

-- Only the exact, complete shared signed-quotient initializer is recognized.
def quotientProgram := parseProgramChars [("entry",
  chars! "export function test(x, y) { const q = (x - x % y) / y | 0; return q; }")]

def quotientResult (x y : Input) : Option (Sum Fault Value) := do
  let p ← quotientProgram
  match callExport 100 p "entry" "test" [x, y] with
  | .ok (v, _) => some (.inr v)
  | .error e => some (.inl e)

example : quotientResult (.num (-7)) (.num 3) = some (.inr (.num (-2))) := by decide +kernel
example : quotientResult (.num 7) (.num (-3)) = some (.inr (.num (-2))) := by decide +kernel
example : quotientResult (.num (-7)) (.num (-3)) = some (.inr (.num 2)) := by decide +kernel
example : quotientResult (.num 1) (.num (-3)) = some (.inr (.num 0)) := by decide +kernel
-- The checked Rust overflow guard precedes this initializer. Its own | 0 wraps.
example : quotientResult (.num (-2147483648)) (.num (-1)) =
    some (.inr (.num (-2147483648))) := by decide +kernel

example : [
    (Input.num 7, Input.num 0), (.num (-2147483649), .num 1), (.num 1, .num 2147483648),
    (.str "7", .num 3), (.num 7, .bool true), (.big 7, .big 3)
  ].all (fun (x, y) => decide (quotientResult x y = some (.inl .stuck))) = true := by decide +kernel

example : [
    chars! "const q = (x - z % y) / y | 0;",
    chars! "const q = (x - x % y) / z | 0;",
    chars! "const q = (x - x % y) / y;",
    chars! "const q = (x - x % y) / y | 1;",
    chars! "const q = (x - x % y) / y | 0 + 1;",
    chars! "const q = 1 + (x - x % y) / y | 0;",
    chars! "const q = (f() - f() % y) / y | 0;",
    chars! "const q = (x - x % obj.y) / obj.y | 0;",
    chars! "const q = (x - x % Math) / Math | 0;",
    chars! "const q = x / y | 0;",
    chars! "const x = 1.5; const y = 2; const q = (x - x % y) / y | 0;"
  ].all (fun body => (parse body).isNone) = true := by decide +kernel

-- An inner binding is in the temporal dead zone from the start of its
-- block, including when an early return skips its declaration.
example : [
    chars! "export function t(x,y) { { const q = (x - x % y) / y | 0; return q; const x = 9; } }",
    chars! "export function t(x,y) { switch (x) { case 7: const q = (x - x % y) / y | 0; return q; case 3: const y = 0; return 3; } }",
    chars! "export function t(x) { const y = x; { return y; let y = 0; } }"
  ].all (fun source => (parseProgramChars [("entry", source)]).isNone) = true := by decide +kernel

-- Sibling blocks have separate scopes, so this remains legal.
example : ((parse (chars! "{ const x = 1; } { const x = 2; return x; }")).bind result) =
    some (.num 2) := by decide +kernel

-- Lexical scope ends even when a labelled break skips the end of the block.
example : ((parse (chars! "$b: { const x = 1; break $b; } const x = 2; return x;")).bind result) =
    some (.num 2) := by decide +kernel

-- A comment ends at CR, LS or PS too. The lexer must leave those unsupported
-- characters visible instead of hiding an expression that Node will run.
example : [
    chars! "const q = (x - x % y) / y | // end\r1 +\n 0;",
    chars! "const q = (x - x % y) / y | // end\u20281 +\n 0;",
    chars! "const q = (x - x % y) / y | // end\u20291 +\n 0;"
  ].all (fun body => (parse body).isNone) = true := by decide +kernel

example : ((parse (chars! "const q = 1 // ok\n + 2; return q;")).bind result) =
    some (.num 3) := by decide +kernel

-- Number >> sign-extends the low 32 bits. A negative odd operand
-- distinguishes flooring from truncation toward zero.
example : (parse (chars! "return -3 >> 1;")).bind result = some (.num (-2)) := by decide +kernel
example : (parse (chars! "return -3 >>> 1;")).bind result = some (.num 2147483646) := by decide +kernel
example : binary .shr (.num 4294967295) (.num 0) = .ok (.num (-1)) := by rfl
example : binary .shr (.num 2147483648) (.num (-1)) = .ok (.num (-1)) := by rfl
example : binary .shr (.num (-3)) (.num 32) = .ok (.num (-3)) := by rfl
example : binary .shr (.num 4294967297) (.num 33) = .ok (.num 0) := by rfl

-- BigInt keeps high bits and does not mask the count. Mixed operands and
-- negative BigInts are outside the evaluator's supported subset.
example : binary .shr (.big 4294967296) (.big 32) = .ok (.big 1) := by rfl
example : binary .shr (.big 8) (.num 1) = .error .stuck := by rfl
example : binary .shr (.num 8) (.big 1) = .error .stuck := by rfl
example : binary .shr (.big (-3)) (.big 1) = .error .stuck := by rfl
example : binary .shr (.big 8) (.big 64) = .error .stuck := by rfl

-- The upper 32 bits matter for both of these BigInt results.
private def bigOperation (expr : List Char) := parse
  (chars! "const a = 18446744073709551615n; const b = 2n; return " ++ expr ++ chars! ";")

private def wrapProduct := bigOperation (chars! "a * b % 18446744073709551616n")
example : wrapProduct.bind result = some (.big 18446744073709551614) := by decide +kernel
example : (wrapProduct.bind limbTree).map Tree.canon =
    some (.ret (.rem (.sum .mul (.big 18446744073709551615) (.big 2)) (.big 18446744073709551616))) :=
  by decide +kernel
example : (bigOperation (chars! "a * b % 18446744073709551615n")).bind limbTree = none := by decide +kernel
example : (bigOperation (chars! "a * b")).bind limbTree = none := by decide +kernel

private def bigXor := bigOperation (chars! "a ^ b")
example : bigXor.bind result = some (.big 18446744073709551613) := by decide +kernel
example : (bigXor.bind limbTree).map Tree.canon =
    some (.ret (.bit .xor (.big 18446744073709551615) (.big 2))) := by decide +kernel
example : (bigOperation (chars! "a ^ 2")).bind limbTree = none := by decide +kernel

-- Converting to Number before reducing the BigInt would lose low bits.
private def lifted := parse (chars! "return BigInt(4294967295);")
example : lifted.bind result = some (.big 4294967295) := by decide +kernel
example : lifted.bind limbTree =
    some (.ret (.toBig (.lit 4294967295))) := by decide +kernel
example : (parse (chars! "const BigInt = 0; return BigInt(1);")).isNone := by decide +kernel
example : (parse (chars! "return BigInt(0 - 1);")).bind result = some (.big (-1)) := by decide +kernel
example : (parse (chars! "return BigInt(0 - 1);")).bind limbTree = none := by decide +kernel
example : (parse (chars! "return Number(9007199254740992n);")).bind result =
    some (.num 9007199254740992) := by decide +kernel
example : (parse (chars! "return Number(9007199254740993n);")).map (fun p =>
    match callExport 100 p "entry" "test" [] with
    | .error .stuck => true | _ => false) = some true := by decide +kernel

private def truncateWord (m k : List Char) := parseProgramChars [("entry",
  chars! "function narrow(n) { if (typeof n === \"bigint\") { const r = n % " ++ m ++
  chars! "; return Number(r); } else {} return n % " ++ k ++
  chars! "; } export function test() { return narrow(18446744073709551615n); }")]

private def lowByte := truncateWord (chars! "256n") (chars! "256")
private def lowWord := truncateWord (chars! "4294967296n") (chars! "4294967296")
example : lowByte.bind result = some (.num 255) := by decide +kernel
example : lowWord.bind result = some (.num 4294967295) := by decide +kernel
example : lowByte.bind limbTree =
    some (.ret (.narrowBig 256 (.big 18446744073709551615))) := by decide +kernel
example : lowWord.bind limbTree =
    some (.ret (.narrowBig 4294967296 (.big 18446744073709551615))) := by decide +kernel
example : (truncateWord (chars! "255n") (chars! "255")).bind limbTree = none := by decide +kernel
example : (truncateWord (chars! "256n") (chars! "4294967296")).bind limbTree = none := by decide +kernel

end JsCore.DenseTests
