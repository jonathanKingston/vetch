/-!
# JsCore: one JavaScript semantics for every emitted module

This is the single executable JavaScript specification that the emitter's
outputs are checked against. The symbolic executor in `JsCoreSym.lean` is
proved sound against it, and every counter certificate and the scanner
certificate go through that executor; `JsLoops.lean` remains only for the
opt-in shared scanner check.

It covers the subset the emitter, the Lean scalar runtime and the input guards
print: module imports and exports, function declarations, block-scoped `let`
and `const`, assignment (`=`, `+=`, `-=`) to locals and object fields, `if`,
labelled `while`, `switch` with JavaScript fall-through, `break`, `continue`,
`return`, `throw`, calls, object literals, fixed dense array literals and own-slot accesses,
`Uint8Array` length and indexing,
`+`, `-`, `*`, `%`, `&`, `|`, `^`, `<<`, `>>`, `>>>`, comparisons, strict equality, `!`, `&&`, `||`, `typeof`,
`Number.isInteger`, `Array.isArray`, `Object.hasOwn` with a literal key, `Object.keys` on ordinary records, exact `BigInt(x)` and `Number(x)` conversions, `s.isWellFormed()` on strings, `instanceof Uint8Array` and `new Error(...)`.

## Fidelity rules

The model is exact where it gives an answer and **stuck** where it does not
model JavaScript. A stuck evaluation is never claimed to match an engine. In
particular:

* Numbers are integers. `+` and `-` are exact while the result's magnitude is
  at most `2^53`, where every integer is a double; beyond that the result is
  stuck. Multiplication on safe integers rounds to binary64. A product
  that evaluates to negative zero is stuck unless an immediate `+ 0`
  converts it to positive zero. `NaN`, fractions and infinities cannot arise.
* Operators never coerce: `<` needs two numbers, `!` and conditions need a
  Boolean, a property read needs an own property. Anything else is stuck.
* String values represent Unicode scalar sequences. On those receivers the
  intrinsic `String.prototype.isWellFormed` returns true. A lone surrogate
  is outside the domain. We assume the intrinsic is unmodified, and leave
  a method call on a non-string receiver stuck.
* Locals may not shadow one another, so block scoping is the prefix of the
  local list that existed when the block started.
* The globals `undefined`, `Number`, `BigInt`, `Array`, `Uint8Array`, `Error`, `TypeError` and
  `RangeError` are assumed to be the unmodified built-ins.
* `Array.isArray` observes the array brand of modeled dense arrays only. Proxies
  (including revoked proxies), exotic objects and host mutation of intrinsics
  are outside the model. It does not inspect array properties or prototypes.
* Dense arrays have no inherited index properties. Computed reads use integer
  indices from 0 through 4294967294. Missing slots in this range yield
  `undefined`. Other numeric property names are outside this rule.
* `Object.keys` models ordinary records with distinct own enumerable string
  data properties in creation order. It sorts array-index keys before the
  other names. It does not model coercions, proxy traps, getters, non-enumerable
  properties, symbols, or host mutation of intrinsics. Other object kinds
  are stuck rather than assigned an incomplete enumeration.

Early (load-time) errors that JavaScript reports for this syntax are checked
statically by `Program.wellFormed`, so the model never runs a module an engine
would refuse to load.

`tools/js_core_fuzz.mjs` runs random programs through Node and through this
file (via `JsCoreRun.lean`) and fails on any disagreement. This file uses only
Lean's core library.
-/
namespace JsCore

abbrev Name := String

/-! ## Syntax -/

inductive Ctor where
  | error | typeError | rangeError
  deriving DecidableEq, Repr

inductive Lit where
  | num (n : Int)
  | str (s : String)
  /-- A BigInt literal such as `255n`. -/
  | big (n : Int)
  deriving DecidableEq, Repr

inductive BinOp where
  | add | sub | lt | gt | le | ge | strictEq | strictNe
  /-- `%`, modelled for a non-negative dividend and a positive divisor only. -/
  | rem
  /-- `(x % y) | 0` converts a possibly negative zero to the Number +0. -/
  | remI32
  /-- `&`, `|`, `^` and `>>>` on integers, through ToInt32 / ToUint32. -/
  | band | bor | bxor | ushr
  /-- `<<`: masked on numbers and exact on non-negative BigInts. -/
  | shl
  /-- `*` of safe integers, rounded to a double. -/
  | mul
  /-- `(x * y) + 0` on safe integers. The addition converts -0 to +0
      and preserves every other finite binary64 product, even after rounding. -/
  | mulAddZero
  /-- `>>`: sign-extending on numbers and exact on non-negative BigInts. -/
  | shr
  deriving DecidableEq, Repr

/-- A dense literal has own data properties "0", "1", ... . We only model
access to existing slots, never holes, growth, length writes or array methods. -/
inductive ObjectKind where
  | record | dense
  deriving DecidableEq, Repr

/-- The `Map` and `WeakMap` methods modeled. -/
inductive MapOp where
  | get | has | set
  deriving DecidableEq, Repr

inductive Expr where
  | lit (value : Lit)
  | bool (b : Bool)
  | undef
  | null
  | var (name : Name)
  | field (object : Expr) (key : Name)
  | index (object : Expr) (offset : Expr)
  | object (kind : ObjectKind) (fields : List (Name × Expr))
  | call (callee : Name) (args : List Expr)
  /-- `Number.isInteger(arg)` -/
  | isInteger (arg : Expr)
  /-- `arg instanceof Uint8Array` -/
  | isBytes (arg : Expr)
  | newError (ctor : Ctor) (args : List Expr)
  | typeOf (arg : Expr)
  | not (arg : Expr)
  | bin (op : BinOp) (left right : Expr)
  | and (left right : Expr)
  | or (left right : Expr)
  /-- `Number(arg)` accepts an existing number or an exactly representable BigInt. -/
  | toNumber (arg : Expr)
  | isWellFormed (receiver : Expr)
  | isArray (arg : Expr)
  | hasOwn (arg : Expr) (key : Name)
  /-- `test ? yes : no`: only a Boolean test is modeled. -/
  | cond (test yes no : Expr)
  /-- Integer division of a nonnegative left operand by a positive right operand.
      Models `Math.floor(left / right)` and the magnitude step in the parsed
      signed quotient declaration. -/
  | floorDiv (left right : Expr)
  /-- A module-level `const`, read from the module's instance. -/
  | global (name : Name)
  /-- `new Map()`, or `new WeakMap()` when `weak`. -/
  | newMap (weak : Bool)
  /-- `receiver.get(..)`, `.has(..)` or `.set(..)` on a `Map` or `WeakMap`. -/
  | mapCall (op : MapOp) (receiver : Expr) (args : List Expr)
  /-- `receiver.charCodeAt(index)`: the UTF-16 code unit of a string at an
  index inside it (outside, JavaScript gives `NaN`, which is not modeled). -/
  | charCodeAt (receiver index : Expr)
  /-- `((v, n) => Array(n).fill(v))(value, len)`: a fresh dense array of
  `len` copies of `value`, for a length that is an array index count
  (`0 ≤ len < 2^32`; other numbers throw a `RangeError`, not modeled). -/
  | arrayFill (value len : Expr)
  /-- `BigInt(arg)` on integer Numbers in the exact range. -/
  | toBigInt (arg : Expr)
  /-- `void Array.prototype.sort.call(array, (a, b) => a - b)`: sorts a dense
  array of numbers in place, ascending, and gives `undefined`. ES2019 requires
  a stable sort; for numbers a stable sort's result is the ascending order, and
  the comparator's `a - b` has the sign of the comparison for every finite
  number. Other contents (holes, non-numbers) are not modeled. With
  `descending`, the comparator is `(a, b) => b - a`. -/
  | sortNumbers (descending : Bool) (array : Expr)
  /-- The unmodified `Object.keys(arg)`, on an ordinary modelled record. -/
  | ownKeys (arg : Expr)
  deriving Repr

inductive AssignOp where
  | set | add | sub
  deriving DecidableEq, Repr

inductive Target where
  | var (name : Name)
  | field (object : Expr) (key : Name)
  deriving Repr

inductive Stmt where
  | decl (constant : Bool) (bindings : List (Name × Option Expr))
  | assign (target : Target) (op : AssignOp) (value : Expr)
  | eval (e : Expr)
  | block (body : List Stmt)
  | branch (cond : Expr) (yes : Stmt) (no : Option Stmt)
  | loop (label : Option Name) (cond : Expr) (body : Stmt)
  | switch (subject : Expr) (clauses : List (Option Lit × List Stmt))
  | brk (label : Option Name)
  | cont (label : Option Name)
  | ret (value : Option Expr)
  | throw (value : Expr)
  /-- `l: { ... }`: a labelled block, left early by `break l`. -/
  | labeled (label : Name) (body : Stmt)
  deriving Repr

inductive Value where
  | num (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | undef
  | null
  | ref (address : Nat)
  /-- A BigInt. -/
  | big (n : Int)
  deriving DecidableEq, Repr

inductive Obj where
  | record (fields : List (Name × Value))
  | dense (fields : List (Name × Value))
  | bytes (contents : List Nat)
  | error (ctor : Ctor)
  /-- A `Map`: its entries in insertion order, with distinct keys. -/
  | map (entries : List (Value × Value))
  /-- A `WeakMap`: object keys (heap addresses), in insertion order. -/
  | weakMap (entries : List (Nat × Value))
  deriving Repr

structure Function where
  name : Name
  params : List Name
  body : List Stmt
  deriving Repr

structure Import where
  source : String
  /-- Pairs of the name exported by `source` and the local binding. -/
  names : List (Name × Name)
  deriving Repr

structure Module where
  imports : List Import
  functions : List Function
  /-- Pairs of local name and exported name. -/
  exports : List (Name × Name)
  /-- Module-level `const` declarations, in order. -/
  consts : List (Name × Expr) := []
  /-- Their values once the module is instantiated (`instantiate`). -/
  globals : List (Name × Value) := []
  deriving Repr

/-- Modules keyed by the exact import specifier that names them. -/
abbrev Program := List (String × Module)

/-! ## Values and state -/

def ObjectKind.make : ObjectKind → List (Name × Value) → Obj
  | .record => Obj.record
  | .dense => Obj.dense

abbrev Heap := List Obj

/-- `thrown` is a JavaScript exception. `stuck` means evaluation left the
modeled subset; `fuel` means the evaluation bound ran out. Neither of the last
two is a claim about JavaScript. -/
inductive Fault where
  | thrown
  | stuck
  | fuel
  deriving DecidableEq, Repr

structure Binding where
  name : Name
  constant : Bool
  value : Value
  deriving Repr

abbrev Locals := List Binding

inductive Flow where
  | next
  | brk (label : Option Name)
  | cont (label : Option Name)
  | ret (value : Value)
  deriving Repr

/-- Every integer of at most this magnitude is exactly representable. -/
def exactLimit : Int := 9007199254740992

def exact (n : Int) : Except Fault Value :=
  if -exactLimit ≤ n ∧ n ≤ exactLimit then .ok (.num n) else .error .stuck

/-- The double nearest the integer `n` (ties to even), for `|n| < 2^1024`: past
2^53 only 53 significant bits are kept. -/
def roundDouble (n : Int) : Int :=
  let a := n.natAbs
  if a ≤ 2 ^ 53 then n else
    let e := Nat.log2 a - 52
    let q := a / 2 ^ e
    let r := a % 2 ^ e
    let half := 2 ^ (e - 1)
    let q' := if r > half ∨ (r = half ∧ q % 2 = 1) then q + 1 else q
    let m : Int := ((q' * 2 ^ e : Nat) : Int)
    if n < 0 then -m else m

def Lit.value : Lit → Value
  | .num n => .num n
  | .str s => .str s
  | .big n => .big n

def lookup (ls : Locals) (n : Name) : Except Fault Value :=
  match ls.find? (·.name == n) with
  | some b => .ok b.value
  | none => .error .stuck

/-- Assigning a `const` binding throws a `TypeError`. -/
def store : Locals → Name → Value → Except Fault Locals
  | [], _, _ => .error .stuck
  | b :: rest, n, v =>
      if b.name == n then
        if b.constant then .error .thrown else .ok ({ b with value := v } :: rest)
      else do return b :: (← store rest n v)

/-- The lexer supplies digits only. For an arbitrary key, also check the
canonical round trip. This fold, unlike String.toNat?, reduces in the kernel. -/
def decimalValue (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- A string's UTF-16 code units, as JavaScript indexes it: one unit for a
scalar below `0x10000`, a surrogate pair otherwise. -/
def utf16Units (c : Char) : List Nat :=
  if c.toNat < 0x10000 then [c.toNat]
  else [0xD800 + (c.toNat - 0x10000) / 0x400, 0xDC00 + (c.toNat - 0x10000) % 0x400]

def utf16 (s : String) : List Nat := s.toList.flatMap utf16Units

def getField (h : Heap) (v : Value) (key : Name) : Except Fault Value :=
  match v with
  | .str s => if key == "length" then .ok (.num (utf16 s).length) else .error .stuck
  | .ref a => match h[a]? with
    | some (.record fields) => match fields.lookup key with
      | some v => .ok v
      | none => .error .stuck
    | some (.dense fields) => match fields.lookup key with
      | some v => .ok v
      -- Only fixed, contiguous own slots can be created, with no extension or deletion.
      | none => if key == "length" then .ok (.num fields.length) else .error .stuck
    | some (.bytes contents) =>
        if key == "length" then .ok (.num contents.length) else
        -- The parser represents a literal numeric subscript as its property
        -- name. Keep the same Uint8Array behaviour as a dynamic index.
        let i := decimalValue key.toList
        if toString i == key then .ok ((contents[i]?.map (fun n => Value.num n)).getD .undef)
        else .error .stuck
    | some (.map entries) => if key == "size" then .ok (.num entries.length) else .error .stuck
    | _ => .error .stuck
  -- Reading a property of `undefined` or `null` throws a `TypeError`.
  | .undef | .null => .error .thrown
  | _ => .error .stuck

def setFieldIn : List (Name × Value) → Name → Value → List (Name × Value)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k, v) :: rest else (k', v') :: setFieldIn rest k v

def setField (h : Heap) (v : Value) (key : Name) (value : Value) : Except Fault Heap :=
  match v with
  | .ref a => match h[a]? with
    | some (.record fields) => .ok (h.set a (.record (setFieldIn fields key value)))
    | some (.dense fields) =>
        if (fields.lookup key).isSome then .ok (h.set a (.dense (setFieldIn fields key value)))
        else .error .stuck
    | _ => .error .stuck
  -- Strict-mode code throws a `TypeError` when it writes a property of a
  -- primitive, `undefined` or `null`.
  | _ => .error .thrown

def getIndex (h : Heap) (v i : Value) : Except Fault Value :=
  match v, i with
  | .ref a, .num i => match h[a]? with
    | some (.bytes contents) =>
        if 0 ≤ i then
          match contents[i.toNat]? with
          | some x => .ok (.num x)
          | none => .ok .undef
        else .ok .undef
    -- A dense array's slot `i`, `undefined` past its end (no hole and no
    -- inherited index property is modeled).
    | some (.dense fields) =>
        if 0 ≤ i then
          match fields.lookup (toString i.toNat) with
          | some x => .ok x
          | none => if i < 4294967295 then .ok .undef else .error .stuck
        else .error .stuck
    | _ => .error .stuck
  | .undef, _ | .null, _ => .error .thrown
  | _, _ => .error .stuck

def typeName : Value → String
  | .num _ => "number"
  | .bool _ => "boolean"
  | .str _ => "string"
  | .undef => "undefined"
  | .null => "object"
  | .ref _ => "object"
  | .big _ => "bigint"

def isBytesValue (h : Heap) : Value → Bool
  | .ref a => match h[a]? with
    | some (.bytes _) => true
    | _ => false
  | _ => false

/-- ECMAScript array index key: a canonical decimal integer below 2^32−1. -/
def ownArrayIndex (key : Name) : Option Nat :=
  let digits := key.toList
  if digits.isEmpty || !(digits.all (fun c => '0' ≤ c && c ≤ '9')) then none else
  let n := decimalValue digits
  if n < 4294967295 && toString n == key then some n else none

def orderedRecordKeys (keys : List Name) : List Name :=
  let indices := keys.filterMap (fun k => (ownArrayIndex k).map (fun n => (n, k)))
  let others := keys.filter (fun k => (ownArrayIndex k).isNone)
  (indices.mergeSort (fun x y => x.1 ≤ y.1)).map Prod.snd ++ others

def recordOwnKeys (h : Heap) : Value → Except Fault (List Name)
  | .ref a => match h[a]? with
    | some (.record fs) =>
        let keys := fs.map Prod.fst
        if keys.Nodup && !keys.contains "__proto__" then .ok (orderedRecordKeys keys) else .error .stuck
    | _ => .error .stuck
  | .null | .undef => .error .thrown
  | _ => .error .stuck
/-- Insert `x` after the elements not greater than it: a stable insertion. -/
def insertNum (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertNum x ys

/-- The ascending order of a list of numbers (insertion sort). -/
def sortNums (l : List Int) : List Int := l.foldl (fun acc x => insertNum x acc) []

/-- What sorting with `(a, b) => a - b` (or `b - a` when `descending`) leaves. -/
def orderNums (descending : Bool) (ns : List Int) : List Int :=
  if descending then (sortNums ns).reverse else sortNums ns

/-- A dense array's slots `"0"`, `"1"`, ... holding these numbers. -/
def numSlots (ns : List Int) : List (Name × Value) :=
  ns.zipIdx.map fun (n, i) => (toString i, .num n)

/-- The numbers a dense array's slots hold, when they are `"0"`, `"1"`, ...
in order and each holds a number. -/
def slotNums (fs : List (Name × Value)) : Option (List Int) := do
  let ns ← fs.mapM fun (_, v) => match v with | .num n => some n | _ => none
  if fs.map (·.1) = (List.range fs.length).map toString then some ns else none

/-- Only ordinary arrays are arrays. Typed arrays are distinct. -/
def arrayValue (h : Heap) : Value → Bool
  | .ref a => match h[a]? with
    | some (.dense _) => true
    | _ => false
  | _ => false

/-- Own data properties of modeled objects, without consulting the prototype.
    Avoid claiming properties of a boxed string or an error object. -/
def ownValue (h : Heap) (v : Value) (key : Name) : Except Fault Bool :=
  match v with
  | .ref a => match h[a]? with
    | some (.record fields) => .ok (fields.lookup key).isSome
    | some (.dense fields) => .ok (key == "length" || (fields.lookup key).isSome)
    | some (.bytes contents) =>
        let i := decimalValue key.toList
        .ok (toString i == key && decide (i < contents.length))
    | _ => .error .stuck
  | .null | .undef => .error .thrown
  | .num _ | .bool _ | .big _ => .ok false
  | .str _ => .error .stuck

/-- ToUint32 of an integer: its residue modulo `2^32`. -/
def toUint32 (n : Int) : Nat := (n % 4294967296).toNat

/-- The signed 32-bit integer with this bit pattern (`n < 2^32`). -/
def ofInt32Bits (n : Nat) : Int := if n < 2147483648 then n else (n : Int) - 4294967296

/-- `x op y` for `&`, `|` and `^`: both operands go through ToInt32, and
the result is the signed 32-bit integer of the combined bit patterns.
Working on the unsigned patterns gives the same bits. -/
def bitwise (f : Nat → Nat → Nat) (x y : Int) : Value :=
  .num (ofInt32Bits (f (toUint32 x) (toUint32 y) % 4294967296))

/-- Number::toString of a safe integer (at most `2^53` in magnitude): its
decimal digits, after `-` when negative. Past `2^53` JavaScript prints the
shortest digits that read back as the double, which may differ. -/
def intDecimal (n : Int) : String :=
  if n < 0 then "-" ++ toString n.natAbs else toString n.natAbs

def binary : BinOp → Value → Value → Except Fault Value
  | .add, .num x, .num y => exact (x + y)
  | .sub, .num x, .num y => exact (x - y)
  | .lt, .num x, .num y => .ok (.bool (decide (x < y)))
  | .gt, .num x, .num y => .ok (.bool (decide (x > y)))
  | .le, .num x, .num y => .ok (.bool (decide (x ≤ y)))
  | .ge, .num x, .num y => .ok (.bool (decide (x ≥ y)))
  | .strictEq, x, y => .ok (.bool (decide (x = y)))
  | .strictNe, x, y => .ok (.bool (decide (x ≠ y)))
  -- A negative dividend may give `-0`, a zero divisor `NaN`: both are unmodelled.
  | .rem, .num x, .num y => if 0 ≤ x ∧ 0 < y then .ok (.num (x % y)) else .error .stuck
  -- In the fused expression no code can observe the sign of a zero
  -- remainder before ToInt32. A zero divisor remains outside the model.
  | .remI32, .num x, .num y =>
    if y ≠ 0 ∧ x.natAbs ≤ 2 ^ 53 ∧ y.natAbs ≤ 2 ^ 53 then
      .ok (bitwise Nat.lor (x.tmod y) 0)
    else .error .stuck
  | .band, .num x, .num y => .ok (bitwise Nat.land x y)
  | .bor, .num x, .num y => .ok (bitwise Nat.lor x y)
  | .bxor, .num x, .num y => .ok (bitwise Nat.xor x y)
  -- The shift count is ToUint32 of the right operand, masked to five bits.
  | .ushr, .num x, .num y => .ok (.num ((toUint32 x) >>> (toUint32 y % 32)))
  -- Number::signedRightShift applies ToInt32 before sign extension.
  -- Lean's Int shift floors division by a power of two, including for negative inputs.
  | .shr, .num x, .num y => .ok (.num (ofInt32Bits (toUint32 x) >>> (toUint32 y % 32)))
  -- Shifting the unsigned pattern and keeping 32 bits gives the same bits as ToInt32.
  | .shl, .num x, .num y => .ok (.num (ofInt32Bits ((toUint32 x <<< (toUint32 y % 32)) % 4294967296)))
  -- A product of safe integers, rounded to a double as JavaScript does; `-0`
  -- (zero times a negative) is unmodelled.
  | .mul, .num x, .num y =>
    if x.natAbs ≤ 2 ^ 53 ∧ y.natAbs ≤ 2 ^ 53 ∧ ¬ (x * y = 0 ∧ (x < 0 ∨ y < 0)) then
      .ok (.num (roundDouble (x * y)))
    else .error .stuck
  | .mulAddZero, .num x, .num y =>
    if x.natAbs ≤ 2 ^ 53 ∧ y.natAbs ≤ 2 ^ 53 then
      .ok (.num (roundDouble (x * y)))
    else .error .stuck
  -- BigInt arithmetic is exact; comparisons of two BigInts compare their values.
  | .add, .big x, .big y => .ok (.big (x + y))
  | .sub, .big x, .big y => .ok (.big (x - y))
  | .mul, .big x, .big y => .ok (.big (x * y))
  -- Nonnegative BigInts use all bits of both operands, without a Number conversion.
  | .bxor, .big x, .big y =>
    if 0 ≤ x ∧ 0 ≤ y then .ok (.big (Nat.xor x.toNat y.toNat)) else .error .stuck
  | .rem, .big x, .big y => if 0 ≤ x ∧ 0 < y then .ok (.big (x % y)) else .error .stuck
  -- This subset only needs non-negative BigInts and counts below 64.
  -- Unlike a Number shift, the BigInt shift itself never truncates to a word.
  | .shl, .big x, .big y =>
    if 0 ≤ x ∧ 0 ≤ y ∧ y < 64 then .ok (.big (x.toNat <<< y.toNat : Nat)) else .error .stuck
  | .shr, .big x, .big y =>
    if 0 ≤ x ∧ 0 ≤ y ∧ y < 64 then .ok (.big (x.toNat >>> y.toNat : Nat)) else .error .stuck
  | .lt, .big x, .big y => .ok (.bool (decide (x < y)))
  | .gt, .big x, .big y => .ok (.bool (decide (x > y)))
  | .le, .big x, .big y => .ok (.bool (decide (x ≤ y)))
  | .ge, .big x, .big y => .ok (.bool (decide (x ≥ y)))
  -- `+` with a string operand concatenates; an integral Number operand is
  -- converted by Number::toString, modelled for safe integers only.
  | .add, .str x, .str y => .ok (.str (x ++ y))
  | .add, .str x, .num n => if n.natAbs ≤ 9007199254740992 then .ok (.str (x ++ intDecimal n)) else .error .stuck
  | .add, .num n, .str y => if n.natAbs ≤ 9007199254740992 then .ok (.str (intDecimal n ++ y)) else .error .stuck
  -- A Boolean operand is converted to "true" or "false".
  | .add, .str x, .bool b => .ok (.str (x ++ toString b))
  | .add, .bool b, .str y => .ok (.str (toString b ++ y))
  | _, _, _ => .error .stuck

def combine : AssignOp → Value → Value → Except Fault Value
  | .set, _, v => .ok v
  | .add, old, v => binary .add old v
  | .sub, old, v => binary .sub old v

/-- JavaScript binds missing arguments to `undefined` and ignores extras. -/
def bindParams : List Name → List Value → Locals
  | [], _ => []
  | p :: ps, [] => ⟨p, false, .undef⟩ :: bindParams ps []
  | p :: ps, v :: vs => ⟨p, false, v⟩ :: bindParams ps vs

/-- The statements a `switch` runs: from the first clause whose label strictly
equals the subject, otherwise from `default`, falling through to the end. -/
def switchFrom (clauses : List (Option Lit × List Stmt)) (subject : Value) : List Stmt :=
  match clauses.findIdx? (fun c => c.1.map Lit.value == some subject) with
  | some i => (clauses.drop i).flatMap (·.2)
  | none => match clauses.findIdx? (·.1.isNone) with
    | some i => (clauses.drop i).flatMap (·.2)
    | none => []

/-- A fresh `WeakMap` when `weak`, otherwise a fresh `Map`. -/
def Obj.newMap (weak : Bool) : Obj := if weak then .weakMap [] else .map []

/-- `set` on a `Map` or `WeakMap`: an existing key keeps its place. -/
def setEntry {α : Type} [BEq α] : List (α × Value) → α → Value → List (α × Value)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k', v) :: rest else (k', v') :: setEntry rest k v

/-- A `Map` or `WeakMap` method. Keys compare by SameValueZero, which is
structural equality on the modeled values (there is no `NaN` or `-0`). A
`WeakMap` key must be an object: reading with another key misses, and
setting one throws a `TypeError`. -/
def mapCall (h : Heap) (op : MapOp) (receiver : Value) (args : List Value) : Except Fault (Value × Heap) :=
  match receiver with
  | .ref a => match h[a]?, op, args with
    | some (.map es), .get, [k] => .ok ((es.lookup k).getD .undef, h)
    | some (.map es), .has, [k] => .ok (.bool (es.lookup k).isSome, h)
    | some (.map es), .set, [k, v] => .ok (.ref a, h.set a (.map (setEntry es k v)))
    | some (.weakMap es), .get, [.ref k] => .ok ((es.lookup k).getD .undef, h)
    | some (.weakMap _), .get, [_] => .ok (.undef, h)
    | some (.weakMap es), .has, [.ref k] => .ok (.bool (es.lookup k).isSome, h)
    | some (.weakMap _), .has, [_] => .ok (.bool false, h)
    | some (.weakMap es), .set, [.ref k, v] => .ok (.ref a, h.set a (.weakMap (setEntry es k v)))
    | some (.weakMap _), .set, [_, _] => .error .thrown
    | _, _, _ => .error .stuck
  -- Calling a method of `undefined` or `null` throws a `TypeError`.
  | .undef | .null => .error .thrown
  | _ => .error .stuck

/-! ## Linking -/

def Module.function? (m : Module) (n : Name) : Option Function :=
  m.functions.find? (·.name == n)

/-- The function a name denotes in a module: a local declaration, or an
imported binding followed through the source module's exports. -/
def resolve (p : Program) : Nat → String → Name → Option (String × Function)
  | 0, _, _ => none
  | fuel + 1, path, n => do
      let m ← p.lookup path
      match m.function? n with
      | some f => some (path, f)
      | none =>
        let (source, exported) ← m.imports.findSome? fun i =>
          (i.names.find? (·.2 == n)).map fun (e, _) => (i.source, e)
        let target ← p.lookup source
        let (localName, _) ← target.exports.find? (·.2 == exported)
        resolve p fuel source localName

/-! ## Evaluation -/

mutual
def evalExpr : Nat → Program → String → Locals → Heap → Expr → Except Fault (Value × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | f + 1, p, path, ls, h, e =>
    match e with
    | .lit l => .ok (l.value, h)
    | .bool b => .ok (.bool b, h)
    | .undef => .ok (.undef, h)
    | .null => .ok (.null, h)
    | .var n => do return (← lookup ls n, h)
    | .field o k => do
        let (v, h) ← evalExpr f p path ls h o
        return (← getField h v k, h)
    | .index o i => do
        let (v, h) ← evalExpr f p path ls h o
        let (iv, h) ← evalExpr f p path ls h i
        return (← getIndex h v iv, h)
    | .object kind fields => do
        let (vs, h) ← evalFields f p path ls h fields
        return (.ref h.length, h ++ [kind.make vs])
    | .call c args => do
        let (vs, h) ← evalList f p path ls h args
        callFunction f p path c vs h
    | .isInteger a => do
        let (v, h) ← evalExpr f p path ls h a
        return (.bool (match v with | .num _ => true | _ => false), h)
    | .isBytes a => do
        let (v, h) ← evalExpr f p path ls h a
        return (.bool (isBytesValue h v), h)
    | .newError c args => do
        let (vs, h) ← evalList f p path ls h args
        -- Only a string message is modeled; any other argument is converted.
        if vs.all (fun v => match v with | .str _ => true | _ => false) then
          return (.ref h.length, h ++ [.error c])
        else .error .stuck
    | .typeOf a => do
        let (v, h) ← evalExpr f p path ls h a
        return (.str (typeName v), h)
    | .not a => do
        let (v, h) ← evalExpr f p path ls h a
        match v with
        | .bool b => return (.bool !b, h)
        | _ => .error .stuck
    | .bin op l r => do
        let (x, h) ← evalExpr f p path ls h l
        let (y, h) ← evalExpr f p path ls h r
        return (← binary op x y, h)
    | .and l r => do
        let (x, h) ← evalExpr f p path ls h l
        match x with
        | .bool false => return (x, h)
        | .bool true => evalExpr f p path ls h r
        | _ => .error .stuck
    | .or l r => do
        let (x, h) ← evalExpr f p path ls h l
        match x with
        | .bool true => return (x, h)
        | .bool false => evalExpr f p path ls h r
        | _ => .error .stuck
    | .toNumber a => do
        let (v, h) ← evalExpr f p path ls h a
        match v with
        | .num n => return (.num n, h)
        | .big n => return (← exact n, h)
        | _ => .error .stuck
    | .isWellFormed a => do
        let (v, h) ← evalExpr f p path ls h a
        match v with
        | .str _ => return (.bool true, h)
        | _ => .error .stuck
    | .isArray a => do
        let (v, h) ← evalExpr f p path ls h a
        return (.bool (arrayValue h v), h)
    | .hasOwn a key => do
        let (v, h) ← evalExpr f p path ls h a
        return (.bool (← ownValue h v key), h)
    | .cond c y n => do
        let (v, h) ← evalExpr f p path ls h c
        match v with
        | .bool true => evalExpr f p path ls h y
        | .bool false => evalExpr f p path ls h n
        | _ => .error .stuck
    | .floorDiv a b => do
        let (x, h) ← evalExpr f p path ls h a
        let (y, h) ← evalExpr f p path ls h b
        match x, y with
        -- Below 2^53 the rounded quotient never crosses an integer, so the
        -- floor of JavaScript's `/` is the exact integer quotient.
        | .num x, .num y => if 0 ≤ x ∧ x ≤ exactLimit ∧ 0 < y then return (.num (x / y), h) else .error .stuck
        | _, _ => .error .stuck
    | .global n => match p.lookup path with
      | some m => match m.globals.lookup n with
        | some v => .ok (v, h)
        | none => .error .stuck
      | none => .error .stuck
    | .newMap weak => .ok (.ref h.length, h ++ [Obj.newMap weak])
    | .mapCall op r args => do
        let (rv, h) ← evalExpr f p path ls h r
        let (vs, h) ← evalList f p path ls h args
        mapCall h op rv vs
    | .charCodeAt a i => do
        let (x, h) ← evalExpr f p path ls h a
        let (y, h) ← evalExpr f p path ls h i
        match x, y with
        | .str s, .num n => match (utf16 s)[n.toNat]? with
          | some u => if 0 ≤ n then return (.num u, h) else .error .stuck
          | none => .error .stuck
        | _, _ => .error .stuck
    | .arrayFill a n => do
        let (x, h) ← evalExpr f p path ls h a
        let (y, h) ← evalExpr f p path ls h n
        match y with
        | .num k =>
          if 0 ≤ k ∧ k < 4294967296 then
            .ok (.ref h.length, h ++ [.dense ((List.range k.toNat).map fun i => (toString i, x))])
          else .error .stuck
        | _ => .error .stuck
    | .toBigInt a => do
        let (v, h) ← evalExpr f p path ls h a
        match v with
        | .num n => if -exactLimit ≤ n ∧ n ≤ exactLimit then return (.big n, h) else .error .stuck
        | _ => .error .stuck
    | .sortNumbers d a => do
        let (v, h) ← evalExpr f p path ls h a
        match v with
        | .ref r => match h[r]? with
          | some (.dense fs) => match slotNums fs with
            | some ns => return (.undef, h.set r (.dense (numSlots (orderNums d ns))))
            | none => .error .stuck
          | _ => .error .stuck
        | _ => .error .stuck

    | .ownKeys a => do
        let (v, h) ← evalExpr f p path ls h a
        let keys ← recordOwnKeys h v
        let fields := keys.zipIdx.map (fun (k, i) => (toString i, Value.str k))
        return (.ref h.length, h ++ [.dense fields])

def evalList : Nat → Program → String → Locals → Heap → List Expr → Except Fault (List Value × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | _ + 1, _, _, _, h, [] => .ok ([], h)
  | f + 1, p, path, ls, h, e :: rest => do
      let (v, h) ← evalExpr f p path ls h e
      let (vs, h) ← evalList f p path ls h rest
      return (v :: vs, h)

def evalFields : Nat → Program → String → Locals → Heap → List (Name × Expr) →
    Except Fault (List (Name × Value) × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | _ + 1, _, _, _, h, [] => .ok ([], h)
  | f + 1, p, path, ls, h, (k, e) :: rest => do
      let (v, h) ← evalExpr f p path ls h e
      let (vs, h) ← evalFields f p path ls h rest
      return ((k, v) :: vs, h)

def callFunction : Nat → Program → String → Name → List Value → Heap → Except Fault (Value × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | f + 1, p, path, name, args, h =>
    match resolve p (p.length + 1) path name with
    | none => .error .stuck
    | some (path', fn) => do
        let (flow, _, h) ← execList f p path' (bindParams fn.params args) h fn.body
        match flow with
        | .next => return (.undef, h)
        | .ret v => return (v, h)
        | _ => .error .stuck

def execDecl : Nat → Program → String → Bool → Locals → Heap → List (Name × Option Expr) →
    Except Fault (Locals × Heap)
  | 0, _, _, _, _, _, _ => .error .fuel
  | _ + 1, _, _, _, ls, h, [] => .ok (ls, h)
  | f + 1, p, path, c, ls, h, (n, init) :: rest => do
      if ls.any (·.name == n) then .error .stuck else
      let (v, h) ← match init with
        | some e => evalExpr f p path ls h e
        | none => .ok (.undef, h)
      execDecl f p path c (ls ++ [⟨n, c, v⟩]) h rest

def execStmt : Nat → Program → String → Locals → Heap → Stmt → Except Fault (Flow × Locals × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | f + 1, p, path, ls, h, s =>
    match s with
    | .decl c bindings => do
        let (ls, h) ← execDecl f p path c ls h bindings
        return (.next, ls, h)
    | .assign (.var n) op e => do
        let old ← lookup ls n
        let (v, h) ← evalExpr f p path ls h e
        return (.next, ← store ls n (← combine op old v), h)
    | .assign (.field o k) op e => do
        let (ov, h) ← evalExpr f p path ls h o
        let old ← match op with
          | .set => .ok .undef
          | _ => getField h ov k
        let (v, h) ← evalExpr f p path ls h e
        return (.next, ls, ← setField h ov k (← combine op old v))
    | .eval e => do
        let (_, h) ← evalExpr f p path ls h e
        return (.next, ls, h)
    | .block body => do
        let (flow, inner, h) ← execList f p path ls h body
        return (flow, inner.take ls.length, h)
    | .branch c yes no => do
        let (v, h) ← evalExpr f p path ls h c
        match v, no with
        | .bool true, _ => execStmt f p path ls h yes
        | .bool false, some no => execStmt f p path ls h no
        | .bool false, none => return (.next, ls, h)
        | _, _ => .error .stuck
    | .loop label c body => do
        let (v, h) ← evalExpr f p path ls h c
        match v with
        | .bool false => return (.next, ls, h)
        | .bool true => do
            let (flow, ls, h) ← execStmt f p path ls h body
            match flow with
            | .next => execStmt f p path ls h s
            | .cont none => execStmt f p path ls h s
            | .cont (some l) =>
                if label == some l then execStmt f p path ls h s else return (flow, ls, h)
            | .brk none => return (.next, ls, h)
            | .brk (some l) =>
                if label == some l then return (.next, ls, h) else return (flow, ls, h)
            | .ret _ => return (flow, ls, h)
        | _ => .error .stuck
    | .switch subject clauses => do
        let (v, h) ← evalExpr f p path ls h subject
        let (flow, inner, h) ← execList f p path ls h (switchFrom clauses v)
        match flow with
        | .brk none => return (.next, inner.take ls.length, h)
        | _ => return (flow, inner.take ls.length, h)
    | .brk l => return (.brk l, ls, h)
    | .cont l => return (.cont l, ls, h)
    | .ret none => return (.ret .undef, ls, h)
    | .ret (some e) => do
        let (v, h) ← evalExpr f p path ls h e
        return (.ret v, ls, h)
    | .throw e => do
        let _ ← evalExpr f p path ls h e
        .error .thrown
    | .labeled l body => do
        let (flow, ls, h) ← execStmt f p path ls h body
        match flow with
        | .brk (some l') => if l' = l then return (.next, ls, h) else return (flow, ls, h)
        | _ => return (flow, ls, h)

def execList : Nat → Program → String → Locals → Heap → List Stmt → Except Fault (Flow × Locals × Heap)
  | 0, _, _, _, _, _ => .error .fuel
  | _ + 1, _, _, ls, h, [] => .ok (.next, ls, h)
  | f + 1, p, path, ls, h, s :: rest => do
      let (flow, ls, h) ← execStmt f p path ls h s
      match flow with
      | .next => execList f p path ls h rest
      | _ => return (flow, ls, h)
end

/-! ## Calling an export -/

/-- Arguments as the caller builds them: fresh objects are allocated in order. -/
inductive Input where
  | num (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | undef
  | null
  | bytes (contents : List Nat)
  | record (fields : List (Name × Input))
  /-- A BigInt (a Rust `u64`). -/
  | big (n : Int)
  deriving Repr

mutual
def allocate : Heap → Input → Value × Heap
  | h, .num n => (.num n, h)
  | h, .bool b => (.bool b, h)
  | h, .str s => (.str s, h)
  | h, .undef => (.undef, h)
  | h, .null => (.null, h)
  | h, .bytes cs => (.ref h.length, h ++ [.bytes cs])
  | h, .big n => (.big n, h)
  | h, .record fields =>
      let (vs, h) := allocateFields h fields
      (.ref h.length, h ++ [.record vs])
def allocateFields : Heap → List (Name × Input) → List (Name × Value) × Heap
  | h, [] => ([], h)
  | h, (k, i) :: rest =>
      let (v, h) := allocate h i
      let (vs, h) := allocateFields h rest
      ((k, v) :: vs, h)
end

def allocateAll : Heap → List Input → List Value × Heap
  | h, [] => ([], h)
  | h, i :: rest =>
      let (v, h) := allocate h i
      let (vs, h) := allocateAll h rest
      (v :: vs, h)

/-- Call the function a module exports under `exported`. -/
def callExport (fuel : Nat) (p : Program) (path : String) (exported : Name)
    (args : List Input) : Except Fault (Value × Heap) := do
  let some m := p.lookup path | .error .stuck
  let some (localName, _) := m.exports.find? (·.2 == exported) | .error .stuck
  let (vs, h) := allocateAll [] args
  callFunction fuel p path localName vs h

/-- Evaluate a module's `const` declarations in order, recording each value
in the module's `globals`. -/
def instConsts (fuel : Nat) (path : String) : Program → Heap → List (Name × Expr) →
    Except Fault (Program × Heap)
  | p, h, [] => .ok (p, h)
  | p, h, (n, e) :: rest => do
      let (v, h) ← evalExpr fuel p path [] h e
      let p := p.map fun (q, m) => if q == path then (q, { m with globals := m.globals ++ [(n, v)] }) else (q, m)
      instConsts fuel path p h rest

/-- Instantiate every module, in program order, from an empty heap. -/
def instantiate (fuel : Nat) (p : Program) : Except Fault (Program × Heap) :=
  p.foldlM (fun (acc : Program × Heap) (path, m) => instConsts fuel path acc.1 acc.2 m.consts) (p, [])

/-- Call an export of an instantiated program whose state is the heap `h`:
the arguments are allocated after it. -/
def callExportIn (fuel : Nat) (p : Program) (h : Heap) (path : String) (exported : Name)
    (args : List Input) : Except Fault (Value × Heap) := do
  let some m := p.lookup path | .error .stuck
  let some (localName, _) := m.exports.find? (·.2 == exported) | .error .stuck
  let (vs, h) := allocateAll h args
  callFunction fuel p path localName vs h

/-! ## Load-time (early) errors -/

def distinct : List Name → Bool
  | [] => true
  | n :: rest => !rest.contains n && distinct rest

/-- Names a statement list declares in its own scope. -/
def declaredIn : List Stmt → List Name
  | [] => []
  | .decl _ bindings :: rest => bindings.map (·.1) ++ declaredIn rest
  | _ :: rest => declaredIn rest

structure Context where
  /-- Locals that can already be present at entry to a nested block.
      A declaration in that block hides such a local even before its initializer. -/
  locals : List Name := []
  labels : List Name := []
  inLoop : Bool := false
  inBreakable : Bool := false
  /-- Labels of enclosing labelled blocks: `break` may name them, `continue` may not. -/
  blockLabels : List Name := []

mutual
def stmtOk : Nat → Context → Stmt → Bool
  | 0, _, _ => false
  | f + 1, cx, s =>
    match s with
    | .decl _ _ | .assign _ _ _ | .eval _ | .ret _ | .throw _ => true
    | .block body => listOk f cx body
    | .branch _ yes no => stmtOk f cx yes && (match no with | some n => stmtOk f cx n | none => true)
    | .loop label _ body =>
        let labels := match label with | some l => l :: cx.labels | none => cx.labels
        let fresh := match label with
          | some l => !cx.labels.contains l && !cx.blockLabels.contains l
          | none => true
        fresh && stmtOk f { cx with labels, inLoop := true, inBreakable := true } body
    | .switch _ clauses =>
        (clauses.filter (·.1.isNone)).length ≤ 1 &&
        listOk f { cx with inBreakable := true } (clauses.flatMap (·.2))
    | .brk none => cx.inBreakable
    | .brk (some l) => cx.labels.contains l || cx.blockLabels.contains l
    | .cont none => cx.inLoop
    | .cont (some l) => cx.labels.contains l
    | .labeled l body =>
        !cx.labels.contains l && !cx.blockLabels.contains l &&
        stmtOk f { cx with blockLabels := l :: cx.blockLabels } body

/-- A scope cannot redeclare any existing outer local. A name from a closed
    block can be reused later. Unbound local reads already get stuck. -/
def listOk : Nat → Context → List Stmt → Bool
  | 0, _, _ => false
  | f + 1, cx, body =>
      let names := declaredIn body
      distinct names && names.all (fun n => !cx.locals.contains n) &&
        stmtsOk f cx body

def stmtsOk : Nat → Context → List Stmt → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | f + 1, cx, s :: rest =>
      let next := match s with
        | .decl _ bindings => { cx with locals := bindings.map (·.1) ++ cx.locals }
        | _ => cx
      stmtOk f cx s && stmtsOk f next rest
end

/- No statement declares any of `names`, at any depth. The parser reads
these names as module constants, so a local of the same name may not
shadow one. -/
mutual
/-- `s` declares none of `names`. -/
def stmtAvoids (names : List Name) : Nat → Stmt → Bool
  | 0, _ => false
  | f + 1, s =>
    match s with
    | .decl _ bindings => bindings.all fun (n, _) => !names.contains n
    | .assign _ _ _ | .eval _ | .ret _ | .throw _ | .brk _ | .cont _ => true
    | .block body => stmtsAvoid names f body
    | .branch _ yes no => stmtAvoids names f yes && (match no with | some n => stmtAvoids names f n | none => true)
    | .loop _ _ body => stmtAvoids names f body
    | .switch _ clauses => stmtsAvoid names f (clauses.flatMap (·.2))
    | .labeled _ body => stmtAvoids names f body
def stmtsAvoid (names : List Name) : Nat → List Stmt → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, s :: rest => stmtAvoids names f s && stmtsAvoid names f rest
end

def Function.wellFormed (fn : Function) : Bool :=
  distinct fn.params && listOk 100000 { locals := fn.params } fn.body

def Module.localNames (m : Module) : List Name :=
  m.functions.map (·.name) ++ m.imports.flatMap (·.names.map (·.2))

def Module.wellFormed (m : Module) : Bool :=
  let consts := m.consts.map (·.1)
  distinct (m.localNames ++ consts) &&
  m.functions.all (fun fn => fn.params.all (!consts.contains ·) && stmtsAvoid consts 100000 fn.body) &&
  m.exports.all (fun (l, _) => m.localNames.contains l) &&
  distinct (m.exports.map (·.2)) &&
  m.functions.all Function.wellFormed

/-- Every module is well formed and every import names an export of a module
in the program. -/
def Program.wellFormed (p : Program) : Bool :=
  distinct (p.map (·.1)) &&
  p.all fun (_, m) => m.wellFormed && m.imports.all fun i =>
    match p.lookup i.source with
    | some target => i.names.all fun (e, _) => target.exports.any (·.2 == e)
    | none => false

end JsCore
