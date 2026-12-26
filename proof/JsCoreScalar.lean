import JsCore
import TextParse

/-!
# Scalar trees

`Tree` is a small first-order language of checked `u32` arithmetic,
comparisons and branches (the scalar subset of the trees Aeneas exports,
`AeneasScalar.Tree`), extended with reads of byte-array arguments, loops whose
state is a list of values, and record results. Its semantics is `evalT`. The symbolic executor in
`JsCoreSym.lean` computes such a tree from an emitted JavaScript export, and
`JsCoreSymSound.lean` proves the export behaves as the tree.
-/
namespace JsCore.Scalar
open JsCore

def u32Max : Int := 4294967295
def u64Max : Int := 18446744073709551615

/-! ## Scalar trees -/

/-- The scalar types an object argument's fields may have. -/
inductive FTy where
  | u32 | bool | u8
  deriving DecidableEq, Repr

inductive Ty where
  | u32 | bool
  /-- A `Uint8Array` of at most `u32Max` bytes. -/
  | bytes
  /-- An integer from 0 to 255 (Rust's `u8`). -/
  | u8
  /-- A signed 32-bit integer: what JavaScript's `&`, `|` and `^` return. -/
  | i32
  /-- An integer of magnitude below `2^34`: a sum or difference of 32-bit integers. -/
  | wide
  /-- A plain object (Rust struct) whose fields `key` hold values of these types. -/
  | obj (fields : List (Name × FTy))
  /-- An object for a payload enum: `$tag` names one of these variants, and the
  object has that variant's fields. -/
  | pay (variants : List (Name × List (Name × FTy)))
  /-- A BigInt from 0 to `2^64 - 1` (Rust's `u64`). -/
  | u64
  /-- A string (Rust's `String`). -/
  | text
  /-- A token object: a key of the `WeakMap` at heap address `store`, whose
  value is a `Map` (Rust's `&mut BTreeMap<String, u32>`). The module's
  `$maps` record, at address `rec`, holds the store as its `u32` field. -/
  | mapToken (rec store : Nat)
  /-- A record whose `value` field holds a string, which the code may
  overwrite (Rust's `&mut String`). -/
  | cell
  deriving DecidableEq, Repr

/-- The type a field of an object argument has. -/
def FTy.ty : FTy → Ty
  | .u32 => .u32
  | .bool => .bool
  | .u8 => .u8

/-- The type a field of an object argument is read at: a `u8` is a number in `u32` range. -/
def FTy.slotTy : FTy → Ty
  | .u32 => .u32
  | .bool => .bool
  | .u8 => .u32

/-- The JavaScript bitwise operators on numbers. -/
inductive BitOp where
  | and | or | xor
  deriving DecidableEq, Repr

/-- The operation on the unsigned 32-bit patterns. -/
def BitOp.bits : BitOp → Nat → Nat → Nat
  | .and => Nat.land
  | .or => Nat.lor
  | .xor => Nat.xor

def BitOp.js : BitOp → BinOp
  | .and => .band
  | .or => .bor
  | .xor => .bxor

/-- What a tree is evaluated against: the arguments, the heap the caller
built them in (byte arrays live there), and a bound on loop iterations. -/
structure Ctx where
  args : List Value
  heap : Heap := []
  fuel : Nat := 0

inductive Op where
  | add | sub
  /-- `u32` division and remainder: a zero divisor is a Rust panic. -/
  | div | rem
  /-- `u32` multiplication: a product past `u32::MAX` is a Rust panic. -/
  | mul
  deriving DecidableEq, Repr

inductive SExpr where
  | param (index : Nat)
  | local (index : Nat)
  | lit (value : Nat)
  | boolean (value : Bool)
  | less (left right : SExpr)
  | greater (left right : SExpr)
  | lessEq (left right : SExpr)
  | greaterEq (left right : SExpr)
  | equal (left right : SExpr)
  | different (left right : SExpr)
  | not (value : SExpr)
  /-- `u32` addition that stays in range (undefined otherwise). -/
  | plus (left right : SExpr)
  /-- The length of the byte array passed as argument `param`. -/
  | byteLen (param : Nat)
  /-- Byte `index` of the byte array passed as argument `param`. -/
  | byteAt (param : Nat) (index : SExpr)
  /-- JavaScript `null` (Rust's `None`). -/
  | null
  /-- JavaScript `undefined` (Rust's `()`). -/
  | undef
  /-- `%` of a `u32` by a positive `u32`. -/
  | rem (left right : SExpr)
  /-- JavaScript `left op right` for `&`, `|` or `^` (a signed 32-bit result). -/
  | bit (op : BitOp) (left right : SExpr)
  /-- JavaScript `value >>> 0`: the unsigned 32-bit pattern of `value`. -/
  | toU32 (value : SExpr)
  /-- JavaScript `left + right` or `left - right` on 32-bit integers (exact). -/
  | sum (op : Op) (left right : SExpr)
  /-- `left << right` on numbers, or the low 64 bits of a BigInt shift. -/
  | shl (left right : SExpr)
  /-- `left >>> right` on numbers, or `left >> right` on non-negative BigInts. -/
  | shr (left right : SExpr)
  /-- A string literal (a payload enum's `$tag` in a returned object). -/
  | str (value : String)
  /-- Field `key` of the object passed as argument `param`. -/
  | pfield (param : Nat) (key : Name)
  /-- Whether the `$tag` of the object passed as argument `param` is `name`. -/
  | tagIs (param : Nat) (name : Name)
  /-- A BigInt literal (a `u64` constant). -/
  | big (value : Nat)
  /-- JavaScript `left + right` where an operand is a string: concatenation,
  converting an integral Number operand to its decimal text. -/
  | concat (left right : SExpr)
  /-- Whether the `Map` of the token argument `param` (in the `WeakMap` at
  `store`), after the writes `writes` (pairs of locals: key, value), has `key`. -/
  | mapHas (store param : Nat) (writes : List (Nat × Nat)) (key : SExpr)
  /-- That map's value for `key` (a `u32` number), or `undefined`. -/
  | mapGet (store param : Nat) (writes : List (Nat × Nat)) (key : SExpr)
  /-- That map's `size`, when it is at most `u32::MAX`. -/
  | mapSize (store param : Nat) (writes : List (Nat × Nat))
  /-- `$parsed_or($parse_decimal(text, signed), fallback)`: the integer Rust's
  `str::parse` reads from the string `text` (`TextParse.parse` on its UTF-16
  units), or `fallback` where it fails. Undefined for a text of `2^53` units or
  more, where JavaScript's index arithmetic is no longer exact. -/
  | parseOr (signed : Bool) (text fallback : SExpr)
  /-- Exact BigInt conversion of an unsigned Number. -/
  | toBig (value : SExpr)
  /-- Reduce a BigInt to the low byte or word before converting to Number. -/
  | narrowBig (modulus : Nat) (value : SExpr)
  deriving DecidableEq, Repr

inductive Cond where
  | atom (value : SExpr)
  | less (left right : SExpr)
  | greater (left right : SExpr)
  deriving DecidableEq, Repr

def Cond.expr : Cond → SExpr
  | .atom e => e
  | .less a b => .less a b
  | .greater a b => .greater a b

mutual
/-- A returned record field: a scalar, or a fresh record (nested records). -/
inductive RExpr where
  | val (e : SExpr)
  | obj (fields : RFields)
inductive RFields where
  | nil
  | cons (key : Name) (value : RExpr) (rest : RFields)
end
deriving instance DecidableEq for RExpr, RFields
deriving instance Repr for RExpr, RFields

inductive Tree where
  | ret (value : SExpr)
  | arith (op : Op) (left right : SExpr)
  | branch (cond : Cond) (yes no : Tree)
  /-- Evaluate a checked operation and bind its result as the next local. -/
  | bind (op : Op) (left right : SExpr) (body : Tree)
  | panic
  /-- Run `body` with the loop state appended to the locals, starting from
  `init`, until it ends in `exit`; then run `after` with the final state. -/
  | loop (init : List SExpr) (body : Tree) (after : Tree)
  /-- Go round the innermost loop again with this state. -/
  | next (state : List SExpr)
  /-- Leave the innermost loop with this state. -/
  | exit (state : List SExpr)
  /-- Return a fresh record with these fields. -/
  | record (fields : List (Name × SExpr))
  /-- Bind the value of `e` as the next local; stuck where it is undefined. -/
  | let_ (e : SExpr) (body : Tree)
  /-- Return a fresh record whose fields may be fresh records. -/
  | obj (fields : RFields)
  /-- `body`'s result, where the map of token argument `param` (in the
  `WeakMap` at `store`) has had the writes `writes`. -/
  | wrote (store param : Nat) (writes : List (Nat × Nat)) (body : Tree)
  /-- Return a fresh dense array with these slots (`"0"`, `"1"`, ...). -/
  | dense (fields : List (Name × SExpr))
  /-- Return a fresh dense array of `len` copies of `value`. -/
  | fill (value len : SExpr)
  /-- `body`'s result, where the cell argument `param`'s `value` field now
  holds the string `text`. -/
  | cell (param : Nat) (text : SExpr) (body : Tree)
  deriving DecidableEq, Repr

/-! ## Tree semantics -/

def hasTy : Value → Ty → Prop
  | .num n, .u32 => 0 ≤ n ∧ n ≤ u32Max
  | .bool _, .bool => True
  | .num n, .u8 => 0 ≤ n ∧ n ≤ 255
  | .num n, .i32 => -2147483648 ≤ n ∧ n < 2147483648
  | .num n, .wide => -17179869184 < n ∧ n < 17179869184
  | .big n, .u64 => 0 ≤ n ∧ n ≤ u64Max
  | .str _, .text => True
  | _, _ => False

/-- Field `k` of the object passed as argument `i`. -/
def fieldOf (c : Ctx) (i : Nat) (k : Name) : Option Value :=
  match c.args[i]? with
  | some (.ref a) => match c.heap[a]? with
    | some (.record fs) => fs.lookup k
    | _ => none
  | _ => none

/-- The contents of the byte array passed as argument `i`. -/
def bytesOf (c : Ctx) (i : Nat) : Option (List Nat) :=
  match c.args[i]? with
  | some (.ref a) => match c.heap[a]? with
    | some (.bytes cs) => some cs
    | _ => none
  | _ => none

/-- The address of the `Map` that the `WeakMap` at `store` holds for argument `i`. -/
def mapRef (c : Ctx) (store i : Nat) : Option Nat :=
  match c.args[i]?, c.heap[store]? with
  | some (.ref t), some (.weakMap es) => match es.lookup t with
    | some (.ref m) => some m
    | _ => none
  | _, _ => none

/-- The entries of the `Map` that the `WeakMap` at `store` holds for argument `i`. -/
def mapEntries (c : Ctx) (store i : Nat) : Option (List (Value × Value)) :=
  match mapRef c store i with
  | some m => match c.heap[m]? with
    | some (.map en) => some en
    | _ => none
  | none => none

/-- Entries after `Map.prototype.set` with each (key, value) pair of locals, in order. -/
def applyWrites (locals : List Value) (en : List (Value × Value)) : List (Nat × Nat) → Option (List (Value × Value))
  | [] => some en
  | (k, v) :: rest => do applyWrites locals (setEntry en (← locals[k]?) (← locals[v]?)) rest

/-- The map of argument `i` after `w`. -/
def mapAfter (c : Ctx) (locals : List Value) (store i : Nat) (w : List (Nat × Nat)) :
    Option (List (Value × Value)) := do
  applyWrites locals (← mapEntries c store i) w

def compareNum (op : Int → Int → Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (op x y))
  | some (.big x), some (.big y) => some (.bool (op x y))
  | _, _ => none

def equalValues (same : Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some (.bool x), some (.bool y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some (.big x), some (.big y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some (.str x), some (.str y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some .undef, some .undef => some (.bool same)
  | _, _ => none

def evalE (params : Ctx) (locals : List Value) : SExpr → Option Value
  | .param i => params.args[i]?
  | .local i => locals[i]?
  | .lit n => if (n : Int) ≤ u32Max then some (.num n) else none
  | .boolean b => some (.bool b)
  | .less a b => compareNum (fun x y => decide (x < y)) (evalE params locals a) (evalE params locals b)
  | .greater a b => compareNum (fun x y => decide (x > y)) (evalE params locals a) (evalE params locals b)
  | .lessEq a b => compareNum (fun x y => decide (x ≤ y)) (evalE params locals a) (evalE params locals b)
  | .greaterEq a b => compareNum (fun x y => decide (x ≥ y)) (evalE params locals a) (evalE params locals b)
  | .equal a b => equalValues true (evalE params locals a) (evalE params locals b)
  | .different a b => equalValues false (evalE params locals a) (evalE params locals b)
  | .not a => match evalE params locals a with
    | some (.bool b) => some (.bool !b)
    | _ => none
  | .plus a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) =>
      if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ u32Max then some (.num (x + y)) else none
    | _, _ => none
  | .byteLen i => (bytesOf params i).bind fun cs =>
      if (cs.length : Int) ≤ u32Max then some (.num cs.length) else none
  | .byteAt i e => match bytesOf params i, evalE params locals e with
    | some cs, some (.num j) => match cs[j.toNat]? with
      | some b => if 0 ≤ j ∧ b ≤ 255 then some (.num b) else none
      | none => none
    | _, _ => none
  | .null => some .null
  | .undef => some .undef
  | .rem a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) => if 0 ≤ x ∧ 0 < y then some (.num (x % y)) else none
    | some (.big x), some (.big y) => if 0 ≤ x ∧ 0 < y then some (.big (x % y)) else none
    | _, _ => none
  | .bit op a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) => some (bitwise op.bits x y)
    | some (.big x), some (.big y) =>
      if op = .xor ∧ 0 ≤ x ∧ 0 ≤ y then some (.big (Nat.xor x.toNat y.toNat)) else none
    | _, _ => none
  | .toU32 a => match evalE params locals a with
    | some (.num x) => some (.num (toUint32 x))
    | _ => none
  | .sum op a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) => some (.num (match op with | .add => x + y | .sub => x - y | .div => if y = 0 then -1 else x / y | .rem => if y = 0 then -1 else x % y | .mul => x * y))
    | some (.big x), some (.big y) => if op = .mul then some (.big (x * y)) else none
    | _, _ => none
  | .shl a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) => some (.num (ofInt32Bits ((toUint32 x <<< (toUint32 y % 32)) % 4294967296)))
    | some (.big x), some (.big y) =>
      if 0 ≤ x ∧ 0 ≤ y ∧ y < 64 then some (.big ((x.toNat <<< y.toNat) % 18446744073709551616 : Nat)) else none
    | _, _ => none
  | .shr a b => match evalE params locals a, evalE params locals b with
    | some (.num x), some (.num y) => some (.num (toUint32 x >>> (toUint32 y % 32)))
    | some (.big x), some (.big y) =>
      if 0 ≤ x ∧ 0 ≤ y ∧ y < 64 then some (.big (x.toNat >>> y.toNat : Nat)) else none
    | _, _ => none
  | .str s => some (.str s)
  | .pfield i k => fieldOf params i k
  | .tagIs i n => match fieldOf params i "$tag" with
    | some (.str s) => some (.bool (decide (s = n)))
    | _ => none
  | .big n => some (.big n)
  | .concat a b => match evalE params locals a, evalE params locals b with
    | some x, some y => match JsCore.binary .add x y with
      | .ok (.str s) => some (.str s)
      | _ => none
    | _, _ => none
  | .mapHas s i w k => do
    let en ← mapAfter params locals s i w
    let kv ← evalE params locals k
    some (.bool (en.lookup kv).isSome)
  | .mapGet s i w k => do
    let en ← mapAfter params locals s i w
    let kv ← evalE params locals k
    match en.lookup kv with
    | some (.num x) => if 0 ≤ x ∧ x ≤ u32Max then some (.num x) else none
    | some _ => none
    | none => some .undef
  | .mapSize s i w => do
    let en ← mapAfter params locals s i w
    if (en.length : Int) ≤ u32Max then some (.num en.length) else none
  | .parseOr sg t f => match evalE params locals t with
    | some (.str s) =>
      if (utf16 s).length < 9007199254740992 then
        match TextParse.parse sg (utf16 s) with
        | some n => some (.num n)
        | none => evalE params locals f
      else none
    | _ => none
  | .toBig a => match evalE params locals a with
    | some (.num x) => if 0 ≤ x ∧ x ≤ u32Max then some (.big x) else none
    | _ => none
  | .narrowBig m a => match evalE params locals a with
    | some (.big x) => if 0 ≤ x ∧ (m = 256 ∨ m = 4294967296) then some (.num (x % m)) else none
    | _ => none

def evalAll (params : Ctx) (locals : List Value) : List SExpr → Option (List Value)
  | [] => some []
  | e :: es => do return (← evalE params locals e) :: (← evalAll params locals es)

def evalFieldsE (params : Ctx) (locals : List Value) : List (Name × SExpr) → Option (List (Name × Value))
  | [] => some []
  | (k, e) :: es => do return (k, ← evalE params locals e) :: (← evalFieldsE params locals es)

mutual
/-- A returned record field's value. -/
inductive RVal where
  | val (v : Value)
  | obj (fields : RVals)
inductive RVals where
  | nil
  | cons (key : Name) (value : RVal) (rest : RVals)
end
deriving instance Repr for RVal, RVals

mutual
def evalRE (params : Ctx) (locals : List Value) : RExpr → Option RVal
  | .val e => (evalE params locals e).map .val
  | .obj fs => (evalRF params locals fs).map .obj
def evalRF (params : Ctx) (locals : List Value) : RFields → Option RVals
  | .nil => some .nil
  | .cons k e rest => do return .cons k (← evalRE params locals e) (← evalRF params locals rest)
end

inductive Outcome where
  | ok (value : Value)
  | panic
  | stuck
  | next (state : List Value)
  | exit (state : List Value)
  | record (fields : List (Name × Value))
  | obj (fields : RVals)
  /-- `result`, with the written map's entries now `entries`. -/
  | wrote (store param : Nat) (entries : List (Value × Value)) (result : Outcome)
  /-- A fresh dense array with these slots. -/
  | dense (fields : List (Name × Value))
  /-- `result`, with cell argument `param`'s `value` field now `text`. -/
  | cell (param : Nat) (text : String) (result : Outcome)
  deriving Repr

/-- Iterate a loop body at most `fuel` times. -/
def iterate (step : List Value → Outcome) (after : List Value → Outcome) : Nat → List Value → Outcome
  | 0, _ => .stuck
  | k + 1, vs => match step vs with
    | .next vs' => iterate step after k vs'
    | .exit vs' => after vs'
    | .panic => .panic
    | _ => .stuck

/-- The result of an operation, out of `u32` range exactly where Rust panics:
a zero divisor gives `-1`. -/
def Op.apply : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .div, x, y => if y = 0 then -1 else x / y
  | .rem, x, y => if y = 0 then -1 else x % y
  | .mul, x, y => x * y

/-- Checked `u32` arithmetic: an out-of-range result is a Rust panic. -/
def checked (op : Op) : Option Value → Option Value → Outcome
  | some (.num x), some (.num y) =>
    if 0 ≤ x ∧ x ≤ u32Max ∧ 0 ≤ y ∧ y ≤ u32Max then
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y)) else .panic
    else .stuck
  -- Checked `u64` arithmetic on BigInts.
  | some (.big x), some (.big y) =>
    if 0 ≤ x ∧ x ≤ u64Max ∧ 0 ≤ y ∧ y ≤ u64Max then
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u64Max then .ok (.big (op.apply x y)) else .panic
    else .stuck
  | _, _ => .stuck

def evalT (params : Ctx) : List Value → Tree → Outcome
  | locals, .ret e => match evalE params locals e with
    | some v => .ok v
    | none => .stuck
  | locals, .arith op a b => checked op (evalE params locals a) (evalE params locals b)
  | locals, .branch c yes no => match evalE params locals c.expr with
    | some (.bool true) => evalT params locals yes
    | some (.bool false) => evalT params locals no
    | _ => .stuck
  | locals, .bind op a b body => match checked op (evalE params locals a) (evalE params locals b) with
    | .ok v => evalT params (locals ++ [v]) body
    | .panic => .panic
    | _ => .stuck
  | _, .panic => .panic
  | locals, .loop init body after => match evalAll params locals init with
    | some vs => iterate (fun vs => evalT params (locals ++ vs) body)
        (fun vs => evalT params (locals ++ vs) after) params.fuel vs
    | none => .stuck
  | locals, .next es => match evalAll params locals es with
    | some vs => .next vs
    | none => .stuck
  | locals, .exit es => match evalAll params locals es with
    | some vs => .exit vs
    | none => .stuck
  | locals, .record fs => match evalFieldsE params locals fs with
    | some vs => .record vs
    | none => .stuck
  | locals, .let_ e body => match evalE params locals e with
    | some v => evalT params (locals ++ [v]) body
    | none => .stuck
  | locals, .obj fs => match evalRF params locals fs with
    | some v => .obj v
    | none => .stuck
  | locals, .wrote s i w body => match mapAfter params locals s i w with
    | some en => .wrote s i en (evalT params locals body)
    | none => .stuck
  | locals, .dense fs => match evalFieldsE params locals fs with
    | some vs => .dense vs
    | none => .stuck
  | locals, .fill e n => match evalE params locals e, evalE params locals n with
    | some x, some (.num k) => if 0 ≤ k ∧ k < 4294967296 then .dense ((List.range k.toNat).map fun i => (toString i, x))
      else .stuck
    | _, _ => .stuck
  | locals, .cell i e body => match evalE params locals e with
    | some (.str t) => .cell i t (evalT params locals body)
    | _ => .stuck

end JsCore.Scalar
