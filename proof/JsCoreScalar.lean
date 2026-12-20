import JsCore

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

/-! ## Scalar trees -/

inductive Ty where
  | u32 | bool
  /-- A `Uint8Array` of at most `u32Max` bytes. -/
  | bytes
  /-- An integer from 0 to 255 (Rust's `u8`). -/
  | u8
  deriving DecidableEq, Repr

/-- What a tree is evaluated against: the arguments, the heap the caller
built them in (byte arrays live there), and a bound on loop iterations. -/
structure Ctx where
  args : List Value
  heap : Heap := []
  fuel : Nat := 0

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

inductive Op where
  | add | sub
  deriving DecidableEq, Repr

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
  deriving DecidableEq, Repr

/-! ## Tree semantics -/

def hasTy : Value → Ty → Prop
  | .num n, .u32 => 0 ≤ n ∧ n ≤ u32Max
  | .bool _, .bool => True
  | .num n, .u8 => 0 ≤ n ∧ n ≤ 255
  | _, _ => False

/-- The contents of the byte array passed as argument `i`. -/
def bytesOf (c : Ctx) (i : Nat) : Option (List Nat) :=
  match c.args[i]? with
  | some (.ref a) => match c.heap[a]? with
    | some (.bytes cs) => some cs
    | _ => none
  | _ => none

def compareNum (op : Int → Int → Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (op x y))
  | _, _ => none

def equalValues (same : Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some (.bool x), some (.bool y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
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
    | _, _ => none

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
  deriving Repr

/-- Iterate a loop body at most `fuel` times. -/
def iterate (step : List Value → Outcome) (after : List Value → Outcome) : Nat → List Value → Outcome
  | 0, _ => .stuck
  | k + 1, vs => match step vs with
    | .next vs' => iterate step after k vs'
    | .exit vs' => after vs'
    | .panic => .panic
    | _ => .stuck

def Op.apply : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y

/-- Checked `u32` arithmetic: an out-of-range result is a Rust panic. -/
def checked (op : Op) : Option Value → Option Value → Outcome
  | some (.num x), some (.num y) =>
    if 0 ≤ x ∧ x ≤ u32Max ∧ 0 ≤ y ∧ y ≤ u32Max then
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y)) else .panic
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

end JsCore.Scalar
