import Aeneas
import AeneasBorrowedText
import AeneasDecimal
import AeneasFormat
import AeneasParse
import AeneasMutString
import AeneasSourceTarget
import AeneasTextMap
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std
-- The only vector-valued elements are one level of word or Boolean rows.
-- Pointer-width-dependent and reference elements remain refused.
inductive VectorElement where
  | u32 | u8 | bool | string | record (id : Nat) | i32 | f64
  | words | flags
  deriving Repr, Inhabited, BEq, DecidableEq
-- This schema is part of private optional-record evidence. Nominal fields
-- include the nested layout, and vector membership checks every row in order.
inductive OptionalField where
  | u32 | u8 | bool | string
  | record (id : Nat) (fields : List OptionalField)
  | vector (element : VectorElement) (item : OptionalField)
  deriving Repr, Inhabited

inductive Scalar where
  | u32 | u8 | bool | unit | usize | bytes | str
  | record (id : Nat)
  | string
  | vector (element : VectorElement)
  | enumeration (id : Nat)
  | optionalU32
  | optionalRecord (id : Nat)
  | enumResult (id : Nat)
  | option (payload : Scalar)
  | i32 | f64
  /-- Rust `Result<T, E>` with scalar payloads. -/
  | result (ok err : Scalar)
  | u64
  /-- A `BTreeMap<String, u32>` (modelled by `AeneasTextMap`). -/
  | textMap
  deriving Repr, Inhabited, BEq

inductive Value where
  | unit (value : Unit)
  | uint (value : U32)
  | byte (value : U8)
  | boolean (value : Bool)
  | record (id : Nat) (fields : List Value)
  | usize (value : Usize)
  | bytes (value : Slice U8)
  | str (value : Str)
  | string (value : String)
  | vector (element : VectorElement) (values : List Value)
  | enumeration (id : Nat) (tag : U32)
  | optionalU32 (value : Option U32)
  | optionalRecord (id : Nat) (payload : Option Value)
  -- Rust's returned Result<Enum, ()> is a value inside Aeneas's effect Result.
  | enumResult (id : Nat) (okTag : Option U32)
  | optNone
  | optSome (value : Value)
  | signed (value : I32)
  -- Transport bits only. No floating arithmetic or comparison.
  | floatBits (value : UInt64)
  -- An Err payload is an ordinary Rust value inside a successful evaluation.
  | resOk (value : Value)
  | resErr (value : Value)
  | long (value : U64)
  /-- A `BTreeMap<String, u32>`: its entries, oldest first (`AeneasTextMap.Map`). -/
  | textMap (entries : List (String × U32))

def encodeOptionalRecord (id : Nat) (encode : α → Value) : Option α → Value
  | none => .optionalRecord id none
  | some payload => .optionalRecord id (some (encode payload))

def encodeEnumResult (id : Nat) (observe : α → U32) : core.result.Result α Unit → Value
  | .Ok value => .enumResult id (some (observe value))
  | .Err _ => .enumResult id none

-- Immutable value view only: no pointer/capacity/element-alias information is
-- erased from an admitted mutation, because no vector mutation is admitted.
def encodeVector {α : Type} (element : VectorElement) (encode : α → Value)
    (value : alloc.vec.Vec α) : Value :=
  .vector element (value.val.map encode)

@[simp] theorem encodeVector_new {α : Type} (element : VectorElement) (encode : α → Value) :
    encodeVector element encode (alloc.vec.Vec.new α) = .vector element [] := by
  rfl
#print axioms encodeVector_new

/-- Checked products and quotients are computations, including when a
    divisor is a literal. Failure must stop the remaining binds. -/
inductive ProductOp where
  | mul | div | rem
  deriving Repr

def ProductOp.tag : ProductOp → String
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"

inductive ShiftOp where
  | shl | shr
  deriving DecidableEq, Repr

def ShiftOp.apply : ShiftOp → U32 → U32 → Result U32
  | .shl, x, y => x <<< y
  | .shr, x, y => x >>> y

def ShiftOp.tag : ShiftOp → String
  | .shl => "shl"
  | .shr => "shr"

inductive CheckedOp where
  | add | sub | mul | div | rem
  deriving Repr, BEq

def CheckedOp.tag : CheckedOp → String
  | .add => "checked_add"
  | .sub => "checked_sub"
  | .mul => "checked_mul"
  | .div => "checked_div"
  | .rem => "checked_rem"

inductive WrapOp where
  | add | sub | mul | shl | shr
  deriving Repr

def WrapOp.tag : WrapOp → String
  | .add => "wrapping_add"
  | .sub => "wrapping_sub"
  | .mul => "wrapping_mul"
  | .shl => "wrapping_shl"
  | .shr => "wrapping_shr"

def WrapOp.rightType (op : WrapOp) (left : Scalar) : Scalar :=
  match op with
  | .shl | .shr => .u32
  | _ => left

/-- Bitwise operations on homogeneously typed fixed-width words. -/
inductive WordOp where
  | and | or | xor
  deriving DecidableEq, Repr

def WordOp.apply : WordOp → U32 → U32 → U32
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

def WordOp.applySigned : WordOp → I32 → I32 → I32
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

/-- Checked `u8` `+`, `-`, `*`, `/` and `%`. -/
inductive ByteOp where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

def ByteOp.apply : ByteOp → U8 → U8 → Result U8
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .rem, x, y => x % y

def ByteOp.tag : ByteOp → String
  | .add => "u8_add"
  | .sub => "u8_sub"
  | .mul => "u8_mul"
  | .div => "u8_div"
  | .rem => "u8_rem"

/-- Binary operations on `u64`. Pure operations return their result without an overflow check. -/
inductive LongOp where
  | add | sub
  | shift (op : ShiftOp)
  | mul
  | wrappingMul | xor
  deriving DecidableEq, Repr

def LongOp.apply : LongOp → U64 → U64 → Result U64
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .shift .shl, x, y => x <<< y
  | .shift .shr, x, y => x >>> y
  | .wrappingMul, x, y => .ok (core.num.U64.wrapping_mul x y)
  | .xor, x, y => .ok (x ^^^ y)

/-- `u64` comparisons. -/
inductive LongCmp where
  | lt | gt | le | ge
  deriving DecidableEq, Repr

def LongCmp.apply : LongCmp → U64 → U64 → Bool
  | .lt, x, y => decide (x < y)
  | .gt, x, y => decide (x > y)
  | .le, x, y => decide (x ≤ y)
  | .ge, x, y => decide (x ≥ y)

def LongCmp.tag : LongCmp → String
  | .lt => "u64_less"
  | .gt => "u64_greater"
  | .le => "u64_less_equal"
  | .ge => "u64_greater_equal"

def LongOp.tag : LongOp → String
  | .add => "u64_add"
  | .sub => "u64_sub"
  | .mul => "u64_mul"
  | .shift .shl => "u64_shl"
  | .shift .shr => "u64_shr"
  | .wrappingMul => "u64_wrapping_mul"
  | .xor => "u64_xor"

def WordOp.tag : WordOp → String
  | .and => "bit_and"
  | .or => "bit_or"
  | .xor => "bit_xor"

inductive ScalarExpr where
  | unit
  | param (index : Nat)
  | local (index : Nat)
  | literal (value : Fin 4294967296)
  | boolean (value : Bool)
  | equal (left right : ScalarExpr)
  | different (left right : ScalarExpr)
  | less (left right : ScalarExpr)
  | greater (left right : ScalarExpr)
  | not (value : ScalarExpr)
  | record (id : Nat) (fields : List ScalarExpr)
  | field (id index : Nat) (base : ScalarExpr)
  | byteLiteral (value : Fin 256)
  | cast (target : Scalar) (value : ScalarExpr)
  | lessEqual (left right : ScalarExpr)
  | greaterEqual (left right : ScalarExpr)
  | byteSliceLength (slice : ScalarExpr)
  | vectorEmpty (element : VectorElement)
  | enumLiteral (id : Nat) (tag : Fin 4294967296)
  | optionalU32None
  | optionalU32Some (value : ScalarExpr)
  | vectorLength (element : VectorElement) (vector : ScalarExpr)
  | enumResultOk (id : Nat) (value : ScalarExpr)
  | enumResultErr (id : Nat)
  | strLiteral (text : String) (bound : text.toByteArray.size ≤ U32.max)
  | optionalRecordNone (id : Nat)
  | optionalRecordSome (id : Nat) (fields : List OptionalField) (value : ScalarExpr)
  | enumTag (id : Nat) (value : ScalarExpr)
  | none (payload : Scalar)
  | some (value : ScalarExpr)
  | signedLiteral (value : Int) (bounds : -2147483648 ≤ value ∧ value < 2147483648)
  -- `Ok(value)` and `Err(value)`; each names the type of the other arm.
  | resultOk (err : Scalar) (value : ScalarExpr)
  | resultErr (ok : Scalar) (value : ScalarExpr)
  | word (op : WordOp) (left right : ScalarExpr)
  | checked (op : CheckedOp) (left right : ScalarExpr)
  | wrap (op : WrapOp) (left right : ScalarExpr)
  | complement (value : ScalarExpr)
  /-- A `u64` literal. -/
  | longLiteral (value : Fin 18446744073709551616)
  /-- A comparison of two `u64` operands. -/
  | longCmp (op : LongCmp) (left right : ScalarExpr)
  /-- Truncate a u64 to a byte or word, separately from Number-only casts. -/
  | narrowLong (target : Scalar) (value : ScalarExpr)
  deriving Repr
inductive Condition where
  | atom (value : ScalarExpr)
  | less (left right : ScalarExpr)
  | greater (left right : ScalarExpr)
  deriving Repr
inductive TextOp where
  | isEmpty | toOwned | trim | asStr
  | replace (needle : String) (needleBound : needle.toByteArray.size ≤ U32.max)
      (value : String) (valueBound : value.toByteArray.size ≤ U32.max)
  /-- `x.to_string()` of an `i32` (`signed`) or a `u32`: its decimal text. -/
  | decimal (signed : Bool)
  /-- A `bool` as `Display` writes it: `true` or `false`. -/
  | boolText
  /-- A `&str` as `Display` writes it: its text. -/
  | strText
  deriving Repr

def TextOp.input : TextOp → Scalar
  | .asStr => .string
  | .decimal signed => if signed then .i32 else .u32
  | .boolText => .bool
  | _ => .str

def TextOp.result : TextOp → Scalar
  | .isEmpty => .bool
  | .toOwned | .replace .. | .decimal _ | .boolText | .strText => .string
  | .trim | .asStr => .str

/-- An edit of a `String` a `&mut String` holds. -/
inductive StringEdit where
  /-- `s.clear()`. -/
  | clear
  /-- `s.push_str(t)` and `s += t`, for a `&str` `t`. -/
  | pushStr
  /-- `s.push(c)` of a literal `c`. -/
  | pushChar (c : Char)
  deriving Repr

mutual
inductive Tree where
  | ret (value : ScalarExpr)
  | add (left right : ScalarExpr)
  | sub (left right : ScalarExpr)
  | arithmetic (op : ProductOp) (left right : ScalarExpr)
  | negate (operand : ScalarExpr)
  | shift (op : ShiftOp) (left right : ScalarExpr)
  | branch (condition : Condition) (yes no : Tree)
  | matchEnum (id : Nat) (subject : ScalarExpr) (arms : List (Nat × Tree))
  | matchEnumResult (id : Nat) (tags : List Nat) (subject : ScalarExpr) (ok err : Tree)
  | matchOptionalU32 (subject : ScalarExpr) (present absent : Tree)
  | matchOptionalRecord (id : Nat) (fields : List OptionalField) (subject : ScalarExpr) (present absent : Tree)
  | bind (ty : Scalar) (value body : Tree)
  | panic
  | assertFail
  | call (callee : String) (arguments : List ScalarExpr)
  | byteSliceGet (slice index : ScalarExpr)
  | wordArrayGet (values : List ScalarExpr) (index : ScalarExpr)
  | vectorIndex (element : VectorElement) (vector index : ScalarExpr)
  | vectorRemoveFront (element : VectorElement) (productId : Nat) (vector : ScalarExpr)
  | vectorAppend (element : VectorElement) (vector value : ScalarExpr)
  | text (op : TextOp) (operand : ScalarExpr)
  | loop (result : Scalar) (states : List Scalar) (initial : List ScalarExpr) (body : LoopStep)
  -- The some arm binds the payload as the next local.
  | matchOption (subject : ScalarExpr) (none some : Tree)
  /-- Checked `u32` division and remainder: a zero divisor fails. -/
  | div (left right : ScalarExpr)
  | rem (left right : ScalarExpr)
  -- Each arm binds its payload as the next local.
  | matchResult (subject : ScalarExpr) (ok err : Tree)
  | signedRem (left right : ScalarExpr)
  | trySignedRem (left right : ScalarExpr)
  /-- Checked `u32` multiplication: overflow fails. -/
  | mul (left right : ScalarExpr)
  | byteArith (op : ByteOp) (left right : ScalarExpr)
  | longArith (op : LongOp) (left right : ScalarExpr)
  /-- `map.contains_key(key)` for a `&str` key. -/
  | mapContains (map key : ScalarExpr)
  /-- `map.len()`. -/
  | mapLen (map : ScalarExpr)
  /-- `map.insert(key, value)` for a `String` key: the product `(old value, map after)`. -/
  | mapInsert (product : Nat) (map key value : ScalarExpr)
  /-- `BTreeMap::new()`. -/
  | mapNew
  /-- `format!` with plain `{}` placeholders: the template (rustc's byte
  encoding) applied to the texts of the arguments (`AeneasFormat.interp`). -/
  | format (template : List Nat) (args : List ScalarExpr)
  /-- `text.parse::<u32>().unwrap_or(fallback)` (or `i32` when `signed`). -/
  | parseOr (signed : Bool) (text fallback : ScalarExpr)
  /-- `vec![a, b, …]`: a fresh vector of the values, in order. -/
  | vectorList (element : VectorElement) (values : List ScalarExpr)
  /-- `vec![value; count]` for a `u32` count: `count` copies of `value`. -/
  | vectorRepeat (element : VectorElement) (value count : ScalarExpr)
  /-- An edit of the `String` `target`; `operand` is the `&str` `pushStr`
  appends (the other edits ignore it). -/
  | stringEdit (op : StringEdit) (target operand : ScalarExpr)
  deriving Repr
inductive LoopStep where
  | cont (values : List ScalarExpr)
  | done (value : ScalarExpr)
  | branch (condition : Condition) (yes no : LoopStep)
  | matchOptionalRecord (id : Nat) (fields : List OptionalField) (subject : ScalarExpr) (present absent : LoopStep)
  | bind (ty : Scalar) (value : Tree) (body : LoopStep)
  | panic
  | assertFail
  deriving Repr
end

def equalValues : Value → Value → Option Bool
  | .unit _, .unit _ => some true
  | .signed x, .signed y => some (decide (x = y))
  | .uint x, .uint y => some (x == y)
  | .byte x, .byte y => some (x == y)
  | .long x, .long y => some (x == y)
  | .usize x, .usize y => some (x == y)
  | .boolean x, .boolean y => some (x == y)
  | _, _ => none

def castValue : Scalar → Value → Option Value
  | .u64, .byte x => some (.long (UScalar.cast .U64 x))
  | .u64, .uint x => some (.long (UScalar.cast .U64 x))
  | .usize, .uint x => some (.usize (UScalar.cast .Usize x))
  | .u8, .byte x => some (.byte (UScalar.cast .U8 x))
  | .u8, .uint x => some (.byte (UScalar.cast .U8 x))
  | .u32, .signed x => some (.uint (IScalar.hcast .U32 x))
  | .i32, .uint x => some (.signed (UScalar.hcast .I32 x))
  | .u32, .byte x => some (.uint (UScalar.cast .U32 x))
  | .u32, .uint x => some (.uint (UScalar.cast .U32 x))
  -- `map.len() as u32` (a pointer-width count, truncated).
  | .u32, .usize x => some (.uint (UScalar.cast .U32 x))
  | _, _ => none


def narrowLongValue : Scalar → Value → Option Value
  | .u8, .long x => some (.byte (UScalar.cast .U8 x))
  | .u32, .long x => some (.uint (UScalar.cast .U32 x))
  | _, _ => none

-- The From implementations and unsigned casts perform the same zero extension.
theorem byteToLong (x : U8) :
    castValue .u64 (.byte x) = some (.long (core.convert.num.FromU64U8.from x)) ∧
    (UScalar.cast .U64 x).val = x.val :=
  ⟨rfl, U8.cast_U64_val_eq x⟩

theorem wordToLong (x : U32) :
    castValue .u64 (.uint x) = some (.long (core.convert.num.FromU64U32.from x)) ∧
    (UScalar.cast .U64 x).val = x.val :=
  ⟨rfl, U32.cast_U64_val_eq x⟩

theorem longToByte (x : U64) :
    narrowLongValue .u8 (.long x) = some (.byte (UScalar.cast .U8 x)) ∧
    (UScalar.cast .U8 x).val = x.val % 256 :=
  ⟨rfl, UScalar.cast_val_eq .U8 x⟩

theorem longToWord (x : U64) :
    narrowLongValue .u32 (.long x) = some (.uint (UScalar.cast .U32 x)) ∧
    (UScalar.cast .U32 x).val = x.val % 4294967296 :=
  ⟨rfl, UScalar.cast_val_eq .U32 x⟩

-- Signed-to-unsigned conversion reduces modulo 2^32, including negative inputs.
theorem signedWordCast (x : I32) :
    castValue .u32 (.signed x) = some (.uint (IScalar.hcast .U32 x)) ∧
    (IScalar.hcast .U32 x).val = (x.val % 4294967296).toNat :=
  ⟨rfl, IScalar.hcast_val_eq .U32 x⟩

-- Width is unchanged. Interpret the same bits as a signed integer.
theorem unsignedWordCast (x : U32) :
    castValue .i32 (.uint x) = some (.signed (UScalar.hcast .I32 x)) ∧
    (UScalar.hcast .I32 x).val = Int.bmod x.val 4294967296 :=
  ⟨rfl, UScalar.hcast_val_eq .I32 x⟩

#print axioms signedWordCast
#print axioms unsignedWordCast

def evalVectorLength (element : VectorElement) : Value → Option Value
  | .vector actual items =>
    if actual = element then
      if fits : items.length ≤ Usize.max then
        some (.usize (alloc.vec.Vec.len (alloc.vec.Vec.from items fits)))
      else none
    else none
  | _ => none

@[simp] theorem evalVectorLength_encodeVector {α : Type} (element : VectorElement)
    (encode : α → Value) (vector : alloc.vec.Vec α) :
    evalVectorLength element (encodeVector element encode vector) = some (.usize (alloc.vec.Vec.len vector)) := by
  simp only [evalVectorLength, encodeVector, List.length_map, ↓reduceIte, dite_eq_left vector.property]
  apply congrArg (fun length : Usize => some (Value.usize length))
  apply UScalar.eq_of_val_eq
  simp

theorem evalVectorLength_refuses_width (element : VectorElement) (items : List Value)
    (overwide : Usize.max < items.length) :
    evalVectorLength element (.vector element items) = none := by
  simp [evalVectorLength, Nat.not_le_of_gt overwide]

def optionalVectorElement : OptionalField → Option VectorElement
  | .u8 => some .u8
  | .u32 => some .u32
  | .bool => some .bool
  | .string => some .string
  | .record id _ => some (.record id)
  | .vector _ _ => none

mutual
def optionalRecordFieldMatches : OptionalField → Value → Bool
  | .u32, .uint _ | .u8, .byte _ | .bool, .boolean _ | .string, .string _ => true
  | .record id fields, .record actual values => actual == id && optionalRecordFieldsMatch fields values
  | .vector element item, .vector actual values =>
    decide (actual = element) && decide (optionalVectorElement item = some element) &&
      decide (values.length ≤ Usize.max) && values.all (optionalRecordFieldMatches item)
  | _, _ => false

def optionalRecordFieldsMatch : List OptionalField → List Value → Bool
  | [], [] => true
  | field :: fields, value :: values =>
    optionalRecordFieldMatches field value && optionalRecordFieldsMatch fields values
  | _, _ => false
end

def optionalRecordPayloadMatches (id : Nat) (fields : List OptionalField) : Value → Bool :=
  optionalRecordFieldMatches (.record id fields)

theorem optionalRecordVectorFits (encode : α → Value)
    (vec : alloc.vec.Vec α) : decide ((vec.val.map encode).length ≤ Usize.max) = true := by
  simp [vec.property]

theorem optionalRecordVectorFields (shape : OptionalField) (encode : α → Value)
    (checked : ∀ value, optionalRecordFieldMatches shape (encode value) = true) (values : List α) :
    (values.map encode).all (optionalRecordFieldMatches shape) = true := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp [checked, ih]

def evalEnumTag (id : Nat) : Value → Option Value
  | .enumeration actual tag => if actual = id then some (.uint tag) else none
  | _ => none

/-- Keep the operator and value dispatch separate from the recursive
expression equations. The count of either wrapping shift is unsigned. -/
def evalWrapping : WrapOp → Option Value → Option Value → Option Value
  | .add, some (.uint x), some (.uint y) => some (.uint (core.num.U32.wrapping_add x y))
  | .sub, some (.uint x), some (.uint y) => some (.uint (core.num.U32.wrapping_sub x y))
  | .mul, some (.uint x), some (.uint y) => some (.uint (core.num.U32.wrapping_mul x y))
  | .shl, some (.uint x), some (.uint y) => some (.uint (core.num.U32.wrapping_shl x y))
  | .shr, some (.uint x), some (.uint y) => some (.uint (core.num.U32.wrapping_shr x y))
  | .add, some (.signed x), some (.signed y) => some (.signed (core.num.I32.wrapping_add x y))
  | .sub, some (.signed x), some (.signed y) => some (.signed (core.num.I32.wrapping_sub x y))
  | .mul, some (.signed x), some (.signed y) => some (.signed (core.num.I32.wrapping_mul x y))
  | .shl, some (.signed x), some (.uint y) => some (.signed (core.num.I32.wrapping_shl x y))
  | .shr, some (.signed x), some (.uint y) => some (.signed (core.num.I32.wrapping_shr x y))
  | _, _, _ => none

-- Source values of `Option T`, given the value codec of the payload.
def encodeOption {α : Type} (payload : α → Value) : Option α → Value
  | Option.none => .optNone
  | Option.some value => .optSome (payload value)

/-- A checked method returns an ordinary Option, including on failure.
    The outer Option indicates whether the interpreter admits the operation.
    The pinned signed remainder disagrees with Rust at MIN and -1. -/
def evalChecked : CheckedOp → Option Value → Option Value → Option Value
  | .add, some (.uint x), some (.uint y) =>
    some (encodeOption Value.uint (U32.checked_add x y))
  | .sub, some (.uint x), some (.uint y) =>
    some (encodeOption Value.uint (U32.checked_sub x y))
  | .mul, some (.uint x), some (.uint y) =>
    some (encodeOption Value.uint (U32.checked_mul x y))
  | .div, some (.uint x), some (.uint y) =>
    some (encodeOption Value.uint (U32.checked_div x y))
  | .rem, some (.uint x), some (.uint y) =>
    some (encodeOption Value.uint (U32.checked_rem x y))
  | .add, some (.signed x), some (.signed y) =>
    some (encodeOption Value.signed (I32.checked_add x y))
  | .sub, some (.signed x), some (.signed y) =>
    some (encodeOption Value.signed (I32.checked_sub x y))
  | .mul, some (.signed x), some (.signed y) =>
    some (encodeOption Value.signed (I32.checked_mul x y))
  | .div, some (.signed x), some (.signed y) =>
    some (encodeOption Value.signed (I32.checked_div x y))
  | _, _, _ => none

def evalExpr (params locals : List Value) : ScalarExpr → Option Value
  | .unit => some (.unit ())
  | .strLiteral text bound => some (.str (Aeneas.Std.toStr text bound))
  | .optionalRecordNone id => some (.optionalRecord id none)
  | .optionalRecordSome id fields value => do
      let payload ← evalExpr params locals value
      if optionalRecordPayloadMatches id fields payload then
        some (.optionalRecord id (some payload))
      else none
  | .vectorEmpty element => some (.vector element [])
  | .enumLiteral id tag => some (.enumeration id (U32.ofNatCore tag.val tag.isLt))
  | .enumTag id operand => evalExpr params locals operand >>= evalEnumTag id
  | .optionalU32None => some (.optionalU32 none)
  | .optionalU32Some value => match evalExpr params locals value with
      | some (.uint payload) => some (.optionalU32 (some payload))
      | _ => none
  | .param i => params[i]?
  | .local i => locals[i]?
  | .literal v => some (.uint (U32.ofNatCore v.val v.isLt))
  | .byteLiteral v => some (.byte (U8.ofNatCore v.val v.isLt))
  | .longLiteral v => some (.long (U64.ofNatCore v.val v.isLt))
  | .longCmp op a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.long x), some (.long y) => some (.boolean (op.apply x y))
      | _, _ => none
  | .cast target value => do castValue target (← evalExpr params locals value)
  | .narrowLong target value => do narrowLongValue target (← evalExpr params locals value)
  | .byteSliceLength slice => match evalExpr params locals slice with
      | some (.bytes value) => some (.usize (Slice.len value)) | _ => none
  | .vectorLength element vector => do evalVectorLength element (← evalExpr params locals vector)
  | .enumResultOk id value => match evalExpr params locals value with
      | some (.enumeration nominal tag) => if nominal = id then some (.enumResult id (some tag)) else none
      | _ => none
  | .enumResultErr id => some (.enumResult id none)
  | .boolean b => some (.boolean b)
  | .equal a b => do return .boolean (← equalValues (← evalExpr params locals a) (← evalExpr params locals b))
  | .different a b => do return .boolean (!(← equalValues (← evalExpr params locals a) (← evalExpr params locals b)))
  | .less a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x < y)))
      | some (.signed x), some (.signed y) => some (.boolean (decide (x < y)))
      | some (.byte x), some (.byte y) => some (.boolean (decide (x < y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x < y))) | _, _ => none
  | .greater a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x > y)))
      | some (.byte x), some (.byte y) => some (.boolean (decide (x > y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x > y))) | _, _ => none
  | .lessEqual a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x ≤ y)))
      | some (.signed x), some (.signed y) => some (.boolean (decide (x ≤ y)))
      | some (.byte x), some (.byte y) => some (.boolean (decide (x ≤ y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x ≤ y))) | _, _ => none
  | .greaterEqual a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x ≥ y)))
      | some (.byte x), some (.byte y) => some (.boolean (decide (x ≥ y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x ≥ y))) | _, _ => none
  | .not a => match evalExpr params locals a with | some (.boolean b) => some (.boolean (!b)) | _ => none
  | .record id fields => do return .record id (← fields.mapM (evalExpr params locals))
  | .field id index base => match evalExpr params locals base with
      | some (.record tag fields) => if tag = id then fields[index]? else none
      | _ => none
  | .none _ => some .optNone
  | .some value => do return .optSome (← evalExpr params locals value)
  | .resultOk _ value => do return .resOk (← evalExpr params locals value)
  | .resultErr _ value => do return .resErr (← evalExpr params locals value)
  | .signedLiteral n h => some (.signed (I32.ofIntCore n h))
  | .word op a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.uint (op.apply x y))
      | some (.signed x), some (.signed y) => some (.signed (op.applySigned x y))
      | _, _ => none
  | .checked op a b => evalChecked op (evalExpr params locals a) (evalExpr params locals b)
  | .wrap op a b => evalWrapping op (evalExpr params locals a) (evalExpr params locals b)
  | .complement a => match evalExpr params locals a with
      | some (.uint x) => some (.uint (~~~x))
      | some (.signed x) => some (.signed (~~~x))
      | _ => none

theorem signedLiteral_eval (params locals : List Value) (n : Int)
    (h : -2147483648 ≤ n ∧ n < 2147483648) :
    evalExpr params locals (.signedLiteral n h) = some (.signed (I32.ofIntCore n h)) := by
  simp [evalExpr]

#print axioms signedLiteral_eval

def evalCondition (params locals : List Value) : Condition → Option Bool
  | .atom a => match evalExpr params locals a with | some (.boolean b) => some b | _ => none
  | .less a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (decide (x < y))
      | some (.byte x), some (.byte y) => some (decide (x < y))
      | some (.usize x), some (.usize y) => some (decide (x < y)) | _, _ => none
  | .greater a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (decide (x > y))
      | some (.byte x), some (.byte y) => some (decide (x > y))
      | some (.usize x), some (.usize y) => some (decide (x > y)) | _, _ => none

def evalArguments (params locals : List Value) : List ScalarExpr → Option (List Value)
  | [] => some []
  | value :: rest => do return (← evalExpr params locals value) :: (← evalArguments params locals rest)

-- The pure result contains the removed element and the ordered remainder.
-- The public mutable borrow and the actual JS splice require the live witness.
def evalVectorRemoveFront (element : VectorElement) (productId : Nat) : Option Value → Result Value
  | some (.vector actual values) =>
    if actual ≠ element then .fail .undef
    else match values with
      | [] => .fail .panic
      | first :: rest => .ok (.record productId [first, .vector element rest])
  | _ => .fail .undef

-- The candidate dense-vector contract permits a result of at most U32.max
-- elements. The source certificate proves that admitted Rust paths agree with
-- this cap, even when the pinned Aeneas source models a wider usize.
def evalVectorAppend (element : VectorElement) : Option Value → Option Value → Result Value
  | some (.vector actual values), some value =>
    if actual ≠ element then .fail .undef
    else if values.length < U32.max then .ok (.vector element (values ++ [value]))
    else .fail .maximumSizeExceeded
  | _, _ => .fail .undef

-- The size is the number of private elements. The index is the entire
-- source usize and the failing path retains the original bounds error.
def readWordArray (values : List Value) (index : Usize) : Result U32 :=
  match values[index.val]? with
  | none => .fail .arrayOutOfBounds
  | some (.uint word) => .ok word
  | _ => .fail .undef

/-- `vec![value; count]`: `count` (a `u32`) copies of `value`. -/
def evalVectorRepeat (element : VectorElement) : Option Value → Option Value → Result Value
  | some v, some (.uint n) => .ok (.vector element (List.replicate n.val v))
  | _, _ => .fail .undef

def evalArrayIndex : Option (List Value) → Option Value → Result Value
  | some values, some (.usize index) => do return .uint (← readWordArray values index)
  | _, _ => .fail .undef

-- Use the pinned Aeneas lookup on the encoded values. The usize is preserved
-- through the bounds check and the lookup returns the existing element.
def evalVectorIndex (element : VectorElement) : Option Value → Option Value → Result Value
  | some (.vector actual values), some (.usize index) =>
    if actual ≠ element then .fail .undef
    else if fits : values.length ≤ Usize.max then
      alloc.vec.Vec.index_usize (alloc.vec.Vec.from values fits) index
    else .fail .undef
  | _, _ => .fail .undef

def evalText : TextOp → Option Value → Result Value
  | .replace needle n value v, some (.str view) => do
    return .string (← AeneasBorrowedText.replace view (Aeneas.Std.toStr needle n) (Aeneas.Std.toStr value v))
  | .isEmpty, some (.str view) => do return .boolean (← AeneasBorrowedText.isEmpty view)
  | .toOwned, some (.str view) => do return .string (← AeneasBorrowedText.toOwned view)
  | .trim, some (.str view) => do return .str (← AeneasBorrowedText.trim view)
  | .asStr, some (.string owned) => do return .str (← AeneasBorrowedText.borrowOwned owned)
  | .decimal false, some (.uint x) => return .string (AeneasDecimal.text x.val)
  | .decimal true, some (.signed x) => return .string (AeneasDecimal.text x.val)
  | .boolText, some (.boolean b) => return .string (toString b)
  | .strText, some (.str view) => return .string ((AeneasBorrowedText.decode view).getD "")
  | _, _ => .fail .undef

/-- The texts of `format!` arguments, each already a `String`. -/
def formatTexts : List (Option Value) → Option (List String)
  | [] => some []
  | some (.string s) :: rest => (formatTexts rest).map (s :: ·)
  | _ => none

def evalFormat (template : List Nat) (args : List (Option Value)) : Result Value :=
  match formatTexts args with
  | some texts => do return .string (← AeneasFormat.run template texts)
  | none => .fail .undef

/-- `text.parse().unwrap_or(fallback)`: `str::parse` is `FromStr::from_str`,
linked to the `AeneasParse` model. -/
def evalParseOr : Bool → Option Value → Option Value → Result Value
  | false, some (.str view), some (.uint f) => do
    let r ← AeneasParse.fromStrU32 view
    return .uint (core.result.Result.unwrap_or r f)
  | true, some (.str view), some (.signed f) => do
    let r ← AeneasParse.fromStrI32 view
    return .signed (core.result.Result.unwrap_or r f)
  | _, _, _ => .fail .undef

def evalStringEdit : StringEdit → Option Value → Option Value → Result Value
  | .clear, some (.string s), _ => do return .string (← AeneasMutString.clear s)
  | .pushStr, some (.string s), some (.str t) => do return .string (← AeneasMutString.pushStr s t)
  | .pushChar c, some (.string s), _ => do return .string (← AeneasMutString.push s c)
  | _, _, _ => .fail .undef

-- A malformed nominal value or unobserved tag is distinct from Rust Err ().
def decodeEnumResult (id : Nat) (tags : List Nat) : Option Value → Option (Option Value)
  | some (.enumResult actual payload) =>
    if actual != id then none else
      match payload with
      | none => some none
      | some tag => if tags.contains tag.val then some (some (.enumeration id tag)) else none
  | _ => none

def evalEnumResult (id : Nat) (tags : List Nat) (subject : Option Value)
    (ok : Value → Result Value) (err : Unit → Result Value) : Result Value :=
  match decodeEnumResult id tags subject with
  | some (some payload) => ok payload
  | some none => err ()
  | none => .fail .undef

-- The private witness uses the shared ordering: read the nominal enum's
-- U32 discriminant, choose its edge, and only then evaluate that arm.
def evalEnumMatch (id : Nat) (subject : Option Value)
    (arms : List (Nat × (Unit → Result Value))) : Result Value :=
  match subject with
  | some (.enumeration actual tag) =>
    if actual != id then .fail .undef else
      match arms.find? (fun arm => arm.1 == tag.val) with
      | some (_, arm) => arm ()
      | none => .fail .undef
  | _ => .fail .undef

def evalOptionalU32 (subject : Option Value)
    (present : Value → Result Value) (absent : Unit → Result Value) : Result Value :=
  match subject with
  | some (.optionalU32 (some payload)) => present (.uint payload)
  | some (.optionalU32 none) => absent ()
  | _ => .fail .undef

theorem evalOptionalU32_encoded (value : Option U32)
    (present : Value → Result Value) (absent : Unit → Result Value) :
    evalOptionalU32 (some (.optionalU32 value)) present absent =
      Option.rec (absent ()) (fun payload => present (.uint payload)) value := by cases value <;> rfl

-- Only Some transfers a nominal record to its successor. None and malformed
-- witnesses have distinct outcomes, regardless of any numeric field values.
def evalOptionalRecord {α : Type} (id : Nat) (fields : List OptionalField) (subject : Option Value)
    (present : Value → Result α) (absent : Unit → Result α) : Result α :=
  match subject with
  | some (.optionalRecord actual payload) =>
    if actual != id then .fail .undef
    else match payload with
      | none => absent ()
      | some value =>
        if optionalRecordPayloadMatches id fields value then present value else .fail .undef
  | _ => .fail .undef

-- The pinned IScalar.rem only tests for zero. The source equation keeps
-- that meaning. A separately authenticated Rem(Panic) requires this guard.
noncomputable def guardSignedRem (x y : I32) (source : Result Value) : Result Value :=
  if x.val = -2147483648 ∧ y.val = -1 then .fail .integerOverflow else source

noncomputable def checkedSignedRem (x y : I32) : Result Value :=
  if y.val = 0 then .fail .divisionByZero
  else if x.val = -2147483648 ∧ y.val = -1 then .fail .integerOverflow
  else .ok (.signed ⟨BitVec.srem x.bv y.bv⟩)

theorem guardSignedRem_spec (x y : I32) :
    guardSignedRem x y (do return .signed (← IScalar.rem x y)) = checkedSignedRem x y := by
  by_cases h : y.val = 0 <;> simp [guardSignedRem, checkedSignedRem, IScalar.rem, h, Functor.map]

theorem guardSignedRem_agrees (x y : I32) (source : Result Value)
    (safe : ¬(x.val = -2147483648 ∧ y.val = -1)) :
    guardSignedRem x y source = source := by simp [guardSignedRem, safe]

-- Rust checked_rem maps either arithmetic failure to None. The chosen
-- fallback belongs to the caller. Unrelated failures must still propagate.
noncomputable def remOr (fallback : I32) (result : Result Value) : Result Value :=
  match result.match with
  | .vis (.fail .divisionByZero) _ | .vis (.fail .integerOverflow) _ => .ok (.signed fallback)
  | _ => result

theorem guardTryRem_spec (x y fallback : I32) :
    remOr fallback (guardSignedRem x y (.ok (.signed ((I32.checked_rem x y).getD fallback)))) =
      remOr fallback (checkedSignedRem x y) := by
  by_cases h : y.val = 0
  · simp [guardSignedRem, checkedSignedRem, I32.checked_rem, core.num.checked_rem_IScalar,
      Option.ofResult, IScalar.rem, h, remOr]
  · by_cases k : x.val = -2147483648 ∧ y.val = -1 <;>
      simp [guardSignedRem, checkedSignedRem, I32.checked_rem, core.num.checked_rem_IScalar,
        Option.ofResult, IScalar.rem, h, k, remOr]

noncomputable def evalTryRem (a b : Option Value) : Result Value :=
  match a, b with
  | some (.signed x), some (.signed y) =>
    .ok (match I32.checked_rem x y with
      | none => .optNone
      | some z => .optSome (.signed z))
  | _, _ => .fail .undef

def evalArithmetic (op : ProductOp) (left right : Option Value) : Result Value :=
  match left, right with
  | some (.uint x), some (.uint y) =>
    match op with
    | .mul => do return .uint (← x * y)
    | .div => do return .uint (← x / y)
    | .rem => do return .uint (← x % y)
  | some (.signed x), some (.signed y) =>
    match op with
    | .mul => do return .signed (← x * y)
    | .div => do return .signed (← x / y)
    -- Only the guarded signedRem node has the Rust overflow check.
    | .rem => .fail .undef
  | _, _ => .fail .undef

/-- Negation is fallible at the signed minimum. -/
def evalNegate (operand : Option Value) : Result Value :=
  match operand with
  | some (.signed x) => do return .signed (← -. x)
  | _ => .fail .undef

/-- Checked shifts are computations. A bad count must fail before JS
    can mask it. Interpret both count types using the pinned operations. -/
def evalShift (op : ShiftOp) (left right : Option Value) : Result Value :=
  match left, right with
  | some (.uint x), some (.uint n) => do return .uint (← op.apply x n)
  | some (.uint x), some (.signed n) =>
    match op with
    | .shl => do return .uint (← x <<< n)
    | .shr => do return .uint (← x >>> n)
  | some (.signed x), some (.uint n) =>
    match op with
    | .shl => do return .signed (← x <<< n)
    | .shr => do return .signed (← x >>> n)
  | some (.signed x), some (.signed n) =>
    match op with
    | .shl => do return .signed (← x <<< n)
    | .shr => do return .signed (← x >>> n)
  | _, _ => .fail .undef

/-! ## `BTreeMap<String, u32>` steps, by the model's own functions -/

def evalMapContains : Option Value → Option Value → Result Value
  | some (.textMap en), some (.str key) => do
    return .boolean (← AeneasTextMap.containsKey AeneasTextMap.borrowString AeneasTextMap.compareStr en key)
  | _, _ => .fail .undef

def evalMapLen : Option Value → Result Value
  | some (.textMap en) => do return .usize (← AeneasTextMap.len en)
  | _ => .fail .undef

def evalMapInsert (product : Nat) : Option Value → Option Value → Option Value → Result Value
  | some (.textMap en), some (.string key), some (.uint x) => do
    let r ← AeneasTextMap.insert AeneasTextMap.compareString en key x
    return .record product [encodeOption .uint r.1, .textMap r.2]
  | _, _, _ => .fail .undef

mutual
noncomputable def evalWith (params locals : List Value) : Tree → Result Value
  | .ret a => match evalExpr params locals a with | some v => .ok v | none => .fail .undef
  | .add a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x + y)
      | some (.signed x), some (.signed y) => do return .signed (← x + y)
      | _, _ => .fail .undef
  | .trySignedRem a b => evalTryRem (evalExpr params locals a) (evalExpr params locals b)
  | .signedRem a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.signed x), some (.signed y) => do return .signed (← IScalar.rem x y)
      | _, _ => .fail .undef
  | .arithmetic op a b => evalArithmetic op (evalExpr params locals a) (evalExpr params locals b)
  | .negate a => evalNegate (evalExpr params locals a)
  | .shift op a b => evalShift op (evalExpr params locals a) (evalExpr params locals b)
  | .sub a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x - y)
      | some (.signed x), some (.signed y) => do return .signed (← x - y)
      | _, _ => .fail .undef
  | .branch c yes no => match evalCondition params locals c with
      | some b => if b then evalWith params locals yes else evalWith params locals no
      | none => .fail .undef
  | .matchEnum id subject arms =>
    evalEnumMatch id (evalExpr params locals subject) (evalEnumArmsWith params locals arms)
  | .matchOptionalU32 subject present absent =>
    evalOptionalU32 (evalExpr params locals subject)
      (fun payload => evalWith params (locals ++ [payload]) present)
      (fun _ => evalWith params locals absent)
  | .matchOptionalRecord id fields subject present absent =>
    evalOptionalRecord id fields (evalExpr params locals subject)
      (fun value => evalWith params (locals ++ [value]) present)
      (fun _ => evalWith params locals absent)
  | .matchEnumResult id tags subject ok err =>
    evalEnumResult id tags (evalExpr params locals subject)
      (fun payload => evalWith params (locals ++ [payload]) ok)
      (fun _ => evalWith params locals err)
  | .bind _ value body => do
      let value ← evalWith params locals value
      evalWith params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
  | .call _ _ => .fail .undef
  | .wordArrayGet values index =>
    evalArrayIndex (evalArguments params locals values) (evalExpr params locals index)
  | .vectorIndex element vector index =>
    evalVectorIndex element (evalExpr params locals vector) (evalExpr params locals index)
  | .vectorRemoveFront element productId vector =>
    evalVectorRemoveFront element productId (evalExpr params locals vector)
  | .vectorAppend element vector value =>
    evalVectorAppend element (evalExpr params locals vector) (evalExpr params locals value)
  | .text op operand => evalText op (evalExpr params locals operand)
  | .byteSliceGet slice index => match evalExpr params locals slice, evalExpr params locals index with
      | some (.bytes value), some (.usize index) => do return .byte (← Slice.index_usize value index)
      | _, _ => .fail .undef
  | .loop _ _ initial body => match evalArguments params locals initial with
      | some values => Aeneas.Std.loop (fun state => evalStepWith params (locals ++ state) body) values
      | none => .fail .undef
  | .matchOption subject no yes => match evalExpr params locals subject with
      | some .optNone => evalWith params locals no
      | some (.optSome value) => evalWith params (locals ++ [value]) yes
      | _ => .fail .undef
  | .div a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x / y) | _, _ => .fail .undef
  | .rem a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x % y) | _, _ => .fail .undef
  | .matchResult subject ok err => match evalExpr params locals subject with
      | some (.resOk value) => evalWith params (locals ++ [value]) ok
      | some (.resErr value) => evalWith params (locals ++ [value]) err
      | _ => .fail .undef
  | .mul a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x * y) | _, _ => .fail .undef
  | .byteArith op a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.byte x), some (.byte y) => do return .byte (← op.apply x y) | _, _ => .fail .undef
  | .longArith op a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.long x), some (.long y) => do return .long (← op.apply x y) | _, _ => .fail .undef
  | .mapContains m k => evalMapContains (evalExpr params locals m) (evalExpr params locals k)
  | .mapLen m => evalMapLen (evalExpr params locals m)
  | .mapInsert product m k v =>
    evalMapInsert product (evalExpr params locals m) (evalExpr params locals k) (evalExpr params locals v)
  | .mapNew => .ok (.textMap [])
  | .format template args => evalFormat template (args.map (evalExpr params locals))
  | .parseOr sg text fb => evalParseOr sg (evalExpr params locals text) (evalExpr params locals fb)
  | .vectorList element values => match evalArguments params locals values with
      | some vs => .ok (.vector element vs)
      | none => .fail .undef
  | .vectorRepeat element value count =>
    evalVectorRepeat element (evalExpr params locals value) (evalExpr params locals count)
  | .stringEdit op target operand =>
    evalStringEdit op (evalExpr params locals target) (evalExpr params locals operand)
noncomputable def evalStepWith (params locals : List Value) : LoopStep → Result (ControlFlow (List Value) Value)
  | .cont values => match evalArguments params locals values with
      | some values => .ok (.cont values) | none => .fail .undef
  | .done value => match evalExpr params locals value with
      | some value => .ok (.done value) | none => .fail .undef
  | .branch c yes no => match evalCondition params locals c with
      | some b => if b then evalStepWith params locals yes else evalStepWith params locals no
      | none => .fail .undef
  | .matchOptionalRecord id fields subject present absent =>
    evalOptionalRecord id fields (evalExpr params locals subject)
      (fun value => evalStepWith params (locals ++ [value]) present)
      (fun _ => evalStepWith params locals absent)
  | .bind _ value body => do
      let value ← evalWith params locals value
      evalStepWith params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
noncomputable def evalEnumArmsWith (params locals : List Value) :
    List (Nat × Tree) → List (Nat × (Unit → Result Value))
  | [] => []
  | (tag, arm) :: rest => (tag, fun _ => evalWith params locals arm) :: evalEnumArmsWith params locals rest
end

noncomputable def eval (tree : Tree) (params : List Value) : Result Value := evalWith params [] tree

def encodeVectorElement : VectorElement → String
  | .words => "{\"vector\":\"u32\"}" | .flags => "{\"vector\":\"bool\"}"
  | .i32 => "\"i32\"" | .f64 => "\"f64\""
  | .u8 => "\"u8\"" | .u32 => "\"u32\"" | .bool => "\"bool\"" | .string => "\"string\""
  | .record id => "{\"record\":" ++ toString id ++ "}"
def encodeScalar : Scalar → String
  | .i32 => "\"i32\"" | .f64 => "\"f64\""
  | .unit => "\"unit\"" | .u8 => "\"u8\"" | .u32 => "\"u32\"" | .usize => "\"usize\""
  | .bytes => "\"byte_slice\"" | .bool => "\"bool\"" | .string => "\"string\""
  | .str => "\"str\""
  | .record id => "{\"record\":" ++ toString id ++ "}"
  | .vector element => "{\"vector\":" ++ encodeVectorElement element ++ "}"
  | .enumeration id => "{\"enum\":" ++ toString id ++ "}"
  | .optionalU32 => "\"optional_u32\""
  | .optionalRecord id => "{\"optional_record\":" ++ toString id ++ "}"
  | .enumResult id => "{\"enum_result\":" ++ toString id ++ "}"
  | .option payload => "{\"option\":" ++ encodeScalar payload ++ "}"
  | .result ok err => "{\"result\":[" ++ encodeScalar ok ++ "," ++ encodeScalar err ++ "]}"
  | .u64 => "\"u64\""
  | .textMap => "\"text_map\""

-- Source values of `Result T E`, given the value codecs of both payloads.
def encodeResult {α β : Type} (ok : α → Value) (err : β → Value) : core.result.Result α β → Value
  | .Ok value => .resOk (ok value)
  | .Err value => .resErr (err value)


-- A literal carries the Rust UTF-8 bytes independent of JSON string escaping.
private partial def encodeOptionalFieldRuntime : OptionalField → String
  | .u32 => "\"u32\""
  | .u8 => "\"u8\""
  | .bool => "\"bool\""
  | .string => "\"string\""
  | .record id fields => "{\"record\":" ++ toString id ++ ",\"fields\":[" ++
      String.intercalate "," (fields.map encodeOptionalFieldRuntime) ++ "]}"
  | .vector element item => "{\"vector\":" ++ encodeVectorElement element ++
      ",\"item\":" ++ encodeOptionalFieldRuntime item ++ "}"

@[implemented_by encodeOptionalFieldRuntime]
def encodeOptionalField : OptionalField → String :=
  OptionalField.rec (motive_1 := fun _ => String) (motive_2 := fun _ => List String)
    "\"u32\"" "\"u8\"" "\"bool\"" "\"string\""
    (fun id _ fields => "{\"record\":" ++ toString id ++ ",\"fields\":[" ++
      String.intercalate "," fields ++ "]}")
    (fun element _ item => "{\"vector\":" ++ encodeVectorElement element ++ ",\"item\":" ++ item ++ "}")
    [] (fun _ _ field fields => field :: fields)

def encodeOptionalRecordFields (fields : List OptionalField) : String :=
  "[" ++ String.intercalate "," (fields.map encodeOptionalField) ++ "]"

def encodeStrLiteral (text : String) : String :=
  "[\"str_literal\",[" ++ String.intercalate "," (text.toByteArray.toList.map (fun byte => toString byte.toNat)) ++ "]]"

-- Untrusted executable encoder. The pinned Lean compiler cannot generate native
-- code for a nested recursor directly. Every emitted artifact is separately
-- checked against encodeExpr's kernel definition, not this implementation.
def encodeExprRuntime : ScalarExpr → String
  | .unit => "[\"unit\"]"
  | .param i => "[\"param\"," ++ toString i ++ "]"
  | .local i => "[\"local\"," ++ toString i ++ "]"
  | .literal v => "[\"literal\"," ++ toString v.val ++ "]"
  | .boolean b => "[\"boolean\"," ++ (if b then "true" else "false") ++ "]"
  | .equal a b => "[\"equal\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .different a b => "[\"different\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .less a b => "[\"less\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .not a => "[\"not\"," ++ encodeExprRuntime a ++ "]"
  | .record id fields => "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," (fields.map encodeExprRuntime) ++ "]]"
  | .field id index base => "[\"field\"," ++ toString id ++ "," ++ toString index ++ "," ++ encodeExprRuntime base ++ "]"
  | .byteLiteral v => "[\"byte_literal\"," ++ toString v.val ++ "]"
  | .cast target value => "[\"cast\"," ++ encodeScalar target ++ "," ++ encodeExprRuntime value ++ "]"
  | .lessEqual a b => "[\"less_equal\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .greaterEqual a b => "[\"greater_equal\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .byteSliceLength slice => "[\"byte_slice_len\"," ++ encodeExprRuntime slice ++ "]"
  | .vectorEmpty element => "[\"vector_empty\"," ++ encodeVectorElement element ++ "]"
  | .enumLiteral id tag => "[\"enum_literal\"," ++ toString id ++ "," ++ toString tag.val ++ "]"
  | .optionalU32None => "[\"optional_u32_none\"]"
  | .optionalU32Some value => "[\"optional_u32_some\"," ++ encodeExprRuntime value ++ "]"
  | .vectorLength element vector =>
    "[\"vector_length\"," ++ encodeVectorElement element ++ "," ++ encodeExprRuntime vector ++ "]"
  | .enumResultOk id value =>
    "[\"enum_result_ok\"," ++ toString id ++ "," ++ encodeExprRuntime value ++ "]"
  | .enumResultErr id => "[\"enum_result_err\"," ++ toString id ++ "]"
  | .strLiteral text _ => encodeStrLiteral text
  | .optionalRecordNone id => "[\"optional_record_none\"," ++ toString id ++ "]"
  | .optionalRecordSome id fields value => "[\"optional_record_some\"," ++
    toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++ encodeExprRuntime value ++ "]"
  | .enumTag id value => "[\"enum_tag\"," ++ toString id ++ "," ++ encodeExprRuntime value ++ "]"
  | .none payload => "[\"none\"," ++ encodeScalar payload ++ "]"
  | .some value => "[\"some\"," ++ encodeExprRuntime value ++ "]"
  | .signedLiteral n _ => "[\"signed_literal\"," ++ toString n ++ "]"
  | .resultOk err value => "[\"result_ok\"," ++ encodeScalar err ++ "," ++ encodeExprRuntime value ++ "]"
  | .resultErr ok value => "[\"result_err\"," ++ encodeScalar ok ++ "," ++ encodeExprRuntime value ++ "]"
  | .checked op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .wrap op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .word op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .complement a => "[\"bit_not\"," ++ encodeExprRuntime a ++ "]"
  | .longLiteral v => "[\"u64_literal\"," ++ toString v.val ++ "]"
  | .longCmp op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExprRuntime a ++ "," ++ encodeExprRuntime b ++ "]"
  | .narrowLong target value => "[\"narrow_long\"," ++ encodeScalar target ++ "," ++ encodeExprRuntime value ++ "]"

-- Use the nested kernel recursor explicitly. Well-founded encoding through
-- List.map changes definitional reduction and breaks existing rfl byte witnesses.
@[implemented_by encodeExprRuntime]
def encodeExpr : ScalarExpr → String :=
  ScalarExpr.rec (motive_1 := fun _ => String) (motive_2 := fun _ => List String)
    "[\"unit\"]"
    (fun i => "[\"param\"," ++ toString i ++ "]")
    (fun i => "[\"local\"," ++ toString i ++ "]")
    (fun v => "[\"literal\"," ++ toString v.val ++ "]")
    (fun b => "[\"boolean\"," ++ (if b then "true" else "false") ++ "]")
    (fun _ _ a b => "[\"equal\"," ++ a ++ "," ++ b ++ "]")
    (fun _ _ a b => "[\"different\"," ++ a ++ "," ++ b ++ "]")
    (fun _ _ a b => "[\"less\"," ++ a ++ "," ++ b ++ "]")
    (fun _ _ a b => "[\"greater\"," ++ a ++ "," ++ b ++ "]")
    (fun _ a => "[\"not\"," ++ a ++ "]")
    (fun id _ fields => "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," fields ++ "]]")
    (fun id index _ base => "[\"field\"," ++ toString id ++ "," ++ toString index ++ "," ++ base ++ "]")
    (fun v => "[\"byte_literal\"," ++ toString v.val ++ "]")
    (fun target _ value => "[\"cast\"," ++ encodeScalar target ++ "," ++ value ++ "]")
    (fun _ _ a b => "[\"less_equal\"," ++ a ++ "," ++ b ++ "]")
    (fun _ _ a b => "[\"greater_equal\"," ++ a ++ "," ++ b ++ "]")
    (fun _ slice => "[\"byte_slice_len\"," ++ slice ++ "]")
    (fun element => "[\"vector_empty\"," ++ encodeVectorElement element ++ "]")
    (fun id tag => "[\"enum_literal\"," ++ toString id ++ "," ++ toString tag.val ++ "]")
    "[\"optional_u32_none\"]"
    (fun _ value => "[\"optional_u32_some\"," ++ value ++ "]")
    (fun element _ vector => "[\"vector_length\"," ++ encodeVectorElement element ++ "," ++ vector ++ "]")
    (fun id _ value => "[\"enum_result_ok\"," ++ toString id ++ "," ++ value ++ "]")
    (fun id => "[\"enum_result_err\"," ++ toString id ++ "]")
    (fun text _ => encodeStrLiteral text)
    (fun id => "[\"optional_record_none\"," ++ toString id ++ "]")
    (fun id fields _ value => "[\"optional_record_some\"," ++
      toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++ value ++ "]")
    (fun id _ value => "[\"enum_tag\"," ++ toString id ++ "," ++ value ++ "]")
    (fun payload => "[\"none\"," ++ encodeScalar payload ++ "]")
    (fun _ value => "[\"some\"," ++ value ++ "]")
    (fun n _ => "[\"signed_literal\"," ++ toString n ++ "]")
    (fun err _ value => "[\"result_ok\"," ++ encodeScalar err ++ "," ++ value ++ "]")
    (fun ok _ value => "[\"result_err\"," ++ encodeScalar ok ++ "," ++ value ++ "]")
    (fun op _ _ a b => "[\"" ++ op.tag ++ "\"," ++ a ++ "," ++ b ++ "]")
    (fun op _ _ a b => "[\"" ++ op.tag ++ "\"," ++ a ++ "," ++ b ++ "]")
    (fun op _ _ a b => "[\"" ++ op.tag ++ "\"," ++ a ++ "," ++ b ++ "]")
    (fun _ a => "[\"bit_not\"," ++ a ++ "]")
    (fun v => "[\"u64_literal\"," ++ toString v.val ++ "]")
    (fun op _ _ a b => "[\"" ++ op.tag ++ "\"," ++ a ++ "," ++ b ++ "]")
    (fun target _ value => "[\"narrow_long\"," ++ encodeScalar target ++ "," ++ value ++ "]")
    [] (fun _ _ value rest => value :: rest)

def encodeCondition : Condition → String
  | .atom a => encodeExpr a
  | .less a b => "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"

def StringEdit.tag : StringEdit → String
  | .clear => "\"clear\""
  | .pushStr => "\"push_str\""
  | .pushChar c => "[\"push_char\"," ++ toString c.toNat ++ "]"

def TextOp.prefix : TextOp → String
  | .isEmpty => "[\"str_is_empty\","
  | .toOwned => "[\"string_from_str\","
  | .asStr => "[\"string_as_str\","
  | .trim => "[\"str_trim\","
  | .replace needle _ value _ =>
      "[\"str_replace\"," ++ encodeStrLiteral needle ++ "," ++ encodeStrLiteral value ++ ","
  | .decimal signed => if signed then "[\"i32_to_string\"," else "[\"u32_to_string\","
  | .boolText => "[\"bool_to_string\","
  | .strText => "[\"str_to_string\","

mutual
def encode : Tree → String
  | .ret a => "[\"ret\"," ++ encodeExpr a ++ "]"
  | .add a b => "[\"add\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .signedRem a b => "[\"signed_rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .trySignedRem a b => "[\"try_signed_rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .arithmetic op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .negate a => "[\"negate\"," ++ encodeExpr a ++ "]"
  | .shift op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .sub a b => "[\"sub\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .branch c y n => "[\"branch\"," ++ encodeCondition c ++ "," ++ encode y ++ "," ++ encode n ++ "]"
  | .matchEnum id subject arms =>
    "[\"match_enum\"," ++ toString id ++ "," ++ encodeExpr subject ++ ",[" ++ encodeEnumArms arms ++ "]]"
  | .matchOptionalU32 subject present absent => "[\"match_optional_u32\"," ++
    encodeExpr subject ++ "," ++ encode present ++ "," ++ encode absent ++ "]"
  | .matchOptionalRecord id fields subject present absent => "[\"match_optional_record\"," ++
    toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++ encodeExpr subject ++
      "," ++ encode present ++ "," ++ encode absent ++ "]"
  | .matchEnumResult id tags subject ok err => "[\"match_enum_result\"," ++ toString id ++
      ",[" ++ String.intercalate "," (tags.map toString) ++ "]," ++ encodeExpr subject ++
      "," ++ encode ok ++ "," ++ encode err ++ "]"
  | .bind ty value body => "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encode body ++ "]"
  | .panic => "[\"panic\"]"
  | .assertFail => "[\"assert_fail\"]"
  | .call callee arguments => "[\"call\",\"" ++ callee ++ "\",[" ++ String.intercalate "," (arguments.map encodeExpr) ++ "]]"
  | .wordArrayGet values index => "[\"word_array_get\",[" ++
      String.intercalate "," (values.map encodeExpr) ++ "]," ++ encodeExpr index ++ "]"
  | .vectorIndex element vector index => "[\"vector_index\"," ++ encodeVectorElement element ++
    "," ++ encodeExpr vector ++ "," ++ encodeExpr index ++ "]"
  | .vectorRemoveFront element productId vector =>
    "[\"vector_remove_front\"," ++ encodeVectorElement element ++ "," ++ toString productId ++
      "," ++ encodeExpr vector ++ "]"
  | .vectorAppend element vector value => "[\"vector_append\"," ++ encodeVectorElement element ++
      "," ++ encodeExpr vector ++ "," ++ encodeExpr value ++ "]"
  | .text op operand => op.prefix ++ encodeExpr operand ++ "]"
  | .byteSliceGet slice index => "[\"byte_slice_get\"," ++ encodeExpr slice ++ "," ++ encodeExpr index ++ "]"
  | .loop result states initial body => "[\"loop\"," ++ encodeScalar result ++ ",[" ++
      String.intercalate "," (states.map encodeScalar) ++ "],[" ++
      String.intercalate "," (initial.map encodeExpr) ++ "]," ++ encodeStep body ++ "]"
  | .matchOption subject no yes => "[\"match_option\"," ++ encodeExpr subject ++ "," ++ encode no ++ "," ++ encode yes ++ "]"
  | .div a b => "[\"div\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .rem a b => "[\"rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .matchResult subject ok err => "[\"match_result\"," ++ encodeExpr subject ++ "," ++ encode ok ++ "," ++ encode err ++ "]"
  | .mul a b => "[\"mul\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .byteArith op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .longArith op a b => "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .mapContains m k => "[\"map_contains\"," ++ encodeExpr m ++ "," ++ encodeExpr k ++ "]"
  | .mapLen m => "[\"map_len\"," ++ encodeExpr m ++ "]"
  | .mapInsert product m k v => "[\"map_insert\"," ++ toString product ++ "," ++ encodeExpr m ++ "," ++
      encodeExpr k ++ "," ++ encodeExpr v ++ "]"
  | .mapNew => "[\"map_new\"]"
  | .format template args => "[\"format\",[" ++ String.intercalate "," (template.map toString) ++ "],[" ++
      String.intercalate "," (args.map encodeExpr) ++ "]]"
  | .parseOr sg text fb => "[\"parse_or\"," ++ (if sg then "true" else "false") ++ "," ++
      encodeExpr text ++ "," ++ encodeExpr fb ++ "]"
  | .vectorList element values => "[\"vector_list\"," ++ encodeVectorElement element ++ ",[" ++
      String.intercalate "," (values.map encodeExpr) ++ "]]"
  | .vectorRepeat element value count => "[\"vector_repeat\"," ++ encodeVectorElement element ++ "," ++
      encodeExpr value ++ "," ++ encodeExpr count ++ "]"
  | .stringEdit op target operand => "[\"string_edit\"," ++ op.tag ++ "," ++ encodeExpr target ++ "," ++
      encodeExpr operand ++ "]"
def encodeStep : LoopStep → String
  | .cont values => "[\"continue\",[" ++ String.intercalate "," (values.map encodeExpr) ++ "]]"
  | .done value => "[\"done\"," ++ encodeExpr value ++ "]"
  | .branch c yes no => "[\"branch\"," ++ encodeCondition c ++ "," ++ encodeStep yes ++ "," ++ encodeStep no ++ "]"
  | .matchOptionalRecord id fields subject present absent => "[\"match_optional_record\"," ++
    toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++ encodeExpr subject ++
      "," ++ encodeStep present ++ "," ++ encodeStep absent ++ "]"
  | .bind ty value body => "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encodeStep body ++ "]"
  | .panic => "[\"panic\"]"
  | .assertFail => "[\"assert_fail\"]"
def encodeEnumArms : List (Nat × Tree) → String
  | [] => ""
  | (tag, arm) :: rest =>
    "[" ++ toString tag ++ "," ++ encode arm ++ "]" ++ (if rest.isEmpty then "" else ",") ++ encodeEnumArms rest
end

def document (declName : String) (params : List Scalar) (result : Scalar) (body : Tree) : String :=
  "{\"version\":1,\"functions\":[{\"name\":\"" ++ declName ++ "\",\"parameters\":[" ++
  String.intercalate "," (params.map encodeScalar) ++ "],\"result\":" ++ encodeScalar result ++ ",\"body\":" ++ encode body ++ "}]}"

-- General sequencing/branch facts. These are evaluator facts, not Rust/JS bridges.
theorem return_param (env : List Value) (i : Nat) (v : Value) (h : env[i]? = some v) :
    eval (.ret (.param i)) env = .ok v := by simp [eval, evalWith, evalExpr, h]
theorem select_true (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env [] c = some true) : eval (.branch c y n) env = eval y env := by simp [eval, evalWith, h]
theorem select_false (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env [] c = some false) : eval (.branch c y n) env = eval n env := by simp [eval, evalWith, h]
theorem bind_evaluates_once (env locals : List Value) (ty : Scalar) (value body : Tree) :
    evalWith env locals (.bind ty value body) =
      (do let v ← evalWith env locals value; evalWith env (locals ++ [v]) body) := rfl
theorem unused_panic_is_preserved (env locals : List Value) (ty : Scalar) (body : Tree) :
    evalWith env locals (.bind ty .panic body) = .fail .panic := by simp [evalWith, bind_tc_eq]
@[simp] theorem bind_ite {α β : Type} (p : Prop) [Decidable p] (y n : Result α) (f : α → Result β) :
    Aeneas.Std.bind (if p then y else n) f =
      if p then Aeneas.Std.bind y f else Aeneas.Std.bind n f := by by_cases p <;> simp_all
-- Nondependent elimination of the scalar wrapper, used only by source certificates.
@[simp] theorem u32_cases {α : Sort u} (value : U32) (f : BitVec 32 → α) :
    @UScalar.casesOn .U32 (fun _ => α) value f = f value.bv := by cases value; rfl

theorem dispatch_uint (params locals : List Value) (s tag : ScalarExpr)
    (x y : U32) (yes no : Tree)
    (hs : evalExpr params locals s = some (.uint x))
    (ht : evalExpr params locals tag = some (.uint y)) :
    evalWith params locals (.branch (.atom (.equal s tag)) yes no) =
      if x = y then evalWith params locals yes else evalWith params locals no := by
  simp [evalWith, evalCondition, evalExpr, equalValues, hs, ht, Bool.beq_eq_decide_eq]
theorem return_unit (params locals : List Value) :
    evalWith params locals (.ret .unit) = .ok (.unit ()) := by simp [evalWith, evalExpr]
theorem unit_bind_preserves_failure (params locals : List Value) (body : Tree) :
    evalWith params locals (.bind .unit .assertFail body) = .fail .assertionFailure := by
  simp [evalWith, bind_tc_eq]
theorem unit_equality (x y : Unit) : equalValues (.unit x) (.unit y) = some true := rfl
-- Nominal record evaluator laws; source/callee certificates are separate.
theorem constructed_field (params locals : List Value) (id index : Nat)
    (fields : List ScalarExpr) (values : List Value)
    (evaluated : fields.mapM (evalExpr params locals) = some values) :
    evalExpr params locals (.field id index (.record id fields)) = values[index]? := by
  simp [evalExpr, evaluated]
theorem projection_rejects_wrong_tag (params locals : List Value) (id tag index : Nat)
    (base : ScalarExpr) (values : List Value)
    (evaluated : evalExpr params locals base = some (.record tag values)) (different : tag ≠ id) :
    evalExpr params locals (.field id index base) = none := by
  simp [evalExpr, evaluated, different]
theorem record_equality_is_not_admitted (id other : Nat) (fields others : List Value) :
    equalValues (.record id fields) (.record other others) = none := rfl

-- Unit-valued aliases may carry distinct nominal empty-record encodings.
theorem unit_eta (value : Unit) : value = () := by cases value; rfl

-- Option evaluator law: the some arm sees the payload as its next local.
theorem match_encoded_option {α : Type} (params locals : List Value) (subject : ScalarExpr)
    (codec : α → Value) (value : Option α) (no yes : Tree)
    (evaluated : evalExpr params locals subject = some (encodeOption codec value)) :
    evalWith params locals (.matchOption subject no yes) = match value with
      | Option.none => evalWith params locals no
      | Option.some payload => evalWith params (locals ++ [codec payload]) yes := by
  cases value <;> simp [evalWith, evaluated, encodeOption]
theorem option_equality_is_not_admitted (value : Value) :
    equalValues .optNone value = none := by cases value <;> rfl

-- Result evaluator law: either arm sees its payload as the next local.
theorem match_encoded_result {α β : Type} (params locals : List Value) (subject : ScalarExpr)
    (okCodec : α → Value) (errCodec : β → Value) (value : core.result.Result α β) (ok err : Tree)
    (evaluated : evalExpr params locals subject = some (encodeResult okCodec errCodec value)) :
    evalWith params locals (.matchResult subject ok err) = match value with
      | .Ok payload => evalWith params (locals ++ [okCodec payload]) ok
      | .Err payload => evalWith params (locals ++ [errCodec payload]) err := by
  cases value <;> simp [evalWith, evaluated, encodeResult]

theorem empty_tag_injective (a b : Nat) (equal : Value.record a [] = Value.record b []) : a = b := by
  cases equal
  rfl

/-! ## `vec!` sources

`vec![a, b]` is `Slice.into_vec (Array.to_slice (Array.make n [a, b]))` and
`vec![x; n]` is `from_elem_global` with the element's `Clone`; these lemmas let
source certificates rewrite both to plain lists. -/

theorem result_map_ok {α β : Type} (f : α → β) (a : α) :
    f <$> (Aeneas.Std.Result.ok a : Aeneas.Std.Result α) = Aeneas.Std.Result.ok (f a) := by
  simp [Functor.map]

theorem clone_u32_list : ∀ (l : List U32),
    List.mapM_with_length (liftFun1 core.clone.impls.CloneU32.clone) l = Aeneas.Std.Result.ok ⟨l, rfl⟩
  | [] => rfl
  | a :: l => by
    rw [List.mapM_with_length, clone_u32_list l]
    simp [result_map_ok]

@[simp] theorem from_elem_u32 (x : U32) (n : Usize) :
    Aeneas.Std.bind (alloc.vec.from_elem_global core.clone.CloneU32 x n)
        (fun v => Aeneas.Std.Result.ok (encodeVector .u32 Value.uint v)) =
      (Aeneas.Std.Result.ok (Value.vector .u32 (List.replicate n.val (Value.uint x))) : Aeneas.Std.Result Value) := by
  simp [alloc.vec.from_elem_global, alloc.vec.from_elem, List.clone, clone_u32_list, encodeVector,
    alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.map_replicate]

@[simp] theorem encodeVector_literal {α : Type} (element : VectorElement) (encode : α → Value)
    (n : Usize) (xs : List α) (h : xs.length = n.val) :
    encodeVector element encode (alloc.slice.Slice.into_vec (Array.to_slice (Array.make n xs h))) =
      .vector element (xs.map encode) := by
  simp [encodeVector, alloc.slice.Slice.into_vec, Array.to_slice, alloc.vec.Vec.val]

#print axioms from_elem_u32
#print axioms encodeVector_literal

end AeneasScalar
#print axioms AeneasScalar.return_param
#print axioms AeneasScalar.select_true
#print axioms AeneasScalar.select_false
#print axioms AeneasScalar.bind_evaluates_once
#print axioms AeneasScalar.unused_panic_is_preserved
#print axioms AeneasScalar.bind_ite

#print axioms AeneasScalar.u32_cases
#print axioms AeneasScalar.dispatch_uint

#print axioms AeneasScalar.return_unit
#print axioms AeneasScalar.unit_bind_preserves_failure
#print axioms AeneasScalar.unit_equality

#print axioms AeneasScalar.constructed_field
#print axioms AeneasScalar.projection_rejects_wrong_tag
#print axioms AeneasScalar.record_equality_is_not_admitted

#print axioms AeneasScalar.unit_eta
#print axioms AeneasScalar.match_encoded_option
#print axioms AeneasScalar.option_equality_is_not_admitted
#print axioms AeneasScalar.match_encoded_result

#print axioms AeneasScalar.empty_tag_injective
#print axioms AeneasScalar.signedWordCast
#print axioms AeneasScalar.byteToLong
#print axioms AeneasScalar.wordToLong
#print axioms AeneasScalar.longToByte
#print axioms AeneasScalar.longToWord
