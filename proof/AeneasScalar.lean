import Aeneas
import AeneasBorrowedText
import AeneasSourceTarget
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std
-- Only existing fixed scalar and nominal-record element contracts are admitted.
-- Pointer-width-dependent, nested-vector and reference elements remain refused.
inductive VectorElement where
  | u32 | u8 | bool | string | record (id : Nat)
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
  | i32
  /-- Rust `Result<T, E>` with scalar payloads. -/
  | result (ok err : Scalar)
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
  | resOk (value : Value)
  | resErr (value : Value)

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
  -- `Ok(value)` and `Err(value)`; each names the type of the other arm.
  | resultOk (err : Scalar) (value : ScalarExpr)
  | resultErr (ok : Scalar) (value : ScalarExpr)
  deriving Repr
inductive Condition where
  | atom (value : ScalarExpr)
  | less (left right : ScalarExpr)
  | greater (left right : ScalarExpr)
  deriving Repr
inductive TextOp where
  | isEmpty | toOwned | trim | asStr
  deriving Repr

def TextOp.input : TextOp → Scalar
  | .asStr => .string
  | _ => .str

def TextOp.result : TextOp → Scalar
  | .isEmpty => .bool
  | .toOwned => .string
  | .trim | .asStr => .str

mutual
inductive Tree where
  | ret (value : ScalarExpr)
  | add (left right : ScalarExpr)
  | sub (left right : ScalarExpr)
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
  | vectorIndex (element : VectorElement) (vector index : ScalarExpr)
  | vectorAppend (element : VectorElement) (vector value : ScalarExpr)
  | text (op : TextOp) (operand : ScalarExpr)
  | loop (result : Scalar) (states : List Scalar) (initial : List ScalarExpr) (body : LoopStep)
  -- The some arm binds the payload as the next local.
  | matchOption (subject : ScalarExpr) (none some : Tree)
  -- Each arm binds its payload as the next local.
  | matchResult (subject : ScalarExpr) (ok err : Tree)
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
  | .uint x, .uint y => some (x == y)
  | .byte x, .byte y => some (x == y)
  | .usize x, .usize y => some (x == y)
  | .boolean x, .boolean y => some (x == y)
  | _, _ => none

def castValue : Scalar → Value → Option Value
  | .usize, .uint x => some (.usize (UScalar.cast .Usize x))
  | .u8, .byte x => some (.byte (UScalar.cast .U8 x))
  | .u8, .uint x => some (.byte (UScalar.cast .U8 x))
  | .u32, .byte x => some (.uint (UScalar.cast .U32 x))
  | .u32, .uint x => some (.uint (UScalar.cast .U32 x))
  | _, _ => none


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
  | .cast target value => do castValue target (← evalExpr params locals value)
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
      | some (.byte x), some (.byte y) => some (.boolean (decide (x < y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x < y))) | _, _ => none
  | .greater a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x > y)))
      | some (.byte x), some (.byte y) => some (.boolean (decide (x > y)))
      | some (.usize x), some (.usize y) => some (.boolean (decide (x > y))) | _, _ => none
  | .lessEqual a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x ≤ y)))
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

-- The candidate dense-vector contract permits a result of at most U32.max
-- elements. The source certificate proves that admitted Rust paths agree with
-- this cap, even when the pinned Aeneas source models a wider usize.
def evalVectorAppend (element : VectorElement) : Option Value → Option Value → Result Value
  | some (.vector actual values), some value =>
    if actual ≠ element then .fail .undef
    else if values.length < U32.max then .ok (.vector element (values ++ [value]))
    else .fail .maximumSizeExceeded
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
  | .isEmpty, some (.str view) => do return .boolean (← AeneasBorrowedText.isEmpty view)
  | .toOwned, some (.str view) => do return .string (← AeneasBorrowedText.toOwned view)
  | .trim, some (.str view) => do return .str (← AeneasBorrowedText.trim view)
  | .asStr, some (.string owned) => do return .str (← AeneasBorrowedText.borrowOwned owned)
  | _, _ => .fail .undef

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

mutual
noncomputable def evalWith (params locals : List Value) : Tree → Result Value
  | .ret a => match evalExpr params locals a with | some v => .ok v | none => .fail .undef
  | .add a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x + y) | _, _ => .fail .undef
  | .sub a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x - y) | _, _ => .fail .undef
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
  | .vectorIndex element vector index =>
    evalVectorIndex element (evalExpr params locals vector) (evalExpr params locals index)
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
  | .matchResult subject ok err => match evalExpr params locals subject with
      | some (.resOk value) => evalWith params (locals ++ [value]) ok
      | some (.resErr value) => evalWith params (locals ++ [value]) err
      | _ => .fail .undef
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
  | .u8 => "\"u8\"" | .u32 => "\"u32\"" | .bool => "\"bool\"" | .string => "\"string\""
  | .record id => "{\"record\":" ++ toString id ++ "}"
def encodeScalar : Scalar → String
  | .i32 => "\"i32\""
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

-- Source values of `Option T`, given the value codec of the payload.
def encodeOption {α : Type} (payload : α → Value) : Option α → Value
  | Option.none => .optNone
  | Option.some value => .optSome (payload value)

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
  | .resultOk err value => "[\"result_ok\"," ++ encodeScalar err ++ "," ++ encodeExprRuntime value ++ "]"
  | .resultErr ok value => "[\"result_err\"," ++ encodeScalar ok ++ "," ++ encodeExprRuntime value ++ "]"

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
    (fun err _ value => "[\"result_ok\"," ++ encodeScalar err ++ "," ++ value ++ "]")
    (fun ok _ value => "[\"result_err\"," ++ encodeScalar ok ++ "," ++ value ++ "]")
    [] (fun _ _ value rest => value :: rest)

def encodeCondition : Condition → String
  | .atom a => encodeExpr a
  | .less a b => "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"

def TextOp.tag : TextOp → String
  | .isEmpty => "str_is_empty"
  | .toOwned => "string_from_str"
  | .asStr => "string_as_str"
  | .trim => "str_trim"

mutual
def encode : Tree → String
  | .ret a => "[\"ret\"," ++ encodeExpr a ++ "]"
  | .add a b => "[\"add\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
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
  | .vectorIndex element vector index => "[\"vector_index\"," ++ encodeVectorElement element ++
    "," ++ encodeExpr vector ++ "," ++ encodeExpr index ++ "]"
  | .vectorAppend element vector value => "[\"vector_append\"," ++ encodeVectorElement element ++
      "," ++ encodeExpr vector ++ "," ++ encodeExpr value ++ "]"
  | .text op operand => "[\"" ++ op.tag ++ "\"," ++ encodeExpr operand ++ "]"
  | .byteSliceGet slice index => "[\"byte_slice_get\"," ++ encodeExpr slice ++ "," ++ encodeExpr index ++ "]"
  | .loop result states initial body => "[\"loop\"," ++ encodeScalar result ++ ",[" ++
      String.intercalate "," (states.map encodeScalar) ++ "],[" ++
      String.intercalate "," (initial.map encodeExpr) ++ "]," ++ encodeStep body ++ "]"
  | .matchOption subject no yes => "[\"match_option\"," ++ encodeExpr subject ++ "," ++ encode no ++ "," ++ encode yes ++ "]"
  | .matchResult subject ok err => "[\"match_result\"," ++ encodeExpr subject ++ "," ++ encode ok ++ "," ++ encode err ++ "]"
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
