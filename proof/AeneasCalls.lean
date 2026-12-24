import AeneasScalar
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std

abbrev CallResolver := String → List Value → Result Value

-- A compositional body semantics. Calls resolve to the actual source functions
-- in generated certificates; this is not a recursive Core evaluator or a proof
-- of compiler preservation/termination.
mutual
noncomputable def evalCalls (calls : CallResolver) (params locals : List Value) : Tree → Result Value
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
      | some b => if b then evalCalls calls params locals yes else evalCalls calls params locals no
      | none => .fail .undef
  | .matchEnum id subject arms =>
    evalEnumMatch id (evalExpr params locals subject) (evalEnumArmsCalls calls params locals arms)
  | .matchOptionalU32 subject present absent =>
    evalOptionalU32 (evalExpr params locals subject)
      (fun payload => evalCalls calls params (locals ++ [payload]) present)
      (fun _ => evalCalls calls params locals absent)
  | .matchOptionalRecord id fields subject present absent =>
    evalOptionalRecord id fields (evalExpr params locals subject)
      (fun value => evalCalls calls params (locals ++ [value]) present)
      (fun _ => evalCalls calls params locals absent)
  | .matchEnumResult id tags subject ok err =>
    evalEnumResult id tags (evalExpr params locals subject)
      (fun payload => evalCalls calls params (locals ++ [payload]) ok)
      (fun _ => evalCalls calls params locals err)
  | .bind _ value body => do
      let value ← evalCalls calls params locals value
      evalCalls calls params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
  | .call callee arguments => match evalArguments params locals arguments with
      | some values => calls callee values
      | none => .fail .undef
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
      | some values => Aeneas.Std.loop (fun state => evalStepCalls calls params (locals ++ state) body) values
      | none => .fail .undef
  | .matchOption subject no yes => match evalExpr params locals subject with
      | some .optNone => evalCalls calls params locals no
      | some (.optSome value) => evalCalls calls params (locals ++ [value]) yes
      | _ => .fail .undef
  | .div a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x / y) | _, _ => .fail .undef
  | .rem a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x % y) | _, _ => .fail .undef
  | .matchResult subject ok err => match evalExpr params locals subject with
      | some (.resOk value) => evalCalls calls params (locals ++ [value]) ok
      | some (.resErr value) => evalCalls calls params (locals ++ [value]) err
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
noncomputable def evalStepCalls (calls : CallResolver) (params locals : List Value) :
    LoopStep → Result (ControlFlow (List Value) Value)
  | .cont values => match evalArguments params locals values with
      | some values => .ok (.cont values) | none => .fail .undef
  | .done value => match evalExpr params locals value with
      | some value => .ok (.done value) | none => .fail .undef
  | .branch c yes no => match evalCondition params locals c with
      | some b => if b then evalStepCalls calls params locals yes else evalStepCalls calls params locals no
      | none => .fail .undef
  | .matchOptionalRecord id fields subject present absent =>
    evalOptionalRecord id fields (evalExpr params locals subject)
      (fun value => evalStepCalls calls params (locals ++ [value]) present)
      (fun _ => evalStepCalls calls params locals absent)
  | .bind _ value body => do
      let value ← evalCalls calls params locals value
      evalStepCalls calls params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
noncomputable def evalEnumArmsCalls (calls : CallResolver) (params locals : List Value) :
    List (Nat × Tree) → List (Nat × (Unit → Result Value))
  | [] => []
  | (tag, arm) :: rest =>
    (tag, fun _ => evalCalls calls params locals arm) :: evalEnumArmsCalls calls params locals rest
end

theorem bind_enumResult_cases {α β γ : Type}
    (value : Aeneas.Std.core.result.Result α Unit)
    (yes : α → Result β) (no : Unit → Result β) (next : β → Result γ) :
    Aeneas.Std.bind (core.result.Result.casesOn (motive := fun _ => Result β) value yes no) next =
      core.result.Result.casesOn (motive := fun _ => Result γ) value
        (fun payload => Aeneas.Std.bind (yes payload) next)
        (fun error => Aeneas.Std.bind (no error) next) := by
  cases value <;> rfl

-- Vector append proofs expose the mapped fields of an encoded vector.
theorem evalVectorLength_mapped {α : Type} (element : VectorElement)
    (encode : α → Value) (vector : alloc.vec.Vec α) :
    evalVectorLength element (.vector element (vector.val.map encode)) =
      some (.usize (alloc.vec.Vec.len vector)) :=
  evalVectorLength_encodeVector element encode vector

-- Private fixed arrays have no intervening observable reads or writes.
theorem wordArrayGet_make (n : Usize) (xs : List U32) (h : xs.length = n.val) (i : Usize) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.make n xs h) i =
      readWordArray (xs.map Value.uint) i := by
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
    Aeneas.Std.Array.make_val, readWordArray, List.getElem?_map]
  cases xs[i.val]? <;> rfl

#print axioms wordArrayGet_make

-- Match the result effect before encoding the selected element. In particular,
-- failure carries the same bounds error and never runs a continuation.
theorem evalVectorIndex_mapped {α : Type} (element : VectorElement)
    (encode : α → Value) (vector : alloc.vec.Vec α) (index : Usize) :
    evalVectorIndex element (some (.vector element (vector.val.map encode))) (some (.usize index)) =
      Aeneas.Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vector index)
        (fun value => .ok (encode value)) := by
  rw [alloc.vec.Vec.index_slice_index]
  by_cases inside : index.val < vector.val.length
  · simp [evalVectorIndex, List.length_map, vector.property, alloc.vec.Vec.index_usize, inside,
      Aeneas.Std.bind_ok]
  · simp [evalVectorIndex, List.length_map, vector.property, alloc.vec.Vec.index_usize, inside,
      Aeneas.Std.bind_fail]

theorem evalVectorIndex_encodeVector {α : Type} (element : VectorElement)
    (encode : α → Value) (vector : alloc.vec.Vec α) (index : Usize) :
    evalVectorIndex element (some (encodeVector element encode vector)) (some (.usize index)) =
      Aeneas.Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vector index)
        (fun value => .ok (encode value)) :=
  evalVectorIndex_mapped element encode vector index

theorem bind_option_record_cases {α β γ : Type}
    (value : Option α) (absent : Result β) (present : α → Result β) (next : β → Result γ) :
    Aeneas.Std.bind (Option.rec (motive := fun _ => Result β) absent present value) next =
      Option.rec (motive := fun _ => Result γ) (Aeneas.Std.bind absent next)
        (fun payload => Aeneas.Std.bind (present payload) next) value := by
  cases value <;> rfl

def declarationJSON (entry : String × List Scalar × Scalar × Tree) : String :=
  let (callee, params, result, body) := entry
  "{\"name\":\"" ++ callee ++ "\",\"parameters\":[" ++
  String.intercalate "," (params.map encodeScalar) ++ "],\"result\":" ++ encodeScalar result ++ ",\"body\":" ++ encode body ++ "}"
def documentMany (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  "{\"version\":1,\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"

-- Layout labels are restricted ASCII source metadata in the untrusted exporter.
def documentWithRecords (records : List (String × List (String × Scalar)))
    (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  if records.isEmpty then documentMany entries else
  let layouts := records.map (fun (recordName,fields) => "{\"name\":\"" ++ recordName ++ "\",\"fields\":[" ++
    String.intercalate "," (fields.map (fun (label,ty) => "{\"name\":\"" ++ label ++ "\",\"ty\":" ++ encodeScalar ty ++ "}")) ++ "]}")
  "{\"version\":1,\"records\":[" ++ String.intercalate "," layouts ++ "],\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"

-- Pointer-aware artifacts alone carry this optional operational source context.
-- The original documentWithRecords function and all fixed-width bytes are kept.
def documentWithSourceTarget (target : AeneasSourceTarget.Header)
    (records : List (String × List (String × Scalar)))
    (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  let layouts := records.map (fun (recordName,fields) => "{\"name\":\"" ++ recordName ++ "\",\"fields\":[" ++
    String.intercalate "," (fields.map (fun (label,ty) => "{\"name\":\"" ++ label ++ "\",\"ty\":" ++ encodeScalar ty ++ "}")) ++ "]}")
  "{\"version\":1,\"source_target\":" ++ AeneasSourceTarget.encode target ++
    (if records.isEmpty then "" else ",\"records\":[" ++ String.intercalate "," layouts ++ "]") ++
    ",\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"

abbrev HostedSignature := String × String × List Scalar × Scalar

def hostedSignatureJSON (entry : HostedSignature) : String :=
  let (callee, externalName, argumentTypes, returnType) := entry
  "{\"name\":\"" ++ callee ++ "\",\"symbol\":\"" ++ externalName ++
    "\",\"parameters\":[" ++ String.intercalate "," (argumentTypes.map encodeScalar) ++
    "],\"result\":" ++ encodeScalar returnType ++ "}"


theorem call_reads_saved_arguments (calls : CallResolver) (params locals : List Value)
    (callee : String) (arguments : List ScalarExpr) (values : List Value)
    (read : evalArguments params locals arguments = some values) :
    evalCalls calls params locals (.call callee arguments) = calls callee values := by simp [evalCalls, read]
theorem call_failure_skips_continuation (calls : CallResolver) (params locals : List Value)
    (callee : String) (arguments : List ScalarExpr) (values : List Value)
    (read : evalArguments params locals arguments = some values)
    (failed : calls callee values = .fail error) (ty : Scalar) (body : Tree) :
    evalCalls calls params locals (.bind ty (.call callee arguments) body) = .fail error := by
  simp [evalCalls, read, failed, bind_tc_eq]
-- Matching a source option value selects the same arm as the source match.
theorem calls_match_encoded_option {α : Type} (calls : CallResolver) (params locals : List Value)
    (subject : ScalarExpr) (codec : α → Value) (value : Option α) (no yes : Tree)
    (evaluated : evalExpr params locals subject = some (encodeOption codec value)) :
    evalCalls calls params locals (.matchOption subject no yes) = match value with
      | Option.none => evalCalls calls params locals no
      | Option.some payload => evalCalls calls params (locals ++ [codec payload]) yes := by
  cases value <;> simp [evalCalls, evaluated, encodeOption]
-- Matching a source result value selects the same arm as the source match.
theorem calls_match_encoded_result {α β : Type} (calls : CallResolver) (params locals : List Value)
    (subject : ScalarExpr) (okCodec : α → Value) (errCodec : β → Value)
    (value : core.result.Result α β) (ok err : Tree)
    (evaluated : evalExpr params locals subject = some (encodeResult okCodec errCodec value)) :
    evalCalls calls params locals (.matchResult subject ok err) = match value with
      | .Ok payload => evalCalls calls params (locals ++ [okCodec payload]) ok
      | .Err payload => evalCalls calls params (locals ++ [errCodec payload]) err := by
  cases value <;> simp [evalCalls, evaluated, encodeResult]
end AeneasScalar
#print axioms AeneasScalar.call_reads_saved_arguments
#print axioms AeneasScalar.calls_match_encoded_option
#print axioms AeneasScalar.calls_match_encoded_result
#print axioms AeneasScalar.call_failure_skips_continuation

namespace AeneasScalar
-- New nominal layouts are optional. Existing record/scalar and pointer-aware
-- document encoders retain their exact original bytes when there are no enums.
def enumLayoutJSON (entry : String × List Nat) : String :=
  "{\"name\":\"" ++ entry.1 ++ "\",\"discriminants\":[" ++
    String.intercalate "," (entry.2.map toString) ++ "]}"
def documentWithEnumLayouts (target : Option AeneasSourceTarget.Header)
    (records : List (String × List (String × Scalar)))
    (enums : List (String × List Nat))
    (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  let layouts := records.map (fun (recordName,fields) => "{\"name\":\"" ++ recordName ++ "\",\"fields\":[" ++
    String.intercalate "," (fields.map (fun (label,ty) => "{\"name\":\"" ++ label ++ "\",\"ty\":" ++ encodeScalar ty ++ "}")) ++ "]}")
  "{\"version\":1" ++
    (match target with | none => "" | some header => ",\"source_target\":" ++ AeneasSourceTarget.encode header) ++
    ",\"enums\":[" ++ String.intercalate "," (enums.map enumLayoutJSON) ++ "]" ++
    (if records.isEmpty then "" else ",\"records\":[" ++ String.intercalate "," layouts ++ "]") ++
    ",\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"
-- Build an object prefix from typed fields so exact-byte certificates can
-- rewrite small chunks before concatenation, with no dynamic string slicing.
def documentWithHosts (hosts : List HostedSignature) (target : AeneasSourceTarget.Header)
    (records : List (String × List (String × Scalar)))
    (enums : List (String × List Nat))
    (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  let layouts := records.map (fun (recordName,fields) => "{\"name\":\"" ++ recordName ++ "\",\"fields\":[" ++
    String.intercalate "," (fields.map (fun (label,ty) => "{\"name\":\"" ++ label ++ "\",\"ty\":" ++ encodeScalar ty ++ "}")) ++ "]}")
  "{\"version\":1,\"source_target\":" ++ AeneasSourceTarget.encode target ++
    ",\"hosts\":[" ++ String.intercalate "," (hosts.map hostedSignatureJSON) ++ "]" ++
    (if enums.isEmpty then "" else ",\"enums\":[" ++ String.intercalate "," (enums.map enumLayoutJSON) ++ "]") ++
    (if records.isEmpty then "" else ",\"records\":[" ++ String.intercalate "," layouts ++ "]") ++
    ",\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"
end AeneasScalar
