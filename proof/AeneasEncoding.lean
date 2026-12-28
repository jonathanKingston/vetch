import AeneasScalar
import Lean

/- Compositional laws for the existing logical encoder. Certificates use these
opaque kernel-checked equalities to avoid repeatedly normalizing a complete
nested IR while checking document bytes. No executable/native decision oracle. -/
namespace AeneasScalar

theorem encodeExpr_enumLiteral_bytes (id : Nat) (tag : Fin 4294967296) :
    encodeExpr (.enumLiteral id tag) = "[\"enum_literal\"," ++ toString id ++ "," ++ toString tag.val ++ "]" := rfl

theorem encodeExpr_enumTag_bytes (id : Nat) (value : ScalarExpr) :
    encodeExpr (.enumTag id value) =
      "[\"enum_tag\"," ++ toString id ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_optionalU32Some_bytes (value : ScalarExpr) :
    encodeExpr (.optionalU32Some value) =
      "[\"optional_u32_some\"," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_vectorEmpty_bytes (element : VectorElement) :
    encodeExpr (.vectorEmpty element) = "[\"vector_empty\"," ++ encodeVectorElement element ++ "]" := rfl

theorem encodeExpr_equal_bytes (a b : ScalarExpr) :
    encodeExpr (.equal a b) = "[\"equal\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_different_bytes (a b : ScalarExpr) :
    encodeExpr (.different a b) = "[\"different\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_less_bytes (a b : ScalarExpr) :
    encodeExpr (.less a b) = "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_greater_bytes (a b : ScalarExpr) :
    encodeExpr (.greater a b) = "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_lessEqual_bytes (a b : ScalarExpr) :
    encodeExpr (.lessEqual a b) = "[\"less_equal\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_greaterEqual_bytes (a b : ScalarExpr) :
    encodeExpr (.greaterEqual a b) = "[\"greater_equal\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_cast_bytes (target : Scalar) (value : ScalarExpr) :
    encodeExpr (.cast target value) = "[\"cast\"," ++ encodeScalar target ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_narrowLong_bytes (target : Scalar) (value : ScalarExpr) :
    encodeExpr (.narrowLong target value) =
      "[\"narrow_long\"," ++ encodeScalar target ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_enumResultOk_bytes (id : Nat) (value : ScalarExpr) :
    encodeExpr (.enumResultOk id value) = "[\"enum_result_ok\"," ++ toString id ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_vectorLength_bytes (element : VectorElement) (vector : ScalarExpr) :
    encodeExpr (.vectorLength element vector) =
      "[\"vector_length\"," ++ encodeVectorElement element ++ "," ++ encodeExpr vector ++ "]" := rfl

theorem encodeExpr_byteSliceLength_bytes (slice : ScalarExpr) :
    encodeExpr (.byteSliceLength slice) = "[\"byte_slice_len\"," ++ encodeExpr slice ++ "]" := rfl

theorem encode_byteSliceGet_bytes (slice index : ScalarExpr) :
    encode (.byteSliceGet slice index) = "[\"byte_slice_get\"," ++ encodeExpr slice ++ "," ++ encodeExpr index ++ "]" := rfl

theorem encode_byteArith_bytes (op : ByteOp) (a b : ScalarExpr) :
    encode (.byteArith op a b) = "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

theorem encode_longArith_bytes (op : LongOp) (a b : ScalarExpr) :
    encode (.longArith op a b) = "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

theorem encodeExpr_longCmp_bytes (op : LongCmp) (a b : ScalarExpr) :
    encodeExpr (.longCmp op a b) = "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

theorem encodeExpr_not_bytes (a : ScalarExpr) :
    encodeExpr (.not a) = "[\"not\"," ++ encodeExpr a ++ "]" := rfl
theorem encodeExpr_optionalRecordSome_bytes (id : Nat) (fields : List OptionalField) (value : ScalarExpr) :
    encodeExpr (.optionalRecordSome id fields value) = "[\"optional_record_some\"," ++
      toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encodeExpr_strLiteral_bytes (text : String) (bound : text.toByteArray.size ≤ Aeneas.Std.U32.max) :
    encodeExpr (.strLiteral text bound) = encodeStrLiteral text := rfl

-- The UTF-8 conversion and every separator remain part of the kernel equality.
private theorem byteArrayListLoop (bytes : ByteArray) (index : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes index acc = acc.reverse ++ bytes.data.toList.drop index := by
  rw [ByteArray.toList.loop.eq_def]
  split
  next inside =>
    rw [byteArrayListLoop bytes (index+1) (bytes.get! index :: acc)]
    simp only [List.reverse_cons, List.append_assoc]
    congr 1
    have inArray : index < bytes.data.size := by simpa only [ByteArray.size_data] using inside
    have inList : index < bytes.data.toList.length := by simpa using inArray
    rw [List.drop_eq_getElem_cons inList]
    rw [Array.getElem_toList inList]
    exact congrArg (fun b => b :: bytes.data.toList.drop (index + 1))
      (getElem!_pos bytes.data index inArray)
  next outside =>
    rw [List.drop_eq_nil_of_le (by simpa using (show bytes.data.size ≤ index by
      simpa only [ByteArray.size_data] using Nat.le_of_not_gt outside))]
    simp
termination_by bytes.size - index
decreasing_by omega

private theorem byteArrayList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  rw [ByteArray.toList.eq_1, byteArrayListLoop]
  rfl

def utf8DecimalBody (text : String) : String :=
  String.intercalate "," (text.toByteArray.toList.map (fun byte => toString byte.toNat))

private theorem byteTokensNonempty (text : String) (nonempty : text ≠ "") :
    text.toByteArray.toList.map (fun byte => toString byte.toNat) ≠ [] := by
  intro empty
  apply nonempty
  apply String.toByteArray_eq_empty_iff.mp
  apply ByteArray.ext
  simp only [ByteArray.data_empty]
  apply Array.toList_eq_nil_iff.mp
  rw [← byteArrayList]
  exact List.map_eq_nil_iff.mp empty

theorem utf8DecimalBody_append (left right : String) (first : left ≠ "") (last : right ≠ "") :
    utf8DecimalBody (left ++ right) = utf8DecimalBody left ++ "," ++ utf8DecimalBody right := by
  unfold utf8DecimalBody
  rw [String.toByteArray_append, byteArrayList, ByteArray.toList_data_append, List.map_append,
    ← byteArrayList, ← byteArrayList]
  exact String.intercalate_append_of_ne_nil (byteTokensNonempty left first) (byteTokensNonempty right last)

theorem utf8DecimalBody_join (parts : List String)
    (allNonempty : parts.all (· != "") = true) :
    utf8DecimalBody (String.join parts) = String.intercalate "," (parts.map utf8DecimalBody) := by
  induction parts with
  | nil => simp only [utf8DecimalBody, String.join_nil, String.toByteArray_empty,
      ByteArray.toList_empty, List.map_nil, String.intercalate_nil]
  | cons chunk rest ih =>
    have first : chunk ≠ "" := by
      simpa using (Bool.and_eq_true_iff.mp allNonempty).1
    have restOk := (Bool.and_eq_true_iff.mp allNonempty).2
    cases rest with
    | nil => simp only [String.join_cons, String.join_nil, String.append_empty,
        List.map_cons, List.map_nil, String.intercalate_singleton]
    | cons next rest =>
      have second : next ≠ "" := by
        simpa using (Bool.and_eq_true_iff.mp restOk).1
      have tail : String.join (next :: rest) ≠ "" := by
        rw [String.join_cons, ne_eq, String.append_eq_empty_iff]
        exact fun empty => second empty.1
      rw [String.join_cons, utf8DecimalBody_append _ _ first tail, ih restOk]
      symm
      exact String.intercalate_cons_of_ne_nil (by simp)

theorem encodeStrLiteral_body (text : String) :
    encodeStrLiteral text = "[\"str_literal\",[" ++ utf8DecimalBody text ++ "]]" := rfl

theorem encodeExpr_field_bytes (id index : Nat) (base : ScalarExpr) :
    encodeExpr (.field id index base) = "[\"field\"," ++ toString id ++ "," ++ toString index ++ "," ++ encodeExpr base ++ "]" := rfl

theorem encodeExpr_record_bytes (id : Nat) (fields : List ScalarExpr) :
    encodeExpr (.record id fields) = "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," (fields.map encodeExpr) ++ "]]" := by
  apply congrArg (fun values : List String => "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," values ++ "]]")
  induction fields with
  | nil => rfl
  | cons head tail ih =>
    change encodeExpr head :: _ = encodeExpr head :: _
    exact congrArg (List.cons (encodeExpr head)) ih

theorem encodeExpr_none_bytes (payload : Scalar) :
    encodeExpr (.none payload) = "[\"none\"," ++ encodeScalar payload ++ "]" := rfl
theorem encodeExpr_some_bytes (value : ScalarExpr) :
    encodeExpr (.some value) = "[\"some\"," ++ encodeExpr value ++ "]" := rfl
theorem encode_matchOption_bytes (subject : ScalarExpr) (no yes : Tree) :
    encode (.matchOption subject no yes) = "[\"match_option\"," ++ encodeExpr subject ++ "," ++ encode no ++ "," ++ encode yes ++ "]" := rfl
theorem encodeExpr_word_bytes (op : WordOp) (a b : ScalarExpr) :
    encodeExpr (.word op a b) =
      "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_checked_bytes (op : CheckedOp) (a b : ScalarExpr) :
    encodeExpr (.checked op a b) =
      "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_wrap_bytes (op : WrapOp) (a b : ScalarExpr) :
    encodeExpr (.wrap op a b) =
      "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_complement_bytes (a : ScalarExpr) :
    encodeExpr (.complement a) = "[\"bit_not\"," ++ encodeExpr a ++ "]" := rfl

theorem encodeExpr_resultOk_bytes (err : Scalar) (value : ScalarExpr) :
    encodeExpr (.resultOk err value) = "[\"result_ok\"," ++ encodeScalar err ++ "," ++ encodeExpr value ++ "]" := rfl
theorem encodeExpr_resultErr_bytes (ok : Scalar) (value : ScalarExpr) :
    encodeExpr (.resultErr ok value) = "[\"result_err\"," ++ encodeScalar ok ++ "," ++ encodeExpr value ++ "]" := rfl
theorem encode_matchResult_bytes (subject : ScalarExpr) (ok err : Tree) :
    encode (.matchResult subject ok err) = "[\"match_result\"," ++ encodeExpr subject ++ "," ++ encode ok ++ "," ++ encode err ++ "]" := rfl
theorem encode_ret_bytes (e : ScalarExpr) : encode (.ret e) = "[\"ret\"," ++ encodeExpr e ++ "]" := rfl
theorem encode_arithmetic_bytes (op : ProductOp) (a b : ScalarExpr) :
    encode (.arithmetic op a b) =
      "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

#print axioms encode_arithmetic_bytes

theorem encode_negate_bytes (a : ScalarExpr) :
    encode (.negate a) = "[\"negate\"," ++ encodeExpr a ++ "]" := rfl

#print axioms encode_negate_bytes

theorem encode_shift_bytes (op : ShiftOp) (a b : ScalarExpr) :
    encode (.shift op a b) =
      "[\"" ++ op.tag ++ "\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

#print axioms encode_shift_bytes

theorem encode_add_bytes (a b : ScalarExpr) : encode (.add a b) = "[\"add\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_signedRem_bytes (a b : ScalarExpr) : encode (.signedRem a b) = "[\"signed_rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_trySignedRem_bytes (a b : ScalarExpr) : encode (.trySignedRem a b) = "[\"try_signed_rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_sub_bytes (a b : ScalarExpr) : encode (.sub a b) = "[\"sub\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_div_bytes (a b : ScalarExpr) : encode (.div a b) = "[\"div\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_rem_bytes (a b : ScalarExpr) : encode (.rem a b) = "[\"rem\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_mul_bytes (a b : ScalarExpr) : encode (.mul a b) = "[\"mul\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_matchEnum_bytes (id : Nat) (subject : ScalarExpr) (arms : List (Nat × Tree)) :
    encode (.matchEnum id subject arms) =
      "[\"match_enum\"," ++ toString id ++ "," ++ encodeExpr subject ++ ",[" ++ encodeEnumArms arms ++ "]]" := rfl
theorem encodeEnumArms_cons_bytes (tag : Nat) (arm : Tree) (rest : List (Nat × Tree)) :
    encodeEnumArms ((tag, arm) :: rest) =
      "[" ++ toString tag ++ "," ++ encode arm ++ "]" ++ (if rest.isEmpty then "" else ",") ++
        encodeEnumArms rest := rfl
theorem encode_matchOptionalU32_bytes (subject : ScalarExpr) (present absent : Tree) :
    encode (.matchOptionalU32 subject present absent) = "[\"match_optional_u32\"," ++
      encodeExpr subject ++ "," ++ encode present ++ "," ++ encode absent ++ "]" := rfl
theorem encode_matchOptionalRecord_bytes (id : Nat) (fields : List OptionalField) (subject : ScalarExpr)
    (present absent : Tree) : encode (.matchOptionalRecord id fields subject present absent) =
    "[\"match_optional_record\"," ++ toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++
      encodeExpr subject ++ "," ++ encode present ++ "," ++ encode absent ++ "]" := rfl
theorem encode_matchEnumResult_bytes (id : Nat) (tags : List Nat) (subject : ScalarExpr) (ok err : Tree) :
    encode (.matchEnumResult id tags subject ok err) = "[\"match_enum_result\"," ++ toString id ++
      ",[" ++ String.intercalate "," (tags.map toString) ++ "]," ++ encodeExpr subject ++
      "," ++ encode ok ++ "," ++ encode err ++ "]" := rfl
theorem encode_bind_bytes (ty : Scalar) (value body : Tree) : encode (.bind ty value body) = "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encode body ++ "]" := rfl
theorem encode_branch_bytes (condition : Condition) (yes no : Tree) : encode (.branch condition yes no) = "[\"branch\"," ++ encodeCondition condition ++ "," ++ encode yes ++ "," ++ encode no ++ "]" := rfl
theorem encode_call_bytes (callee : String) (arguments : List ScalarExpr) : encode (.call callee arguments) = "[\"call\",\"" ++ callee ++ "\",[" ++ String.intercalate "," (arguments.map encodeExpr) ++ "]]" := rfl
theorem encode_format_bytes (template : List Nat) (arguments : List ScalarExpr) :
    encode (.format template arguments) = "[\"format\",[" ++ String.intercalate "," (template.map toString) ++ "],[" ++
      String.intercalate "," (arguments.map encodeExpr) ++ "]]" := rfl
theorem encode_parseOr_bytes (signed : Bool) (text fallback : ScalarExpr) :
    encode (.parseOr signed text fallback) = "[\"parse_or\"," ++ (if signed then "true" else "false") ++ "," ++
      encodeExpr text ++ "," ++ encodeExpr fallback ++ "]" := rfl
theorem encode_vectorList_bytes (element : VectorElement) (values : List ScalarExpr) :
    encode (.vectorList element values) = "[\"vector_list\"," ++ encodeVectorElement element ++ ",[" ++
      String.intercalate "," (values.map encodeExpr) ++ "]]" := rfl
theorem encode_vectorRepeat_bytes (element : VectorElement) (value count : ScalarExpr) :
    encode (.vectorRepeat element value count) = "[\"vector_repeat\"," ++ encodeVectorElement element ++ "," ++
      encodeExpr value ++ "," ++ encodeExpr count ++ "]" := rfl
theorem encode_loop_bytes (result : Scalar) (states : List Scalar)
    (initial : List ScalarExpr) (body : LoopStep) :
    encode (.loop result states initial body) = "[\"loop\"," ++ encodeScalar result ++ ",[" ++
      String.intercalate "," (states.map encodeScalar) ++ "],[" ++
      String.intercalate "," (initial.map encodeExpr) ++ "]," ++ encodeStep body ++ "]" := rfl

theorem encodeStep_cont_bytes (values : List ScalarExpr) :
    encodeStep (.cont values) = "[\"continue\",[" ++ String.intercalate "," (values.map encodeExpr) ++ "]]" := rfl
theorem encodeStep_done_bytes (value : ScalarExpr) :
    encodeStep (.done value) = "[\"done\"," ++ encodeExpr value ++ "]" := rfl
theorem encodeStep_branch_bytes (condition : Condition) (yes no : LoopStep) :
    encodeStep (.branch condition yes no) = "[\"branch\"," ++ encodeCondition condition ++ "," ++ encodeStep yes ++ "," ++ encodeStep no ++ "]" := rfl
theorem encodeStep_matchOptionalRecord_bytes (id : Nat) (fields : List OptionalField)
    (subject : ScalarExpr) (present absent : LoopStep) :
    encodeStep (.matchOptionalRecord id fields subject present absent) =
      "[\"match_optional_record\"," ++ toString id ++ "," ++ encodeOptionalRecordFields fields ++ "," ++
      encodeExpr subject ++ "," ++ encodeStep present ++ "," ++ encodeStep absent ++ "]" := rfl
theorem encodeStep_bind_bytes (ty : Scalar) (value : Tree) (body : LoopStep) :
    encodeStep (.bind ty value body) = "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encodeStep body ++ "]" := rfl

theorem encode_wordArrayGet_bytes (values : List ScalarExpr) (index : ScalarExpr) :
    encode (.wordArrayGet values index) = "[\"word_array_get\",[" ++
      String.intercalate "," (values.map encodeExpr) ++ "]," ++ encodeExpr index ++ "]" := rfl

#print axioms encode_wordArrayGet_bytes

theorem encode_vectorIndex_bytes (element : VectorElement) (vector index : ScalarExpr) :
    encode (.vectorIndex element vector index) = "[\"vector_index\"," ++ encodeVectorElement element ++
      "," ++ encodeExpr vector ++ "," ++ encodeExpr index ++ "]" := rfl

theorem encode_vectorRemoveFront_bytes (element : VectorElement) (productId : Nat) (vector : ScalarExpr) :
    encode (.vectorRemoveFront element productId vector) =
      "[\"vector_remove_front\"," ++ encodeVectorElement element ++ "," ++ toString productId ++
        "," ++ encodeExpr vector ++ "]" := rfl

#print axioms encode_vectorRemoveFront_bytes

theorem encode_vectorAppend_bytes (element : VectorElement) (vector value : ScalarExpr) :
    encode (.vectorAppend element vector value) = "[\"vector_append\"," ++ encodeVectorElement element ++
      "," ++ encodeExpr vector ++ "," ++ encodeExpr value ++ "]" := rfl

theorem encode_replace_bytes (needle : String) (n : needle.toByteArray.size ≤ Aeneas.Std.U32.max)
    (value : String) (v : value.toByteArray.size ≤ Aeneas.Std.U32.max) (operand : ScalarExpr) :
    encode (.text (.replace needle n value v) operand) =
      "[\"str_replace\"," ++ encodeExpr (.strLiteral needle n) ++ "," ++
        encodeExpr (.strLiteral value v) ++ "," ++ encodeExpr operand ++ "]" := rfl

theorem encode_text_bytes (op : TextOp) (operand : ScalarExpr) :
    encode (.text op operand) = op.prefix ++ encodeExpr operand ++ "]" := rfl

theorem encode_stringEdit_bytes (op : StringEdit) (target operand : ScalarExpr) :
    encode (.stringEdit op target operand) =
      "[\"string_edit\"," ++ op.tag ++ "," ++ encodeExpr target ++ "," ++ encodeExpr operand ++ "]" := rfl

theorem encodeCondition_atom_bytes (e : ScalarExpr) : encodeCondition (.atom e) = encodeExpr e := rfl
theorem encodeCondition_less_bytes (a b : ScalarExpr) : encodeCondition (.less a b) = "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeCondition_greater_bytes (a b : ScalarExpr) : encodeCondition (.greater a b) = "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

#print axioms utf8DecimalBody_join
#print axioms encodeStrLiteral_body
#print axioms encode_loop_bytes
#print axioms encodeStep_cont_bytes
#print axioms encodeStep_done_bytes
#print axioms encodeStep_branch_bytes
#print axioms encodeStep_bind_bytes
#print axioms encode_ret_bytes
#print axioms encode_add_bytes
#print axioms encode_sub_bytes
#print axioms encode_div_bytes
#print axioms encode_rem_bytes
#print axioms encode_mul_bytes
#print axioms encode_bind_bytes
#print axioms encode_branch_bytes
#print axioms encode_call_bytes
#print axioms encodeCondition_atom_bytes
#print axioms encodeCondition_less_bytes
#print axioms encodeCondition_greater_bytes
#print axioms encodeExpr_equal_bytes
#print axioms encodeExpr_different_bytes
#print axioms encodeExpr_less_bytes
#print axioms encodeExpr_greater_bytes
#print axioms encodeExpr_not_bytes
#print axioms encode_byteArith_bytes
#print axioms encode_longArith_bytes
#print axioms encode_format_bytes
#print axioms encode_parseOr_bytes
#print axioms encode_vectorList_bytes
#print axioms encode_vectorRepeat_bytes
#print axioms encode_stringEdit_bytes
#print axioms encodeExpr_longCmp_bytes
#print axioms encodeExpr_narrowLong_bytes
#print axioms encodeExpr_field_bytes
#print axioms encodeExpr_record_bytes
#print axioms encodeExpr_none_bytes
#print axioms encodeExpr_some_bytes
#print axioms encode_matchOption_bytes
#print axioms encodeExpr_word_bytes
#print axioms encodeExpr_checked_bytes
#print axioms encodeExpr_wrap_bytes
#print axioms encodeExpr_complement_bytes
#print axioms encodeExpr_resultOk_bytes
#print axioms encodeExpr_resultErr_bytes
#print axioms encode_matchResult_bytes
end AeneasScalar

/- Change only the term representation of string literals. The conversion
checks definitional equality, so the original String proposition, including its
include_str target, remains the proposition checked by the kernel. -/
namespace AeneasByteProof
open Lean Meta Elab Tactic
private def literalChars (rhsOnly : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  let large ← IO.mkRef false
  -- Before the encoder rewrites, expand only the included bytes. Changing
  -- strings on the left (in particular, paths and hashes in source headers)
  -- can prevent the checked header lemma from matching syntactically.
  -- The final pass still converts all remaining string literals.
  let original ← goal.getType
  if rhsOnly && !original.isAppOfArity ``Eq 3 then
    throwError "expected a string equality"
  let subject := if rhsOnly then original.appArg! else original
  let normalized ← transform subject (pre := fun expression => do
    -- A prior prepare step may already have converted the document.
    -- Its character list is the desired representation. Do not walk
    -- those thousands of constructors again when finishing the proof.
    if expression.isAppOfArity ``String.ofList 1 then return .done expression
    match expression with
    | .lit (.strVal text) =>
      if text.utf8ByteSize > 4096 then large.set true
      let chars ← mkListLit (mkConst ``Char) (text.toList.map toExpr)
      return .done (mkApp (mkConst ``String.ofList) chars)
    | _ => return .continue)
  let normalized := if rhsOnly then mkApp original.appFn! normalized else normalized
  if !(← large.get) then
    replaceMainGoal [← goal.change normalized]
    return
  -- Definitional equality in the elaborator visits deeply nested List.cons
  -- terms recursively. For large, fully determined targets, ask the kernel
  -- to check the same conversion directly. The final declaration still
  -- proves the original include_str proposition.
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar || normalized.hasMVar then
    throwError "expected fully determined literal conversion"
  match Kernel.isDefEq (← getEnv) (← getLCtx) target normalized with
  | .ok true => replaceMainGoal [← goal.replaceTargetDefEq normalized]
  | .ok false => throwError "mismatched literal conversion"
  | .error ex => throwKernelException ex
private def finishString : TacticM Unit := do
  literalChars false
  evalTactic (← `(tactic| apply String.toList_inj.mp))
  -- Right-associate the chunks so the kernel doesn't reduce the growing prefix
  -- again at every append when checking the final list equality.
  evalTactic (← `(tactic| simp only [List.append_assoc, String.toList_append, String.toList_intercalate,
    String.toList_ofList, List.map, Bool.false_eq_true, ite_false, ite_true]))
  for goal in ← getGoals do
    goal.withContext do goal.refl
  setGoals []
elab "byte_string_prepare" : tactic => literalChars true
elab "byte_string_finish" : tactic => finishString
elab "byte_node" rule:ident "[" children:ident,* "]" : tactic => do
  evalTactic (← `(tactic| conv_lhs => rw [$rule:ident]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| conv_lhs => try simp only [List.map, AeneasScalar.encodeScalar, $[$children:ident],*]))
  unless (← getGoals).isEmpty do finishString

-- Keep the encoder's literal arguments in the syntactic form used by
-- generated byte lemmas until those lemmas have been applied.
example : ("key" ++ "hash") = "keyhash" := by
  byte_string_prepare
  conv_lhs => guard_target =ₛ ("key" ++ "hash")
  byte_string_finish
end AeneasByteProof
