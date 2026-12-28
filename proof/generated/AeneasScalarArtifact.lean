import Counter
import AeneasScalarTactics
import AeneasEncoding
import AeneasScalarMatcher
set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std AeneasScalar
namespace AeneasScalarArtifact
def program : Tree := (.branch (.atom (.param 1)) (.branch (.less (.param 0) (.literal ⟨10, by decide⟩)) (.add (.param 0) (.literal ⟨1, by decide⟩)) (.ret (.param 0))) (.branch (.greater (.param 0) (.literal ⟨0, by decide⟩)) (.sub (.param 0) (.literal ⟨1, by decide⟩)) (.ret (.param 0))))
theorem source_eq (p0 : U32) (p1 : Bool) :
  eval program [Value.uint p0,Value.boolean p1] =
    (do return Value.uint (← _root_.CounterModel.update_count p0 p1)) := by
  scalar_finish [program, eval, evalWith, evalExpr, castValue, narrowLongValue, AeneasScalar.WordOp.apply, evalWrapping, evalShift, AeneasScalar.ShiftOp.apply, AeneasScalar.LongCmp.apply, AeneasScalar.LongOp.apply, equalValues, evalCondition, massert, bne, Bool.beq_eq_decide_eq, _root_.CounterModel.update_count, pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq, AeneasScalar.u32_cases, AeneasScalar.u8_cases]
#print axioms source_eq
theorem json_matches : document "CounterModel.update_count" [.u32,.bool] .u32 program = include_str "../../dist/counter-aeneas.json" := by
  byte_string_prepare
  (conv_lhs => simp only [document, program, List.map, encodeScalar, encode_branch_bytes,
    encode_bind_bytes, encode_ret_bytes, encode_add_bytes, encode_sub_bytes, encode_div_bytes, encode_rem_bytes, encode_mul_bytes,
    encodeCondition_atom_bytes, encodeCondition_less_bytes, encodeCondition_greater_bytes,
    encodeExpr_equal_bytes, encodeExpr_different_bytes, encodeExpr_less_bytes,
    encodeExpr_greater_bytes, encodeExpr_not_bytes])
  byte_string_finish
#print axioms json_matches
end AeneasScalarArtifact
