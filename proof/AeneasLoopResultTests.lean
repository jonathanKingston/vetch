import AeneasLoopResult
import AeneasScalar
import LoopProofSource

/- Handwritten proof adapters against freshly extracted source, not compiler
output. This exercises the actual functional-IR Value return representation. -/
set_option Aeneas.customDoElab false
namespace AeneasLoopResultTests
open Aeneas Aeneas.Std AeneasScalar

def decodeU32 : Value → Option U32
  | .uint value => some value
  | _ => none

theorem codec_roundtrip (value : U32) : decodeU32 (.uint value) = some value := rfl

theorem codec_sound (value : Value) (source : U32)
    (decoded : decodeU32 value = some source) : Value.uint source = value := by
  cases value with
  | uint number =>
    simp only [decodeU32, Option.some.injEq] at decoded
    cases decoded
    rfl
  | unit _ => cases decoded
  | byte _ => cases decoded
  | boolean _ => cases decoded
  | record _ _ => cases decoded
  | usize _ => cases decoded
  | bytes _ => cases decoded
  | str _ => cases decoded
  | string _ => cases decoded
  | vector _ _ => cases decoded
  | enumeration _ _ => cases decoded
  | optionalU32 _ => cases decoded
  | optionalRecord _ _ => cases decoded
  | enumResult _ _ => cases decoded
  | optNone => cases decoded
  | optSome _ => cases decoded
  | signed _ => cases decoded
  | floatBits _ => cases decoded
  | resOk _ | resErr _ => cases decoded
  | long _ => cases decoded
  | textMap _ => cases decoded

def packState : U32 × U32 × U32 → List Value
  | (n, a, b) => [.uint n, .uint a, .uint b]
def encodedStep : List Value → Result (ControlFlow (List Value) Value)
  | [.uint n, .uint a, .uint b] => do
      if n > 0#u32 then
        let n1 ← n - 1#u32
        .ok (.cont [.uint n1, .uint b, .uint a])
      else .ok (.done (.uint a))
  | _ => .fail .undef

theorem encoded_step : ∀ state, encodedStep (packState state) = Aeneas.Std.bind
    ((fun (n, a, b) => LoopProof.rotate_loop.body n a b) state)
    (fun outcome => .ok (AeneasLoopResult.mapControl packState Value.uint outcome)) := by
  rintro ⟨n, a, b⟩
  by_cases h : n > 0#u32
  · simp [AeneasLoopResult.mapControl, packState, encodedStep, LoopProof.rotate_loop.body,
      h, bind_tc_eq, Aeneas.Std.bind_assoc]
  · simp [AeneasLoopResult.mapControl, packState, encodedStep, LoopProof.rotate_loop.body, h]

theorem encoded_source (n a b : U32) :
    loop encodedStep [.uint n, .uint a, .uint b] =
      AeneasLoopResult.mapResult Value.uint (LoopProof.rotate n a b) := by
  simpa only [packState, LoopProof.rotate, LoopProof.rotate_loop] using
    AeneasLoopResult.state_result_encoding packState Value.uint decodeU32
      codec_roundtrip codec_sound (fun (n, a, b) => LoopProof.rotate_loop.body n a b)
      encodedStep encoded_step (n, a, b)

#print axioms codec_roundtrip
#print axioms codec_sound
#print axioms encoded_step
#print axioms encoded_source
end AeneasLoopResultTests
