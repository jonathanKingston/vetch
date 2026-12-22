-- Appended to Shared.lean by check.py so the parser and public calls check in one invocation.
open Aeneas Aeneas.Std JsCore
namespace FirstPoll

/-- Check both public controls for a single poll (0) or cancellation (2). -/
def edge (phase event next : Nat) : Prop :=
  (∃ h, callExport 200 program path (entry ++ "_step") [.num phase, .num event] =
          .ok (.num next, h)) ∧
  (∃ h, callExport 200 program path (entry ++ "_wake") [.num phase, .num event] =
          .ok (.bool false, h))

theorem controls :
    edge 0 0 1 ∧ edge 1 0 2 ∧ edge 0 2 3 ∧ edge 1 2 3 ∧ edge 2 2 2 ∧ edge 3 0 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Only the completed trace consumes the value. A cancelled task stays closed. -/
def agrees (x : U32) : observe.subject.Trace → Prop
  | .Before => edge 0 2 3 ∧ edge 3 0 3
  | .Once .Pending => edge 0 0 1 ∧ edge 1 2 3 ∧ edge 3 0 3
  | .Twice .Pending (.Ready y) =>
    edge 0 0 1 ∧ edge 1 0 2 ∧ edge 2 2 2 ∧
    y.val = (x.val + 1) % 4294967296 ∧
    ∃ fuel h, callExport fuel program path entry [.num x.val] = .ok (.num y.val, h)
  | _ => False

theorem polls (x : U32) (start resume : Bool) :
    let stop := choose start resume
    let trace := Verification.expected x start resume
    String.ofList characters = javascript ∧
    parseProgramChars [(path, characters)] = some program ∧
    Control.replay originalProgram start resume =
      some (Control.visible stop, (original stop).ops.flatMap Block.lines) ∧
    Control.replay derivedProgram start resume =
      some (Control.visible stop, (derived stop).ops.flatMap Block.lines) ∧
    run x start resume (original stop).ops = some (.done stop.tag x trace) ∧
    run x start resume (derived stop).ops = some (.done stop.tag x trace) ∧
    observe.observe x start resume = .ok trace ∧ agrees x trace := by
  obtain ⟨rawPath, modelPath, raw, model, observer⟩ := reduce_poll x start resume
  obtain ⟨wait, complete, fresh, pending, done, closed⟩ := controls
  refine ⟨exact_file, parses, rawPath, modelPath, raw, model, observer, ?_⟩
  cases start with
  | false => exact ⟨fresh, closed⟩
  | true => cases resume with
    | false => exact ⟨wait, pending, closed⟩
    | true => exact ⟨wait, complete, done, rfl, shared_result x⟩

#print axioms reject_edits
#print axioms controls
#print axioms polls
end FirstPoll
