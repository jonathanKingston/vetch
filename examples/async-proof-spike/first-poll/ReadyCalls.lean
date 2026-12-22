-- Appended to Shared.lean by check.py so the parser and public calls check in one invocation.
open Aeneas Aeneas.Std JsCore
namespace FirstPoll

/-- A fresh poll on the exact shared module. Event zero from phase zero
    returns phase two (Ready), requests no wake and yields the same word. -/
theorem polls (x : U32) :
    String.ofList characters = javascript ∧
    parseProgramChars [(path, characters)] = some program ∧
    (∃ h, callExport 200 program path (entry ++ "_step") [.num 0, .num 0] = .ok (.num 2, h)) ∧
    (∃ h, callExport 200 program path (entry ++ "_wake") [.num 0, .num 0] = .ok (.bool false, h)) ∧
    ∃ y : U32, ∃ fuel h, y.val = (x.val + 1) % 4294967296 ∧
      run x tagOffset .start original.ops = some (.done x y) ∧
      run x tagOffset .start derived.ops = some (.done x y) ∧
      observe.observe x = .ok (.Ready y) ∧ callExport fuel program path
      entry [.num x.val] = .ok (.num y.val, h) := by
  obtain ⟨f, h, res⟩ := shared_result x
  obtain ⟨eq, done, observer⟩ := reduce_poll x
  exact ⟨exact_file, parses, ⟨_, rfl⟩, ⟨_, rfl⟩, Verification.nextWord x, f, h,
    Verification.nextWord_value x, eq.trans done, done, observer, res⟩

#print axioms polls
end FirstPoll
