import Model.Funs
open Aeneas Aeneas.Std

namespace FirstPoll

/-- Clearing the first flag store leaves the child pending on its second poll. -/
theorem unmarked (x : U32) :
    observe.observe x true true = .ok (.Twice .Pending .Pending) := by rfl

theorem never_ready (x y : U32) :
    observe.observe x true true ≠ .ok (.Twice .Pending (.Ready y)) := by
  rw [unmarked]
  intro h
  cases Result.ok_injective h

#print axioms unmarked
#print axioms never_ready
end FirstPoll
