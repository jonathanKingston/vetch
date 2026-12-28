import Model.Funs
open Aeneas Aeneas.Std

namespace Verification

/-- Reference function calculated using natural numbers, reduced modulo 2^32. -/
def nextWord (x : U32) : U32 :=
  ⟨⟨⟨(x.val + 1) % 4294967296, Nat.mod_lt _ (by decide)⟩⟩⟩

theorem nextWord_value (x : U32) :
    (nextWord x).val = (x.val + 1) % 4294967296 := by rfl

/-- A literal expressed without notation from the symbolic backend. -/
def oneWord : U32 := ⟨⟨⟨1, by decide⟩⟩⟩

theorem wrapping_add_one (x : U32) :
    U32.wrapping_add x oneWord = nextWord x := by rfl

theorem driver_correct (x : U32) :
    observe.subject.drive x = .ok (.Ready (nextWord x)) := by
  exact bind_ok (nextWord x) (fun y => Result.ok (observe.core.task.poll.Poll.Ready y))

theorem observer_correct (x : U32) :
    observe.observe x = .ok (.Ready (nextWord x)) := by
  exact driver_correct x

theorem first_poll (x : U32) :
    ∃ y : U32, y.val = (x.val + 1) % 4294967296 ∧
      observe.subject.drive x = .ok (.Ready y) ∧
      observe.observe x = .ok (.Ready y) :=
  ⟨nextWord x, nextWord_value x, driver_correct x, observer_correct x⟩

theorem max_wraps :
    observe.observe 4294967295#u32 = .ok (.Ready 0#u32) := by
  exact observer_correct _

#print axioms Verification.nextWord
#print axioms Verification.nextWord_value
#print axioms Verification.wrapping_add_one
#print axioms observe.subject.drive
#print axioms observe.observe
#print axioms Verification.driver_correct
#print axioms Verification.observer_correct
#print axioms Verification.first_poll
#print axioms Verification.max_wraps
end Verification
