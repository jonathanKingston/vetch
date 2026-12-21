import Model.Funs
open Aeneas Aeneas.Std
namespace Changed

def previous (x : U32) : U32 := U32.wrapping_sub x 1#u32

theorem subtracts (x : U32) :
    observe.subject.drive x = .ok (.Ready (previous x)) := by
  exact bind_ok (previous x) (fun y => Result.ok (observe.core.task.poll.Poll.Ready y))

theorem at_zero : observe.observe 0#u32 = .ok (.Ready 4294967295#u32) := by
  exact subtracts 0#u32

theorem differs : observe.observe 0#u32 ≠ .ok (.Ready 1#u32) := by
  rw [at_zero]
  intro h
  have stored := Result.ok_injective h
  injection stored with h'
  exact (by decide : (4294967295#u32 : U32) ≠ 1#u32) h'

#print axioms Changed.subtracts
#print axioms Changed.at_zero
#print axioms Changed.differs
end Changed
