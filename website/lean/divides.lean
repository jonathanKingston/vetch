import Lean

theorem threeDividesSixTimes (n : Nat) : 3 ∣ 6 * n := by
  trace_state
  refine ⟨2 * n, ?_⟩
  trace_state
  omega
  trace_state
