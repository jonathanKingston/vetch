def Both (A B : Nat → Prop) (x : Nat) : Prop := A x ∧ B x

theorem swapIntersection (A B : Nat → Prop) (x : Nat)
    (inside : Both A B x) : Both B A x := by
  trace_state
  rcases inside with ⟨insideA, insideB⟩
  trace_state
  constructor
  trace_state
  · exact insideB
  trace_state
  · exact insideA
  trace_state
