theorem zeroAddByInduction (n : Nat) : 0 + n = n := by
  trace_state
  induction n with
  | zero =>
    trace_state
    rfl
  | succ n ih =>
    trace_state
    rw [Nat.add_succ, ih]
    trace_state
