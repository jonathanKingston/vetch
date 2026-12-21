import Std

/- A handwritten specification, not generated Aeneas code. -/
def transition (phase event : Nat) : Nat :=
  if phase == 0 && event == 0 then 1
  else if phase == 1 && event == 1 then 2
  else if (phase == 0 || phase == 1) && event == 2 then 3
  else phase

theorem poll_waits : transition 0 0 = 1 ∧ transition 1 0 = 1 := by decide
theorem cancel_unfinished : transition 0 2 = 3 ∧ transition 1 2 = 3 := by decide
theorem terminal_absorbing (event : Nat) :
    transition 2 event = 2 ∧ transition 3 event = 3 := by
  simp [transition]

theorem waiting_completion_iff_ready (event : Nat) :
    transition 1 event = 2 ↔ event = 1 := by
  by_cases h : event = 1
  · simp [transition, h]
  · by_cases hc : event = 2 <;> simp [transition, h, hc]

def replay (phase : Nat) (events : List Nat) : Nat :=
  events.foldl transition phase

theorem cancelled_stays_cancelled (events : List Nat) :
    replay 3 events = 3 := by
  induction events with
  | nil => rfl
  | cons first rest ih =>
    change replay (transition 3 first) rest = 3
    rw [(terminal_absorbing first).2, ih]

#print axioms terminal_absorbing
#print axioms waiting_completion_iff_ready
#print axioms cancelled_stays_cancelled

def main : IO Unit :=
  for phase in [0:256] do
    IO.println (String.intercalate "," ((List.range 256).map (fun event => toString (transition phase event))))
