import Explicit

open Aeneas Aeneas.Std

namespace explicit

theorem completed_absorbs (event : U8) :
    step 2#u8 event = .ok 2#u8 := by
  have h20 : (2#u8 : U8) ≠ 0#u8 := by decide
  have h21 : (2#u8 : U8) ≠ 1#u8 := by decide
  simp [step, h20, h21]

theorem cancelled_absorbs (event : U8) :
    step 3#u8 event = .ok 3#u8 := by
  have h30 : (3#u8 : U8) ≠ 0#u8 := by decide
  have h31 : (3#u8 : U8) ≠ 1#u8 := by decide
  simp [step, h30, h31]

theorem waiting_completes_iff_ready (event : U8) :
    step 1#u8 event = .ok 2#u8 ↔ event = 1#u8 := by
  have h10 : (1#u8 : U8) ≠ 0#u8 := by decide
  have h12 : (1#u8 : U8) ≠ 2#u8 := by decide
  have h32 : (3#u8 : U8) ≠ 2#u8 := by decide
  by_cases ready : event = 1#u8
  · simp [step, h10, ready]
  · by_cases cancel : event = 2#u8 <;> simp [step, h10, h12, h32, ready, cancel]

end explicit

#print axioms explicit.completed_absorbs
#print axioms explicit.cancelled_absorbs
#print axioms explicit.waiting_completes_iff_ready
