import DecimalStep

open Aeneas Aeneas.Std DecimalStepSource

private theorem decimal_loop (x : U32) :
    decimal_step_loop x 0#u32 ⦃ s => s.1.val = x.val % 10 ∧ s.2.val = x.val / 10 ⦄ := by
  unfold decimal_step_loop
  apply loop.spec_decr_nat (fun s => s.1.val)
    (fun s => s.1.val + 10 * s.2.val = x.val) _ _ _ ?_ (by simp)
  rintro ⟨n, q⟩ inv
  change n.val + 10 * q.val = x.val at inv
  simp only [decimal_step_loop.body]
  split
  · repeat' split
    all_goals
      step with U32.sub_spec
      step with U32.add_spec
      scalar_tac
  · simp [WP.spec_ok]; scalar_tac

theorem decimal_step_spec (x : U32) :
    decimal_step x ⦃ d => d.rest.val = x.val / 10 ∧ d.ascii.val = 48 + x.val % 10 ⦄ := by
  unfold decimal_step
  step with decimal_loop
  step with U32.add_spec
  scalar_tac

#print axioms decimal_step_spec
