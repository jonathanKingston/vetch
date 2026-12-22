import unit
import Cycle

/- The functional semantics of a silent control edge. No bound on the
   number of iterations is used. The pinned extractor requires a syntactic
   exit, so prove it unreachable on the actual generated definitions. -/
set_option Aeneas.customDoElab false
namespace SilentCycle
open Aeneas Aeneas.Std Lean.Order Lean.Order.PartialOrder

unseal Aeneas.Std.Result in
private theorem bottom {R : Type} (value : Result R) : Result.div ⊑ value := by
  change (Aeneas.Data.Coinductive.ITree.div (E := RustEffect) (R := R)) ⊑ value
  rw [← Aeneas.Data.Coinductive.ITree.div_is_bot]
  exact bot_le value

theorem silent {S R : Type} (body : S → Result (ControlFlow S R))
    (inv : S → Prop)
    (step : ∀ i, inv i → ∃ j, inv j ∧ body i = .ok (.cont j))
    (i : S) (h : inv i) : loop body i = .div := by
  apply rel_antisymm _ (bottom _)
  have closed : admissible (fun f : S → Result R =>
      ∀ k : Subtype inv, f k.val ⊑ .div) := by
    apply admissible_pi
    intro k
    apply admissible_apply (fun _ v => v ⊑ Result.div) k.val
    intro c hc h
    exact csup_le hc h
  have bounded : ∀ k : Subtype inv, loop body k.val ⊑ Result.div := by
    apply loop.fixpoint_induct body _ closed
    intro approx ih k
    obtain ⟨j, hj, eq⟩ := step k.val k.property
    dsimp only
    rw [eq, Aeneas.Std.bind_ok]
    exact ih ⟨j, hj⟩
  exact bounded ⟨i, h⟩

theorem noExit : AuditSource.endless_loop 0#u32 = .div := by
  apply silent AuditSource.endless_loop.body (fun i => i = 0#u32 ∨ i = 1#u32)
  · intro i h
    rcases h with rfl | rfl
    · exact ⟨1#u32, Or.inr rfl, by rfl⟩
    · exact ⟨0#u32, Or.inl rfl, by rfl⟩
  · exact Or.inl rfl

theorem original : AuditSource.endless = .div := by
  rw [AuditSource.endless.eq_def, noExit]
  exact Aeneas.Std.bind_div _

#print axioms silent
#print axioms noExit
#print axioms original

open AeneasScalar AeneasCallsArtifact

theorem callee : calls "AuditSource.endless" [] = .div := by
  rw [callee_eq7, original]
  exact Aeneas.Std.bind_div _

theorem translated : evalCalls calls [] [] program7 = .div := by
  rw [source_eq7, original]
  exact Aeneas.Std.bind_div _

#print axioms callee
#print axioms translated
end SilentCycle
