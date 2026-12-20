import AeneasCalls
import Lean

/- Proof construction only: simplification followed by definitional equality on
remaining goals. Every constructed term is checked by Lean's kernel. -/
open Lean Elab Tactic Meta
namespace AeneasPredicate
-- Pure conditional identities used by source certificates after Aeneas folds
-- conditional assertions into formulas. They add no compiler trust assumption.
theorem or_branch {α : Sort u} (p q : Prop) [Decidable p] [Decidable q] (yes no : α) :
    (if p ∨ q then yes else no) = (if p then yes else if q then yes else no) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem and_branch {α : Sort u} (p q : Prop) [Decidable p] [Decidable q] (yes no : α) :
    (if p ∧ q then yes else no) = (if p then (if q then yes else no) else no) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem bool_false_branch {α : Sort u} (b : Bool) (yes no : α) :
    (if b = false then yes else no) = (if b = true then no else yes) := by
  cases b <;> rfl
#print axioms or_branch
#print axioms and_branch
#print axioms bool_false_branch
end AeneasPredicate

elab "scalar_finish" "[" decls:ident,* "]" : tactic => do
  evalTactic (← `(tactic| simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch]))
  for goal in ← getGoals do
    goal.withContext do
      try goal.refl
      catch _ =>
        let remaining ← goal.apply (mkConst ``Iff.rfl)
        unless remaining.isEmpty do throwError "unresolved scalar equivalence"
  setGoals []

/- Source matches on an option returned by a call are split only after both
sides bind the same source computation. Each case is closed by the same
simplification; proof construction only, every resulting term is kernel checked. -/
elab "scalar_option_finish" "[" decls:ident,* "]" : tactic => do
  evalTactic (← `(tactic| simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch]))
  evalTactic (← `(tactic| all_goals repeat (
    refine congrArg (Aeneas.Std.bind _) (funext fun optionValue => ?_)
    cases optionValue using Option.casesOn <;>
      try simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch])))
  for goal in ← getGoals do
    goal.withContext do
      try goal.refl
      catch _ =>
        let remaining ← goal.apply (mkConst ``Iff.rfl)
        unless remaining.isEmpty do throwError "unresolved scalar option equivalence"
  setGoals []

/- Source matches on a result returned by a call, split the same way: each
shared source bind whose value is a `Result` is split into `Ok` and `Err`;
other binds are passed through. Proof construction only; the kernel checks
every resulting term. -/
elab "scalar_result_finish" "[" decls:ident,* "]" : tactic => do
  evalTactic (← `(tactic| simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch]))
  evalTactic (← `(tactic| all_goals repeat (
    refine congrArg (Aeneas.Std.bind _) (funext fun resultValue => ?_)
    first
      | (cases resultValue using Aeneas.Std.core.result.Result.casesOn <;>
          try simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch])
      | try simp [$[$decls:ident],*, AeneasPredicate.or_branch, AeneasPredicate.and_branch, AeneasPredicate.bool_false_branch])))
  for goal in ← getGoals do
    goal.withContext do
      try goal.refl
      catch _ =>
        let remaining ← goal.apply (mkConst ``Iff.rfl)
        unless remaining.isEmpty do throwError "unresolved scalar result equivalence"
  setGoals []

/- Discover auxiliary names from the elaborated declaration rather than baking
compiler-generated spellings into certificates. Delta expansion changes only
by definitional equality; the kernel checks the resulting proof term. -/
elab "scalar_expand_matchers" root:ident : tactic => do
  let rootName ← realizeGlobalConstNoOverloadWithInfo root
  let info ← getConstInfo rootName
  let some value := info.value? | throwError "expected scalar definition"
  let mut matchers := #[]
  for declName in value.getUsedConstants do
    if (← getMatcherInfo? declName).isSome then matchers := matchers.push declName
  if matchers.isEmpty then throwError "no scalar matchers found"
  deltaTarget #[rootName]
  deltaTarget matchers

/- A bounded proof-construction attempt, not a source admission rule. Unclosed
focused goals restore the complete tactic state before the original fallback.
Runtime, interrupt and internal exceptions must never become fallback evidence. -/
namespace AeneasScalarProof
def tryFocused (focused : TacticM Unit) : TacticM Bool := do
  try
    focused
    return (← getGoals).isEmpty
  catch error =>
    if error.isRuntime || error.isInterrupt then throw error
    match error with
    | .internal .. => throw error
    | _ => return false
end AeneasScalarProof

elab "scalar_return_finish" "[" program:ident "]" "[" decls:ident,* "]" : tactic => do
  let saved ← Tactic.saveState
  let closed ← AeneasScalarProof.tryFocused do
    evalTactic (← `(tactic| simp only [$program:ident, AeneasScalar.evalCalls,
      AeneasScalar.evalExpr, Aeneas.Std.pure_tc_eq, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok,
      List.getElem?_cons_succ, List.getElem?_cons_zero]))
  unless closed do
    saved.restore (restoreInfo := true)
    evalTactic (← `(tactic| scalar_finish [$[$decls:ident],*]))

/- Successful tagged-aggregate decoding fixes both the target shape and the
source constructor. This is proof construction only; every resulting case and
equality substitution is checked by the kernel. No target value is assumed to
be well-formed, and an unsound decoder cannot close these goals. -/
elab "scalar_decoder_sound" value:ident decoded:ident decoder:ident : tactic => do
  evalTactic (← `(tactic| cases $value:ident <;> simp_all [$decoder:ident]))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| all_goals split at $decoded:ident <;> simp_all))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| all_goals cases $decoded:ident <;> rfl))

/-- Invert an aggregate decoder with partial, checked field decoders. The
number of splits is bounded by the generated shape, and field soundness
lemmas reconstruct the original input without assuming it was well formed. -/
elab "scalar_composite_decoder_sound" value:ident decoded:ident decoder:ident budget:num
    "[" rules:ident,* "]" : tactic => do
  evalTactic (← `(tactic| cases $value:ident <;> simp_all [$decoder:ident]))
  for _ in [:budget.getNat] do
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| all_goals try (split at $decoded:ident <;> simp_all)))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| all_goals grind only [$[$rules:ident],*]))
