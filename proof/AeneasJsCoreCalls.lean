import AeneasJsCoreSound
import AeneasCalls
import AeneasJsCoreRead

/-!
# Multi-function Aeneas units

Units with more than one function state their `source_eq` theorems with
`AeneasScalar.evalCalls`, which resolves calls to the source functions. On a
tree that `toTree` reads there are no calls, so `evalCalls` agrees with
`evalWith` for every resolver, and the generic export theorems apply unchanged.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedTactic false

namespace AeneasJsCoreCalls
open Aeneas Aeneas.Std AeneasScalar AeneasJsCoreScalar

theorem evalCalls_eq (calls : CallResolver) (P : List Value) :
    ∀ (t : Tree) (t' : JsCore.Scalar.Tree) (L : List Value), toTree t = some t' →
      evalCalls calls P L t = evalWith P L t
  | .ret _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .add _ _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .sub _ _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .branch c yes no, t', L, h => by
    cases hc : toCond c <;> cases hy : toTree yes <;> cases hn : toTree no <;>
      simp [toTree, hc, hy, hn] at h
    rename_i _ y' n'
    simp only [evalCalls, evalWith, evalCalls_eq calls P yes y' L hy, evalCalls_eq calls P no n' L hn]
    rfl
  | .bind ty value body, t', L, h => by
    cases ty <;> try (simp [toTree] at h; done)
    cases value <;> try (simp [toTree] at h; done)
    all_goals
      rename_i a b
      cases ha : toExpr a <;> cases hb : toExpr b <;> cases hbody : toTree body <;>
        simp [toTree, ha, hb, hbody] at h
      rename_i _ _ body'
      simp only [evalCalls, evalWith]
      congr 1
      funext y
      exact evalCalls_eq calls P body body' (L ++ [y]) hbody
  | .panic, _, _, _ => by simp only [evalCalls, evalWith]
  | .matchEnum .., _, _, h => by simp [toTree] at h
  | .matchEnumResult .., _, _, h => by simp [toTree] at h
  | .matchOptionalU32 .., _, _, h => by simp [toTree] at h
  | .matchOptionalRecord .., _, _, h => by simp [toTree] at h
  | .assertFail, _, _, h => by simp [toTree] at h
  | .call .., _, _, h => by simp [toTree] at h
  | .byteSliceGet .., _, _, h => by simp [toTree] at h
  | .wordArrayGet .., _, _, h => by simp [toTree] at h
  | .vectorIndex .., _, _, h => by simp [toTree] at h
  | .signedRem .., _, _, h => by simp [toTree] at h
  | .trySignedRem .., _, _, h => by simp [toTree] at h
  | .arithmetic .., _, _, h => by simp [toTree] at h
  | .negate .., _, _, h => by simp [toTree] at h
  | .shift .., _, _, h => by simp [toTree] at h
  | .vectorRemoveFront .., _, _, h => by simp [toTree] at h
  | .vectorAppend .., _, _, h => by simp [toTree] at h
  | .text .., _, _, h => by simp [toTree] at h
  | .loop .., _, _, h => by simp [toTree] at h
  | .matchOption .., _, _, h => by simp [toTree] at h
  | .matchResult .., _, _, h => by simp [toTree] at h

/-- `AeneasJsCoreSound.export_spec_u32` for a function of a multi-function unit. -/
theorem export_spec_u32 {k : Nat} {prog : JsCore.Program} {path : String} {exported : JsCore.Name}
    {tys : List JsCore.Scalar.Ty} {target : JsCore.Scalar.Tree}
    (hc : (JsCore.Sym.symExport k prog path exported tys).map JsCore.Scalar.Tree.canon = some target.canon)
    {src : Tree} (ht : toTree src = some target) (calls : CallResolver)
    (args : List Value) (good : ∀ v ∈ args, AeneasJsCoreSound.Good v)
    (htys : args.map AeneasJsCoreSound.tyOf = tys)
    {model : Result U32} (source : evalCalls calls args [] src = (do return .uint (← model)))
    {Q : U32 → Prop} (spec : model ⦃ Q ⦄) :
    model ⦃ n => Q n ∧ ∃ fuel h, JsCore.callExport fuel prog path exported
      (args.map AeneasJsCoreSound.input) = .ok (.num n.val, h) ⦄ :=
  AeneasJsCoreSound.export_spec_u32 hc ht args good htys
    (by rw [eval, ← evalCalls_eq calls args src target [] ht]; exact source) spec

/-- `AeneasJsCoreSound.export_agrees_u32` for a function of a multi-function unit. -/
theorem export_agrees_u32 {k : Nat} {prog : JsCore.Program} {path : String} {exported : JsCore.Name}
    {tys : List JsCore.Scalar.Ty} {target : JsCore.Scalar.Tree}
    (hc : (JsCore.Sym.symExport k prog path exported tys).map JsCore.Scalar.Tree.canon = some target.canon)
    {src : Tree} (ht : toTree src = some target) (calls : CallResolver)
    (args : List Value) (good : ∀ v ∈ args, AeneasJsCoreSound.Good v)
    (htys : args.map AeneasJsCoreSound.tyOf = tys)
    {model : Result U32} (source : evalCalls calls args [] src = (do return .uint (← model))) :
    (∀ n, model = .ok n → ∃ fuel h,
      JsCore.callExport fuel prog path exported (args.map AeneasJsCoreSound.input) = .ok (.num n.val, h)) ∧
    (∀ e, model = .fail e → e ≠ .undef → ∃ fuel,
      JsCore.callExport fuel prog path exported (args.map AeneasJsCoreSound.input) = .error .thrown) :=
  AeneasJsCoreSound.export_agrees_u32 hc ht args good htys
    (by rw [eval, ← evalCalls_eq calls args src target [] ht]; exact source)

/-- `evalCalls` agrees with `evalWith` on every tree the wider reading accepts. -/
theorem evalCalls_eq_read (calls : CallResolver) (P : List Value) :
    ∀ (t : Tree) (env : List JsCore.Scalar.SExpr) (n : Nat) (t' : JsCore.Scalar.Tree) (L : List Value),
      AeneasJsCoreRead.readT env n t = some t' → evalCalls calls P L t = evalWith P L t
  | .ret _, _, _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .add _ _, _, _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .sub _ _, _, _, _, _, _ => by simp only [evalCalls, evalWith]; rfl
  | .branch c yes no, env, n, t', L, h => by
    cases hc : AeneasJsCoreRead.readC env c <;> cases hy : AeneasJsCoreRead.readT env n yes <;>
      cases hn : AeneasJsCoreRead.readT env n no <;> simp [AeneasJsCoreRead.readT, hc, hy, hn] at h
    rename_i _ y' n'
    simp only [evalCalls, evalWith, evalCalls_eq_read calls P yes env n y' L hy,
      evalCalls_eq_read calls P no env n n' L hn]
    rfl
  | .bind ty value body, env, n, t', L, h => by
    cases value
    case ret e =>
      cases he : AeneasJsCoreRead.readE env e <;> simp [AeneasJsCoreRead.readT, he] at h
      rename_i se
      simp only [evalCalls, evalWith]
      refine congrArg₂ _ (by rfl) (funext fun y => ?_)
      exact evalCalls_eq_read calls P body (env ++ [se]) n t' (L ++ [y]) h
    case add a b | sub a b =>
      cases ty <;> try (simp [AeneasJsCoreRead.readT] at h; done)
      cases ha : AeneasJsCoreRead.readE env a <;> cases hb : AeneasJsCoreRead.readE env b <;>
        cases hbody : AeneasJsCoreRead.readT (env ++ [.local n]) (n + 1) body <;>
        simp [AeneasJsCoreRead.readT, ha, hb, hbody] at h
      rename_i _ _ body'
      simp only [evalCalls, evalWith]
      refine congrArg₂ _ (by rfl) (funext fun y => ?_)
      exact evalCalls_eq_read calls P body _ _ body' (L ++ [y]) hbody
    case byteSliceGet sl i =>
      cases ty <;> try (simp [AeneasJsCoreRead.readT] at h; done)
      cases sl <;> try (simp [AeneasJsCoreRead.readT] at h; done)
      cases hi : AeneasJsCoreRead.readE env i <;>
        cases hbody : AeneasJsCoreRead.readT (env ++ [.local n]) (n + 1) body <;>
        simp [AeneasJsCoreRead.readT, hi, hbody] at h
      rename_i _ _ body'
      simp only [evalCalls, evalWith]
      refine congrArg₂ _ (by rfl) (funext fun y => ?_)
      exact evalCalls_eq_read calls P body _ _ body' (L ++ [y]) hbody
    all_goals (cases ty <;> simp [AeneasJsCoreRead.readT] at h)
  | .panic, _, _, _, _, _ => by simp only [evalCalls, evalWith]
  | .matchEnum .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .matchEnumResult .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .matchOptionalU32 .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .matchOptionalRecord .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .assertFail .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .call .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .byteSliceGet .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .wordArrayGet .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .vectorIndex .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .signedRem .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .trySignedRem .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .arithmetic .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .negate .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .shift .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .vectorRemoveFront .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .vectorAppend .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .text .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .loop .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .matchOption .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h
  | .matchResult .., _, _, _, _, h => by simp [AeneasJsCoreRead.readT] at h

/-- `AeneasJsCoreRead.export_agrees_u32` for a function of a multi-function unit. -/
theorem export_agrees_u32_read {k : Nat} {prog : JsCore.Program} {path : String} {exported : JsCore.Name}
    {tys : List JsCore.Scalar.Ty} {target : JsCore.Scalar.Tree}
    (hc : (JsCore.Sym.symExport k prog path exported tys).map JsCore.Scalar.Tree.canon = some target.canon)
    {src : Tree} (ht : AeneasJsCoreRead.readT [] 0 src = some target) (calls : CallResolver)
    (args : List Value) (good : ∀ v ∈ args, AeneasJsCoreRead.Good v)
    (htys : args.map AeneasJsCoreRead.tyOf = tys)
    {model : Result U32} (source : evalCalls calls args [] src = (do return .uint (← model))) :
    (∀ n, model = .ok n → ∃ fuel h,
      JsCore.callExport fuel prog path exported (args.map AeneasJsCoreRead.input) = .ok (.num n.val, h)) ∧
    (∀ e, model = .fail e → e ≠ .undef → e ≠ .arrayOutOfBounds → ∃ fuel,
      JsCore.callExport fuel prog path exported (args.map AeneasJsCoreRead.input) = .error .thrown) :=
  AeneasJsCoreRead.export_agrees_u32 hc ht args good htys
    (by rw [eval, ← evalCalls_eq_read calls args src [] 0 target [] ht]; exact source)

end AeneasJsCoreCalls
