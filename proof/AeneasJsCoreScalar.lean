import AeneasScalar
import JsCoreSymSound

/-!
# From Aeneas scalar trees to the JsCore checker

`toTree` reads the scalar subset of `AeneasScalar.Tree` (the trees exported
from Aeneas models and compiled by the Rust emitter) as a `JsCore.Scalar.Tree`
for the general checker. It refuses everything else.

`implements_of_spec` turns the symbolic executor's soundness theorem
(`JsCore.Sym.symExport_sound`) into a statement about a model: if the
JavaScript export computes the Aeneas tree (up to `Tree.canon`), and the model
succeeds with `n` exactly where the tree evaluates to `n`, then calling the
export returns `n`.
-/
set_option Aeneas.customDoElab false

namespace AeneasJsCoreScalar
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym

def toExpr : AeneasScalar.ScalarExpr → Option SExpr
  | .param i => some (.param i)
  | .local i => some (.local i)
  | .literal v => some (.lit v.val)
  | .boolean b => some (.boolean b)
  | .less a b => return .less (← toExpr a) (← toExpr b)
  | .greater a b => return .greater (← toExpr a) (← toExpr b)
  | .lessEqual a b => return .lessEq (← toExpr a) (← toExpr b)
  | .greaterEqual a b => return .greaterEq (← toExpr a) (← toExpr b)
  | .equal a b => return .equal (← toExpr a) (← toExpr b)
  | .different a b => return .different (← toExpr a) (← toExpr b)
  | .not a => return .not (← toExpr a)
  | _ => none

def toCond : AeneasScalar.Condition → Option Cond
  | .atom e => return .atom (← toExpr e)
  | .less a b => return .less (← toExpr a) (← toExpr b)
  | .greater a b => return .greater (← toExpr a) (← toExpr b)

def toTree : AeneasScalar.Tree → Option Tree
  | .ret e => return .ret (← toExpr e)
  | .add a b => return .arith .add (← toExpr a) (← toExpr b)
  | .sub a b => return .arith .sub (← toExpr a) (← toExpr b)
  | .branch c yes no => return .branch (← toCond c) (← toTree yes) (← toTree no)
  | .bind .u32 (.add a b) body => return .bind .add (← toExpr a) (← toExpr b) (← toTree body)
  | .bind .u32 (.sub a b) body => return .bind .sub (← toExpr a) (← toExpr b) (← toTree body)
  | .panic => some .panic
  | _ => none

/-- Calling the export runs the model: the model succeeds, and the call
returns its result (at some fuel of the interpreter, hence at every larger one
by `callExport_lift`). -/
def Implements (model : Result U32) (call : Nat → Except Fault (Value × Heap)) : Prop :=
  model ⦃ n => ∃ fuel h, call fuel = .ok (.num n.val, h) ⦄

theorem computes {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty} {target : Tree}
    (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon) :
    ∃ t, symExport k prog path exported tys = some t ∧ ∀ ps, evalT ps [] t = evalT ps [] target := by
  cases h : symExport k prog path exported tys with
  | none => simp [h] at hc
  | some t =>
    simp only [h, Option.map_some, Option.some.injEq] at hc
    exact ⟨t, rfl, fun ps => by rw [← canon_evalT, hc, canon_evalT]⟩

theorem implements_of_spec {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (inputs : List Input)
    (typed : allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = true)
    {model : Result U32}
    (spec : model ⦃ n => ∃ fuel,
      evalT ⟨(allocateAll [] inputs).1, (allocateAll [] inputs).2, fuel⟩ [] target = .ok (.num n.val) ⦄) :
    Implements model (fun fuel => callExport fuel prog path exported inputs) := by
  obtain ⟨t, ht, he⟩ := computes hc
  have hr := (symExport_sound ht inputs).1 typed
  unfold Implements
  apply WP.spec_mono spec
  intro n ⟨fuel, hn⟩
  have h := hr fuel
  rw [he, hn] at h
  exact h

theorem rejects_of {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = false)
    (plain : plainTys tys = true := by decide) :
    ∃ fuel, callExport fuel prog path exported inputs = .error .thrown := by
  obtain ⟨t, ht, -⟩ := computes hc
  exact (symExport_sound ht inputs).2 bad plain

end AeneasJsCoreScalar
