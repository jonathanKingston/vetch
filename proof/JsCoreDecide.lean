import Lean.Elab.Tactic.Decide
import Lean.Meta.Tactic.AuxLemma
import Lean.Elab.Tactic.ElabTerm

/- Check a closed, monomorphic claim in the kernel. Report the original
    error directly, without evaluating a rejected proposition a second time
    in the elaborator merely to pretty-print it. -/
open Lean Elab Tactic Meta in
elab "decide_closed_kernel" : tactic =>
  closeMainGoalUsing `decide_closed_kernel fun goal _ => do
    let proof ← mkDecideProof goal
    let lemmaName ← withOptions (Lean.Elab.async.set · false) do
      mkAuxLemma [] goal proof
    return mkConst lemmaName
