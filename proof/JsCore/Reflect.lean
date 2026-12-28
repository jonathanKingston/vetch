import JsCoreParse
import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Tactic.Decide
import Lean.Meta.Tactic.AuxLemma

/-!
The generated certificate has three separate kernel decisions on one input:
parse the module, compute the export, and check its translation. Quoting the
AST lets the last two proofs reuse the parsed program without evaluating the
parser again. Neither the quotation nor the elaborator is trusted. The kernel
must prove that parsing the actual bytes yields this exact quoted AST.
-/

namespace JsCore
deriving instance Lean.ToExpr for Ctor
deriving instance Lean.ToExpr for Lit
deriving instance Lean.ToExpr for BinOp
deriving instance Lean.ToExpr for ObjectKind
deriving instance Lean.ToExpr for MapOp
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for AssignOp
deriving instance Lean.ToExpr for Target
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Function
deriving instance Lean.ToExpr for Import
deriving instance Lean.ToExpr for Module
end JsCore

open Lean in
elab "jsCoreModule! " doc:ident : term => do
  let .const c _ ← Elab.Term.elabTerm doc none | throwError "expected a module source constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a module source definition"
  let .lit (.strVal source) := d.value | throwError "expected a module source string literal"
  let some parsed := JsCore.Parse.parseModule source | throwError "module did not parse"
  return toExpr parsed

/- As with decide_closed_kernel, let Lean's kernel do the expensive reduction
once. Eq.refl of the quoted right-hand side must also typecheck as the exact
parse equality. -/
open Lean Elab Tactic Meta in
elab "check_js_parse" : tactic =>
  closeMainGoalUsing `check_js_parse fun goal _ => do
    let some (_, _, rhs) := goal.eq? | throwError "expected a parse equality"
    let proof ← mkEqRefl rhs
    let lemmaName ← withOptions (Lean.Elab.async.set · false) do
      mkAuxLemma [] goal proof
    return mkConst lemmaName
