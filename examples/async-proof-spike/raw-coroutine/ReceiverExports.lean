import Correspondence
open Aeneas Aeneas.Std JsCore JsCore.Scalar JsCore.Sym
set_option Aeneas.customDoElab false
namespace Raw.Pair

def reference : AeneasScalar.Tree := .ret (.wrap .add (.param 0) (.param 1))

def tree (js : JsCore.Program) (path entry : String) : Tree :=
  ((symExport 1000 js path entry [.u32,.u32]).map Tree.canon).getD Tree.panic

abbrev checked (js : JsCore.Program) (path entry : String) : Prop :=
  (symExport 1000 js path entry [.u32,.u32]).map Tree.canon = some (tree js path entry).canon ∧
  AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)
    (AeneasJsCoreCheck.params 2) reference (tree js path entry) = true

theorem value_sound {js : JsCore.Program} {path entry : String} (ok : checked js path entry)
    (x y : U32) : ∃ fuel h, callExport fuel js path entry [.num x.val, .num y.val] =
      .ok (.num ((x.val + y.val) % 4294967296), h) := by
  let nextWord : U32 := ⟨⟨⟨(x.val + y.val) % 4294967296, Nat.mod_lt _ (by decide)⟩⟩⟩
  have arith : AeneasScalar.evalCalls AeneasJsCoreCheck.noCalls
      [.uint x, .uint y] [] reference = .ok (.uint nextWord) := by
    simp [reference, AeneasScalar.evalCalls, AeneasScalar.evalExpr, AeneasScalar.evalWrapping]
    rfl
  obtain ⟨fuel, w, h, result, ret⟩ :=
    (AeneasJsCoreCheck.export_sound ok.1 tab AeneasJsCoreCheck.noCalls
      (AeneasJsCoreCheck.noCalls_ok tab (fun _ => rfl)) 2 ok.2 [.uint x, .uint y]
      (by simp [AeneasJsCoreRead.Good]) rfl).1 _ arith
  rw [ret.1 _ rfl] at result
  exact ⟨fuel, h, result⟩
end Raw.Pair

namespace Raw

/-- Receiver tasks use the registration export on every poll. The number of
payload parameters selects the single or paired driver. -/
def receiverKernel (js : JsCore.Program) (path entry : String) (arity : Nat) : Bool :=
  match js with
  | [(key, m)] =>
    key == path && m.imports.isEmpty && m.consts.isEmpty && m.globals.isEmpty &&
      m.wellFormed && !(m.exports.any (fun e => e.2 == "then")) &&
      hasExport m entry arity && hasExport m (entry ++ "_step") 2 &&
      hasExport m (entry ++ "_wake") 2 && hasExport m (entry ++ "_register") 2
  | _ => false

end Raw
