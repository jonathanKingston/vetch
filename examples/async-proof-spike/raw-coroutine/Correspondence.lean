import Raw
import AsyncProtocol
import AeneasJsCoreCheck

open Aeneas Aeneas.Std AsyncProtocol
set_option Aeneas.customDoElab false
namespace Raw

/-- Rust u32 wrapping addition interpreted over the original argument. -/
def Word.denote (x : Nat) : Word → Nat
  | .input => x
  | .lit n => n
  | .add a b => (a.denote x + b.denote x) % 4294967296

/-- Expected scheduling observations from the shared protocol. A caller either
cancels a live task or releases a completed one. Signals are irrelevant to these
non-receiver futures. A request to resume a terminal task is outside the domain. -/
def scheduled (k : Kind) (answer : Word) (n : Nat) : Option (List Effect) := do
  let mut log : List Effect := [.newFrame 0 .input]
  let mut phase : Phase := .fresh
  for _ in [:n] do
    guard (!phase.closed)
    log := log ++ [.inspect (if phase = .fresh then 0 else 3)]
    let q := next k phase .poll
    if phase = .fresh then
      let child := if k = .eager then Child.ready .input else .once false .input
      log := log ++ [.save 0 child]
    if q = .waiting then log := log ++ [.mark true]
    if notify k phase .poll then log := log ++ [.wake]
    if q = .completed then log := log ++ [.publish 1, .reply (some answer)]
    else log := log ++ [.publish 3, .reply none]
    phase := q
  guard (phase.done || decide (next k phase .cancel = .cancelled))
  let tag := if phase.done then 1 else if phase.suspended then 3 else 0
  return log ++ [.inspect tag, .destroy tag]

def hasExport (m : JsCore.Module) (label : String) (arity : Nat) : Bool :=
  m.exports.any (fun pair => pair.2 == label &&
    m.functions.any (fun fn => fn.name == pair.1 && fn.params.length == arity))

/-- The JS driver detects receiver tasks by the presence of a registration
export, before it calls step or wake. Check the public bindings as well. -/
def unaryKernel (js : JsCore.Program) (path entry : String) : Bool :=
  match js with
  | [(key, m)] =>
    key == path && m.imports.isEmpty && m.consts.isEmpty && m.globals.isEmpty &&
      m.wellFormed && !(m.exports.any (fun e => e.2 == entry ++ "_register" || e.2 == "then")) &&
      hasExport m entry 1 && hasExport m (entry ++ "_step") 2 && hasExport m (entry ++ "_wake") 2
  | _ => false

/-- All possible normal stopping points of these examples: cancellation before
first poll, cancellation or release after one poll, and release after two.
The same symbolic word must also explain the two independently generated payload
exports for every u32 input. -/
def Corresponds (p : Program) (k : Kind) (answer : Word) (value : U32 → Result U32)
    (step : U32 → U32 → Result U32) (wake : U32 → U32 → Result Bool)
    (js : JsCore.Program) (path entry : String) : Prop :=
  (∀ n : Fin 3, trace p n.val = scheduled k answer n.val) ∧
  unaryKernel js path entry = true ∧
  SameTraces k (source step wake (fun _ _ => .ok false)) (target k js path entry) ∧
  ∀ x : U32, ∃ y, value x = .ok y ∧ y.val = answer.denote x.val ∧
    ∃ fuel h, JsCore.callExport fuel js path entry [.num x.val] = .ok (.num y.val, h)

open JsCore JsCore.Scalar JsCore.Sym

-- Exact, independently checked payload for this three-fixture experiment.
def plusOne : Word := .add .input (.lit 1)
def reference : AeneasScalar.Tree := .ret (.wrap .add (.param 0) (.literal ⟨1, by decide⟩))
def tab : AeneasJsCoreCheck.Tab where
  names := fun _ => none
  fns := fun _ => none
  lax := false

def tree (js : JsCore.Program) (path entry : String) : Tree :=
  ((symExport 1000 js path entry [.u32]).map Tree.canon).getD Tree.panic

abbrev checked (js : JsCore.Program) (path entry : String) : Prop :=
  (symExport 1000 js path entry [.u32]).map Tree.canon = some (tree js path entry).canon ∧
  AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)
    (AeneasJsCoreCheck.params 1) reference (tree js path entry) = true

theorem value_sound {js : JsCore.Program} {path entry : String} (ok : checked js path entry)
    (x : U32) : ∃ fuel h, callExport fuel js path entry [.num x.val] =
      .ok (.num (plusOne.denote x.val), h) := by
  let nextWord : U32 := ⟨⟨⟨(x.val + 1) % 4294967296, Nat.mod_lt _ (by decide)⟩⟩⟩
  have arith : AeneasScalar.evalCalls AeneasJsCoreCheck.noCalls
      [.uint x] [] reference = .ok (.uint nextWord) := by
    simp [reference, AeneasScalar.evalCalls, AeneasScalar.evalExpr, AeneasScalar.evalWrapping]
    rfl
  obtain ⟨fuel, w, h, result, ret⟩ :=
    (AeneasJsCoreCheck.export_sound ok.1 tab AeneasJsCoreCheck.noCalls
      (AeneasJsCoreCheck.noCalls_ok tab (fun _ => rfl)) 1 ok.2 [.uint x]
      (by simp [AeneasJsCoreRead.Good]) rfl).1 _ arith
  rw [ret.1 _ rfl] at result
  exact ⟨fuel, h, result⟩
end Raw
