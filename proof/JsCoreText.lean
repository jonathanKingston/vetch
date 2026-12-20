import JsCore

/-!
# Checked JavaScript string moves

The witness remembers both resolutions in the parsed program. The proofs
execute the actual guard and both calls in JsCore. No symbolic string
arithmetic, string coercions or assumptions about an arbitrary callee are
needed. Invalid UTF-16 still needs independent engine tests.
-/
namespace JsCore.TextMove

private def body (v target : Name) : List Stmt :=
  [.branch (.not (.and (.bin .strictEq (.typeOf (.var v)) (.lit (.str "string")))
        (.isWellFormed (.var v))))
      (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])])
      (some (.block [])),
   .ret (some (.call target [.var v]))]

structure Witness (p : Program) (path publicName : String) where
  m : Module
  binding : Name
  aliasName : Name
  owner : String
  entry : Name
  v : Name
  target : Name
  workerFile : String
  worker : Name
  x : Name
  loaded : p.lookup path = some m
  exported : m.exports.find? (·.2 == publicName) = some (binding, aliasName)
  wrapper : resolve p (p.length + 1) path binding = some (owner, ⟨entry, [v], body v target⟩)
  callee : resolve p (p.length + 1) owner target =
    some (workerFile, ⟨worker, [x], [.ret (some (.var x))]⟩)

/-- Inspect exactly one checked wrapper and one unary return. Deriving the
    witness from resolution avoids trusting names supplied by a driver. -/
def check (p : Program) (path publicName : String) : Option (Witness p path publicName) :=
  match hm : p.lookup path with
  | none => none
  | some m =>
    match hn : m.exports.find? (·.2 == publicName) with
    | none => none
    | some (n, e) =>
      match hw : resolve p (p.length + 1) path n with
      | some (o, ⟨fn, [v], [
          .branch (.not (.and (.bin .strictEq (.typeOf (.var a)) (.lit (.str "string")))
            (.isWellFormed (.var b))))
            (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])])
            (some (.block [])),
          .ret (some (.call target [.var c]))]⟩) =>
        if h : a = v ∧ b = v ∧ c = v then
          match hk : resolve p (p.length + 1) o target with
          | some (file, ⟨k, [x], [.ret (some (.var y))]⟩) =>
            if he : y = x then
              some ⟨m, n, e, o, fn, v, target, file, k, x, hm, hn,
                by simpa only [body, h.1, h.2.1, h.2.2] using hw,
                by simpa only [he] using hk⟩
            else none
          | _ => none
        else none
      | _ => none

variable {p : Program} {path publicName : String}

private def result (vs : List Value) (heap : Heap) : Except Fault (Value × Heap) :=
  match vs with
  | .str s :: _ => .ok (.str s, heap)
  | _ => .error .thrown

private theorem execute (w : Witness p path publicName) (vs : List Value) (h : Heap) :
    callFunction 24 p path w.binding vs h = result vs h := by
  rw [callFunction, w.wrapper]
  cases vs with
  | nil =>
    simp [body, result, execList, execStmt, evalExpr, evalList, lookup, bindParams,
      typeName, Lit.value, binary, bind, Except.bind, pure, Except.pure]
  | cons v tail =>
    cases v <;>
      simp [body, result, execList, execStmt, evalExpr, evalList, lookup, bindParams,
        typeName, Lit.value, binary, bind, Except.bind, pure, Except.pure, callFunction, w.callee]

private theorem executeExport (w : Witness p path publicName) (args : List Input) :
    callExport 24 p path publicName args =
      result (allocateAll [] args).1 (allocateAll [] args).2 := by
  unfold callExport
  rw [w.loaded]
  dsimp only
  rw [w.exported]
  dsimp only
  exact execute w _ _

theorem agrees (w : Witness p path publicName) (s : String) :
    callExport 24 p path publicName [.str s] = .ok (.str s, []) := by
  rw [executeExport w]
  rfl

def hasString : List Value → Bool
  | .str _ :: _ => true
  | _ => false

theorem rejects (w : Witness p path publicName) (args : List Input)
    (bad : hasString (allocateAll [] args).1 = false) :
    callExport 24 p path publicName args = .error .thrown := by
  rw [executeExport w]
  generalize (allocateAll [] args).1 = vs at bad ⊢
  cases vs with
  | nil => rfl
  | cons v tail => cases v <;> first | rfl | contradiction

end JsCore.TextMove
