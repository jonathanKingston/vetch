import JsCoreSymSound

/-! Execution lemmas for the checked fixed-layout record boundary.
    The heap here is JsCore's own-data-property heap. The live observation
    tests separately cover getter effects that this model does not express. -/
namespace JsCore.RecordGuard
open JsCore.Scalar

def word : Value → Bool
  | .num n => decide (0 ≤ n) && decide (n ≤ 4294967295)
  | _ => false

def guardBody (v : Name) : List Stmt :=
  [.ret (some (.and (.and (.isInteger (.var v))
    (.bin .ge (.var v) (.lit (.num 0))))
    (.bin .le (.var v) (.lit (.num 4294967295)))))]

structure Bound (p : Program) (path g : String) where
  owner : String
  fn : Name
  arg : Name
  found : resolve p (p.length + 1) path g = some (owner, ⟨fn, [arg], guardBody arg⟩)

variable {p : Program} {path g : String}

theorem bound_call (w : Bound p path g) (h : Heap) (v : Value) (n : Nat) :
    callFunction (n + 9) p path g [v] h = .ok (.bool (word v), h) := by
  rw [callFunction, w.found]
  cases v <;>
    simp [guardBody, word, bindParams, execList, execStmt, evalExpr, lookup, binary, Lit.value,
      bind, Except.bind, pure, Except.pure]
  rename_i x
  cases decide (0 ≤ x) <;> rfl

def fieldChecks (prior : Expr) (arg g k : Name) : Expr :=
  let check := Expr.call g [.field (.var arg) k]
  .and (.and (.and (.and prior (.hasOwn (.var arg) k)) check) check) check

def checkedField (fs : List (Name × Value)) (k : Name) : Bool :=
  match fs.lookup k with
  | some v => word v
  | none => false

/-- Three guard calls per field. A failed prior must skip all further reads. -/
theorem field_checks (w : Bound p path g) {ls : Locals} {h : Heap} {a : Nat}
    {arg : Name} {fs : List (Name × Value)} (hl : lookup ls arg = .ok (.ref a))
    (ha : h[a]? = some (.record fs)) (k : Name) (n : Nat) (prior : Expr) (b : Bool)
    (hp : evalExpr (n + 16) p path ls h prior = .ok (.bool b, h)) :
    evalExpr (n + 20) p path ls h (fieldChecks prior arg g k) =
      .ok (.bool (b && checkedField fs k), h) := by
  have hb (v : Value) (m : Nat) : callFunction (m + 9) p path g [v] h =
      .ok (.bool (word v), h) := bound_call w h v m
  cases b with
  | false =>
    simp only [fieldChecks, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure, Bool.false_and]
  | true =>
    cases hv : fs.lookup k with
    | none =>
      simp only [fieldChecks, evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue,
        ha, hv, checkedField, bind, Except.bind, pure, Except.pure]
      rfl
    | some v =>
      cases hval : word v <;>
        simp [fieldChecks, evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue, ha,
          hv, checkedField, bind, Except.bind, pure, Except.pure, evalExpr.eq_10, evalList,
          evalExpr.eq_7, getField, hb, hval]

def isRecord (v : Name) : Expr :=
  .and (.and (.bin .strictNe (.var v) .null)
    (.bin .strictEq (.typeOf (.var v)) (.lit (.str "object"))))
    (.not (.isArray (.var v)))

def twoFields (v g x y : Name) : Expr :=
  fieldChecks (fieldChecks (isRecord v) v g x) v g y

def decodeBody (v g x y : Name) : List Stmt :=
  [.branch (.not (twoFields v g x y))
    (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block [])),
   .ret (some (.var v))]

/-- The accepted names are non-index keys. A Uint8Array has no own
    property at such a key, even if it has an inherited property. -/
structure Layout where
  x : Name
  y : Name
  ordinary : (toString (decimalValue x.toList) == x) = false
  different : x ≠ y

structure Decoder (p : Program) (path decoder : String) (schema : Layout) where
  owner : String
  fn : Name
  arg : Name
  bound : Name
  found : resolve p (p.length + 1) path decoder =
    some (owner, ⟨fn, [arg], decodeBody arg bound schema.x schema.y⟩)
  helper : Bound p owner bound

/-- A public argument is an immediate value or a reference to a caller
    object. No assumption is made on either property or its type. -/
def supported (h : Heap) : Value → Prop
  | .ref a => match h[a]? with
    | some (.bytes _) | some (.dense _) | some (.record _) => True
    | _ => False
  | _ => True

def valid (s : Layout) (h : Heap) : Value → Bool
  | .ref a => match h[a]? with
    | some (.record fs) => checkedField fs s.x && checkedField fs s.y
    | _ => false
  | _ => false

private theorem skips {ls : Locals} {h : Heap} {n : Nat} {e : Expr}
    (hp : evalExpr n p path ls h e = .ok (.bool false, h)) (v g k : Name) :
    evalExpr (n+4) p path ls h (fieldChecks e v g k) = .ok (.bool false, h) := by
  simp only [fieldChecks, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure]

theorem check_pair (w : Bound p path g) (s : Layout) {ls : Locals} {h : Heap}
    {v : Value} {arg : Name} (hl : lookup ls arg = .ok v) (ok : supported h v) (n : Nat) :
    evalExpr (n+24) p path ls h (twoFields arg g s.x s.y) = .ok (.bool (valid s h v),h) := by
  have skip (early : evalExpr (n+16) p path ls h (isRecord arg) = .ok (.bool false,h)) :
      evalExpr (n+24) p path ls h (twoFields arg g s.x s.y) = .ok (.bool false,h) :=
    skips (skips early arg g s.x) arg g s.y
  cases v with
  | ref a =>
    cases ha : h[a]? with
    | none => simp [supported, ha] at ok
    | some object =>
      cases object with
      | error _ => simp [supported, ha] at ok
      | map _ => simp [supported, ha] at ok
      | weakMap _ => simp [supported, ha] at ok
      | dense _ =>
        simp only [valid, ha]
        apply skip
        simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
          typeName, Lit.value, binary]
      | record fs =>
        have early : evalExpr (n+16) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        have first := field_checks w hl ha s.x n _ _ early
        have second := field_checks w hl ha s.y (n+4) _ _ first
        simpa only [twoFields, valid, ha, Bool.true_and] using second
      | bytes xs =>
        have early : evalExpr (n+16) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        simp only [valid, ha]
        apply skips
        simp only [fieldChecks, evalExpr.eq_17, early, evalExpr.eq_22, evalExpr.eq_6, hl,
          ownValue, ha, s.ordinary, Bool.false_and, bind, Except.bind, pure, Except.pure]
  | _ =>
    apply skip
    simp [isRecord, evalExpr, hl, bind, Except.bind, pure, Except.pure,
      typeName, Lit.value, binary]

theorem decode_call {s : Layout} (w : Decoder p path g s) (h : Heap) (v : Value)
    (ok : supported h v) (n : Nat) :
    callFunction (n + 28) p path g [v] h =
      if valid s h v then .ok (v,h) else .error .thrown := by
  have hl : lookup (bindParams [w.arg] [v]) w.arg = .ok v := by simp [lookup, bindParams]
  have guard := check_pair w.helper s hl ok n
  rw [callFunction, w.found]
  unfold decodeBody
  generalize twoFields w.arg w.bound s.x s.y = e at guard ⊢
  simp only [execList.eq_3, execStmt.eq_7, evalExpr.eq_15, guard,
    bind, Except.bind, pure, Except.pure]
  cases hv : valid s h v <;>
    simp [execStmt.eq_6, execStmt.eq_13, execStmt.eq_14, execList.eq_3, execList.eq_2,
      evalExpr.eq_6, evalExpr.eq_13, evalExpr.eq_2, evalList, hl, Lit.value,
      bind, Except.bind, pure, Except.pure]

/-- An observation reads the chosen property exactly once after the guard.
    For the stable heap we need its behavior on an in-range field. -/
def observeBody (v z k : Name) : List Stmt :=
  [.decl true [(z, some (.field (.var v) k))],
   .branch (.not (.and (.and (.isInteger (.var z))
      (.bin .le (.lit (.num 0)) (.var z))) (.bin .le (.var z) (.lit (.num 4294967295)))))
     (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block [])),
   .ret (some (.var z))]

structure Observer (p : Program) (path observer k : String) where
  owner : String
  fn : Name
  arg : Name
  result : Name
  fresh : arg ≠ result
  found : resolve p (p.length + 1) path observer =
    some (owner, ⟨fn, [arg], observeBody arg result k⟩)

theorem observe_call {k : Name} (w : Observer p path g k) (h : Heap) (r : Value)
    (x : Int) (hx : 0 ≤ x ∧ x ≤ u32Max) (read : getField h r k = .ok (.num x)) (n : Nat) :
    callFunction (n + 18) p path g [r] h = .ok (.num x,h) := by
  have hn := w.fresh
  have h₀ := hx.1
  have h₁ : x ≤ 4294967295 := hx.2
  rw [callFunction, w.found]
  simp [observeBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7,
    execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_7, evalExpr.eq_11, evalExpr.eq_15,
    evalExpr.eq_16, evalExpr.eq_17, evalExpr.eq_6, evalExpr.eq_2, lookup, bindParams, hn, read,
    binary, Lit.value, h₀, h₁, bind, Except.bind, pure, Except.pure]

end JsCore.RecordGuard
