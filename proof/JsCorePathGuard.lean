import JsCoreRecordEntry

/-! A two-level guard in the actual emitted order. Each child is read
    from its parent, even when both fields point at the same object. -/
namespace JsCore.PathGuard
open JsCore.RecordGuard JsCore.RecordEntry

variable {p : Program} {path g : String} {ls : Locals} {h : Heap}

def leaf (prior child : Expr) (g k : Name) : Expr :=
  let check := Expr.call g [.field child k]
  .and (.and (.and (.and prior (.hasOwn child k)) check) check) check

private theorem skip {n : Nat} {e : Expr}
    (hp : evalExpr n p path ls h e = .ok (.bool false,h)) (v : Expr) (g k : Name) :
    evalExpr (n+4) p path ls h (leaf e v g k) = .ok (.bool false,h) := by
  simp only [leaf, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure]

private theorem leaf_ok (w : Bound p path g) {a : Nat} {child : Expr}
    {fs : List (Name × Value)} (hl : ∀ n, evalExpr (n+2) p path ls h child = .ok (.ref a,h))
    (ha : h[a]? = some (.record fs)) (k : Name) (n : Nat) (prior : Expr) (b : Bool)
    (hp : evalExpr (n+16) p path ls h prior = .ok (.bool b, h)) :
    evalExpr (n+20) p path ls h (leaf prior child g k) =
      .ok (.bool (b && checkedField fs k), h) := by
  have hb (v : Value) (m : Nat) : callFunction (m + 9) p path g [v] h =
      .ok (.bool (word v), h) := bound_call w h v m
  cases b with
  | false => exact skip hp _ _ _
  | true =>
    cases hv : fs.lookup k with
    | none =>
      simp only [leaf, evalExpr.eq_17, hp, evalExpr.eq_22, hl, ownValue,
        ha, hv, checkedField, bind, Except.bind, pure, Except.pure]
      rfl
    | some v =>
      cases hval : word v <;>
        simp [leaf, evalExpr.eq_17, hp, evalExpr.eq_22, hl, ownValue, ha,
          hv, checkedField, bind, Except.bind, pure, Except.pure, evalExpr.eq_10, evalList,
          evalExpr.eq_7, getField, hb, hval]

def shape (prev v : Expr) : Expr :=
  .and (.and (.and prev (.bin .strictNe v .null))
    (.bin .strictEq (.typeOf v) (.lit (.str "object")))) (.not (.isArray v))

def child (prev : Expr) (v g k : Name) (s : Layout) : Expr :=
  let x := Expr.field (.var v) k
  let ok := shape (.and prev (.hasOwn (.var v) k)) x
  leaf (leaf ok x g s.x) x g s.y

private theorem skipChild {n : Nat} {prev : Expr} {v g k : Name} {s : Layout}
    (hp : evalExpr n p path ls h prev = .ok (.bool false,h)) :
    evalExpr (n+12) p path ls h (child prev v g k s) = .ok (.bool false,h) := by
  apply skip (n := n+8)
  apply skip (n := n+4)
  simp only [shape, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure]

def item (s : Layout) (h : Heap) (fs : List (Name × Value)) (k : Name) : Bool :=
  (fs.lookup k).any (valid s h)

private theorem pair_ok (w : Bound p path g) {x : Expr} (s : Layout)
    {v : Value} (hl : ∀ n, evalExpr (n+2) p path ls h x = .ok (v,h))
    (ok : supported h v) {prev : Expr} (n : Nat)
    (hp : evalExpr (n+13) p path ls h prev = .ok (.bool true,h)) :
    evalExpr (n+24) p path ls h (leaf (leaf (shape prev x) x g s.x) x g s.y) =
      .ok (.bool (valid s h v),h) := by
  have short (early : evalExpr (n+16) p path ls h (shape prev x) = .ok (.bool false,h)) :
      evalExpr (n+24) p path ls h (leaf (leaf (shape prev x) x g s.x) x g s.y) =
        .ok (.bool false,h) := skip (skip early x g s.x) x g s.y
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
        apply short
        simp [shape, hp, evalExpr.eq_17, evalExpr.eq_16, evalExpr.eq_14, evalExpr.eq_21,
          evalExpr.eq_15, evalExpr.eq_5, evalExpr.eq_2, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
          typeName, Lit.value, binary]
      | record fs =>
        have early : evalExpr (n+16) p path ls h (shape prev x) = .ok (.bool true,h) := by
          simp [shape, hp, evalExpr.eq_17, evalExpr.eq_16, evalExpr.eq_14, evalExpr.eq_21,
          evalExpr.eq_15, evalExpr.eq_5, evalExpr.eq_2, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        have a1 := leaf_ok w hl ha s.x n _ _ early
        have a2 := leaf_ok w hl ha s.y (n+4) _ _ a1
        simpa only [valid, ha, Bool.true_and] using a2
      | bytes xs =>
        have early : evalExpr (n+16) p path ls h (shape prev x) = .ok (.bool true,h) := by
          simp [shape, hp, evalExpr.eq_17, evalExpr.eq_16, evalExpr.eq_14, evalExpr.eq_21,
          evalExpr.eq_15, evalExpr.eq_5, evalExpr.eq_2, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        simp only [valid, ha]
        apply skip (n:=n+20)
        simp only [leaf, evalExpr.eq_17, early, evalExpr.eq_22, hl, ownValue,
          ha, s.ordinary, Bool.false_and, bind, Except.bind, pure, Except.pure]
  | _ =>
    apply short
    simp [shape, hp, evalExpr.eq_17, evalExpr.eq_16, evalExpr.eq_14,
      evalExpr.eq_5, evalExpr.eq_2, hl, bind, Except.bind, pure, Except.pure, typeName, Lit.value, binary]

private theorem child_ok (w : Bound p path g) {a : Nat} {v : Name}
    {fs : List (Name × Value)} (hl : lookup ls v = .ok (.ref a))
    (ha : h[a]? = some (.record fs)) (safe : children h (.ref a))
    (k : Name) (s : Layout) (n : Nat) (prev : Expr) (b : Bool)
    (hp : evalExpr (n+16) p path ls h prev = .ok (.bool b,h)) :
    evalExpr (n+28) p path ls h (child prev v g k s) = .ok (.bool (b && item s h fs k), h) := by
  cases b with
  | false => exact skipChild hp
  | true =>
    cases hv : fs.lookup k with
    | none =>
      simp only [item,hv,Bool.true_and,Option.any]
      apply skip (n:=n+24)
      apply skip (n:=n+20)
      simp [shape, evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue,
        ha, hv, bind, Except.bind, pure, Except.pure]
    | some value =>
      simp only [children,ha] at safe
      have read (m : Nat) : evalExpr (m+2) p path ls h (.field (.var v) k) = .ok (value,h) := by
        simp [evalExpr, hl, getField, ha, hv, bind, Except.bind, pure, Except.pure]
      have has : evalExpr (n+17) p path ls h (.and prev (.hasOwn (.var v) k)) = .ok (.bool true,h) := by
        simp [evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue,
          ha, hv, bind, Except.bind, pure, Except.pure]
      simpa only [child, item, hv, Option.any, Bool.true_and] using
        pair_ok w s read (safe k value hv) (n+4) has


def guard (v g : Name) (s t : Layout) : Expr :=
  child (child (isRecord v) v g s.x t) v g s.y t

def accepts (s t : Layout) (h : Heap) : Value → Bool
  | .ref a => match h[a]? with
    | some (.record fs) => item t h fs s.x && item t h fs s.y
    | _ => false
  | _ => false

theorem check (w : Bound p path g) (s t : Layout)
    {v : Value} {arg : Name} (hl : lookup ls arg = .ok v) (ok : supported h v)
    (safe : children h v) :
    evalExpr 40 p path ls h (guard arg g s t) = .ok (.bool (accepts s t h v),h) := by
  have short (early : evalExpr 16 p path ls h (isRecord arg) = .ok (.bool false,h)) :
      evalExpr 40 p path ls h (guard arg g s t) = .ok (.bool false,h) :=
    skipChild (n:=28) (skipChild (n:=16) early)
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
        simp only [accepts, ha]
        apply short
        simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
          typeName, Lit.value, binary]
      | record fs =>
        have early : evalExpr 16 p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        have fst := child_ok w hl ha safe s.x t 0 _ _ early
        have snd := child_ok w hl ha safe s.y t 12 _ _ fst
        simpa only [guard, accepts, ha, Bool.true_and] using snd
      | bytes xs =>
        have early : evalExpr 16 p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        simp only [accepts, ha]
        apply skipChild (n:=28)
        apply skip (n:=24)
        apply skip (n:=20)
        simp only [shape, evalExpr.eq_17, early, evalExpr.eq_22, evalExpr.eq_6, hl,
          ownValue, ha, s.ordinary, Bool.false_and, bind, Except.bind, pure, Except.pure]
  | _ =>
    apply short
    simp [isRecord, evalExpr, hl, bind, Except.bind, pure, Except.pure, typeName, Lit.value, binary]

def decode (v g : Name) (s t : Layout) : List Stmt :=
  [.branch (.not (guard v g s t))
    (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block [])),
   .ret (some (.var v))]

def decoder (d : GuardNames) (p : Program) (path : String) (s t : Layout) : Bool :=
  RecordSyntax.resolves p path d.name [d.arg] (decode d.arg d.guardFn s t) &&
  RecordSyntax.resolves p path d.guardFn [d.guardArg] (guardBody d.guardArg)

theorem run {d : GuardNames} {s t : Layout} (ok : decoder d p path s t = true)
    (v : Value) (hv : supported h v) (safe : children h v) :
    callFunction 44 p path d.name [v] h =
      if accepts s t h v then .ok (v,h) else .error .thrown := by
  simp only [decoder, Bool.and_eq_true] at ok
  have bound : Bound p path d.guardFn :=
    ⟨path,d.guardFn,d.guardArg,RecordSyntax.resolved ok.2⟩
  have hl : lookup (bindParams [d.arg] [v]) d.arg = .ok v := by simp [lookup,bindParams]
  have tested := check bound s t hl hv safe
  rw [callFunction, RecordSyntax.resolved ok.1]
  unfold decode
  generalize guard d.arg d.guardFn s t = e at tested ⊢
  simp only [execList.eq_3, execStmt.eq_7, evalExpr.eq_15, tested,
    bind, Except.bind, pure, Except.pure]
  cases eq : accepts s t h v <;>
    simp [execStmt.eq_6, execStmt.eq_13, execStmt.eq_14, execList.eq_3, execList.eq_2,
      evalExpr.eq_6, evalExpr.eq_13, evalExpr.eq_2, evalList, hl, Lit.value,
      bind, Except.bind, pure, Except.pure]

end JsCore.PathGuard
