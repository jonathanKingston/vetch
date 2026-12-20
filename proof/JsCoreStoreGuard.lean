import JsCoreRecordGuard

/-! The external store ABI checks properties in place. Its inline word test
    reads the property three times and its Boolean test reads it once.
    The stable heap proof below keeps the ordered tests in the checked AST.
    It gives no permission to merge reads on a live object. -/
namespace JsCore.Store
open RecordGuard

inductive Tail where
  | word | flag
  deriving DecidableEq, Repr

def testWord (prior : Expr) (v k : Name) : Expr :=
  let field := Expr.field (.var v) k
  .and (.and (.and (.and prior (.hasOwn (.var v) k)) (.isInteger field))
    (.bin .ge field (.lit (.num 0)))) (.bin .le field (.lit (.num 4294967295)))

def testFlag (prior : Expr) (v k : Name) : Expr :=
  .and (.and prior (.hasOwn (.var v) k))
    (.bin .strictEq (.typeOf (.field (.var v) k)) (.lit (.str "boolean")))

def flagField (fs : List (Name × Value)) (k : Name) : Bool :=
  match fs.lookup k with
  | some (.bool _) => true
  | _ => false

variable {p : Program} {path : String} {h : Heap} {ls : Locals} {a : Nat}
  {arg : Name} {fs : List (Name × Value)}

theorem inline_word (hl : lookup ls arg = .ok (.ref a)) (ha : h[a]? = some (.record fs))
    (k : Name) (n : Nat) (prior : Expr) (b : Bool)
    (hp : evalExpr (n+16) p path ls h prior = .ok (.bool b,h)) :
    evalExpr (n+20) p path ls h (testWord prior arg k) =
      .ok (.bool (b && checkedField fs k),h) := by
  cases b with
  | false =>
    simp only [testWord, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure, Bool.false_and]
  | true =>
    cases hv : fs.lookup k with
    | none =>
      simp [testWord, evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue,
        ha, hv, checkedField, bind, Except.bind, pure, Except.pure]
    | some v =>
      cases v <;> simp [testWord, evalExpr.eq_17, evalExpr.eq_11, evalExpr.eq_7, evalExpr.eq_6,
        evalExpr.eq_2, evalExpr.eq_16, evalExpr.eq_22, hp, hl, ownValue, ha, hv, checkedField, word,
        getField, binary, Lit.value, bind, Except.bind, pure, Except.pure]
      rename_i x
      cases decide (0 ≤ x) <;> rfl

theorem inline_flag (hl : lookup ls arg = .ok (.ref a)) (ha : h[a]? = some (.record fs))
    (k : Name) (n : Nat) (prior : Expr) (b : Bool)
    (hp : evalExpr (n+16) p path ls h prior = .ok (.bool b,h)) :
    evalExpr (n+18) p path ls h (testFlag prior arg k) =
      .ok (.bool (b && flagField fs k),h) := by
  cases b with
  | false =>
    simp only [testFlag, evalExpr.eq_17, hp, bind, Except.bind, pure, Except.pure, Bool.false_and]
  | true =>
    cases hv : fs.lookup k with
    | none =>
      simp [testFlag, evalExpr.eq_17, hp, evalExpr.eq_22, evalExpr.eq_6, hl, ownValue,
        ha, hv, flagField, bind, Except.bind, pure, Except.pure]
    | some v =>
      cases v <;> simp [testFlag, evalExpr.eq_17, evalExpr.eq_14, evalExpr.eq_7, evalExpr.eq_6,
        evalExpr.eq_2, evalExpr.eq_16, evalExpr.eq_22, hp, hl, ownValue, ha, hv, flagField,
        getField, binary, typeName, Lit.value, bind, Except.bind, pure, Except.pure]

def tailTest (t : Tail) (e : Expr) (v k : Name) : Expr :=
  match t with
  | .word => testWord e v k
  | .flag => testFlag e v k

def test (s : Layout) (t : Tail) (v : Name) : Expr :=
  tailTest t (testWord (isRecord v) v s.x) v s.y

def accepts (s : Layout) (t : Tail) (h : Heap) : Value → Bool
  | .ref a => match h[a]? with
    | some (.record fs) => checkedField fs s.x && match t with
      | .word => checkedField fs s.y
      | .flag => flagField fs s.y
    | _ => false
  | _ => false

private theorem skip_tail (n : Nat) (t : Tail) (e : Expr) (y : Name)
    (hp : evalExpr (n + (match t with | .word => 20 | .flag => 22)) p path ls h e =
      .ok (.bool false, h)) :
    evalExpr (n+24) p path ls h
      (tailTest t e arg y) =
        .ok (.bool false,h) := by
  cases t <;> simp only [tailTest, testWord, testFlag, evalExpr.eq_17, hp,
    bind, Except.bind, pure, Except.pure]

theorem inline_check (s : Layout) (t : Tail) {v : Value} (hl : lookup ls arg = .ok v)
    (ok : supported h v) (n : Nat) :
    evalExpr (n+24) p path ls h (test s t arg) = .ok (.bool (accepts s t h v),h) := by
  let start := n + (match t with | .word => 16 | .flag => 18)
  have skip (early : evalExpr start p path ls h (isRecord arg) = .ok (.bool false,h)) :
      evalExpr (n+24) p path ls h (test s t arg) = .ok (.bool false,h) := by
    apply skip_tail (arg := arg) n t (testWord (isRecord arg) arg s.x) s.y
    cases t <;> simp only [start] at early <;>
      simp only [testWord, evalExpr.eq_17, early, bind, Except.bind, pure, Except.pure]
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
        apply skip
        cases t <;> simp [start, isRecord, evalExpr, hl, arrayValue, ha,
          bind, Except.bind, pure, Except.pure, typeName, Lit.value, binary]
      | record fields =>
        have early (m : Nat) : evalExpr (m+16) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        cases t with
        | word =>
          have left := inline_word hl ha s.x n _ _ (early n)
          simpa only [test, tailTest, accepts, ha, Bool.true_and] using inline_word hl ha s.y (n+4) _ _ left
        | flag =>
          have left := inline_word hl ha s.x (n+2) _ _ (early (n+2))
          simpa only [test, tailTest, accepts, ha, Bool.true_and] using inline_flag hl ha s.y (n+6) _ _ left
      | bytes xs =>
        simp only [accepts, ha]
        apply skip_tail (arg := arg) n t (testWord (isRecord arg) arg s.x) s.y
        have early (m : Nat) : evalExpr (m+16) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        cases t <;> simp only [testWord, evalExpr.eq_17, early, evalExpr.eq_22, evalExpr.eq_6,
          hl, ownValue, ha, s.ordinary, Bool.false_and, bind, Except.bind, pure, Except.pure]
  | _ =>
    apply skip
    cases t <;> simp [start, isRecord, evalExpr, hl, bind, Except.bind, pure, Except.pure,
      typeName, Lit.value, binary]

def guard (s : Layout) (t : Tail) (arg : Name) : Stmt :=
  .branch (.not (test s t arg))
    (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block []))

theorem run_guard (s : Layout) (t : Tail) {v : Value} (hl : lookup ls arg = .ok v)
    (ok : supported h v) (n : Nat) :
    execStmt (n+26) p path ls h (guard s t arg) =
      if accepts s t h v then .ok (.next, ls, h) else .error .thrown := by
  have hg := inline_check (p := p) (path := path) s t hl ok n
  unfold guard
  generalize test s t arg = e at hg ⊢
  simp only [execStmt.eq_7, evalExpr.eq_15, hg, bind, Except.bind, pure, Except.pure]
  cases accepts s t h v <;>
    simp [execStmt.eq_6, execStmt.eq_14, execList.eq_3, execList.eq_2,
      evalExpr.eq_13, evalExpr.eq_2, evalList, Lit.value, bind, Except.bind, pure, Except.pure]

end JsCore.Store
