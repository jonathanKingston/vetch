import JsCoreRecordGuard
import JsCoreRecordSyntax

/-! The worker may read two fields of one record, one field of each of
    two arguments, or one field and a scalar parameter. The helper is
    resolved in the actual module and checked by the common Op checker. -/
namespace JsCore.RecordWorker
open JsCore.RecordGuard JsCore.RecordSyntax JsCore.Scalar JsCore.Sym

inductive Form where
  | same | across | scalar
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

structure Read where
  name : Name
  arg : Name
  tmp : Name
  deriving Repr

def Read.ok (r : Read) (p : Program) (path k : String) : Bool :=
  decide (r.arg ≠ r.tmp) && resolves p path r.name [r.arg] (observeBody r.arg r.tmp k)

def Read.observer {r : Read} {p : Program} {path k : String} (h : r.ok p path k = true) :
    Observer p path r.name k :=
  let both := Bool.and_eq_true _ _ |>.mp h
  ⟨path, r.name, r.arg, r.tmp, of_decide_eq_true both.1, resolved both.2⟩

structure Code where
  name : Name
  a : Name
  b : Name
  u : Name
  v : Name
  out : Name
  first : Read
  second : Read
  math : Name
  deriving Repr

def Code.params (c : Code) : Form → List Name
  | .same => [c.a]
  | _ => [c.a, c.b]

def save (x f : Name) (args : List Name) : Stmt :=
  .decl true [(x, some (.call f (args.map Expr.var)))]

def Code.body (c : Code) (form : Form) : List Stmt :=
  let left := save c.u c.first.name [c.a]
  let ret := Stmt.ret (some (.var c.out))
  match form with
  | .scalar => [left, save c.out c.math [c.u, c.b], ret]
  | other =>
    let arg := if other = .same then c.a else c.b
    [left, save c.v c.second.name [arg], save c.out c.math [c.u, c.v], ret]

def arithmetic (p : Program) (path math : String) (op : Op) : Bool :=
  match resolve p (p.length + 1) path math with
  | some (_, fn) => decide (helper? fn = some op)
  | none => false

def answer (op : Op) (h : Heap) (x y : Int) : Except Fault (Value × Heap) :=
  if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y), h)
  else .error .thrown

def Code.ok (c : Code) (p : Program) (path : String) (form : Form) (k l : Name) (op : Op) : Bool :=
  decidesFresh && resolves p path c.name (c.params form) (c.body form) &&
    c.first.ok p path k && (form == .scalar || c.second.ok p path l) && arithmetic p path c.math op
where
  decidesFresh : Bool := decide ([c.a, c.b, c.u, c.v, c.out].Nodup)

variable {p : Program} {path : String} {k l : Name} {op : Op}

theorem helper_run {math : Name} (hm : arithmetic p path math op = true)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max) (h : Heap) :
    callFunction 30 p path math [.num x,.num y] h = answer op h x y := by
  unfold arithmetic at hm
  split at hm
  · rename_i file fn hr
    exact helper_call hr (of_decide_eq_true hm) hx hy h
  · contradiction

def inputs (form : Form) (a b : Value) : List Value :=
  match form with
  | .same => [a]
  | _ => [a,b]

theorem worker_run {c : Code} {form : Form} (good : c.ok p path form k l op = true)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max)
    {h : Heap} {a b : Value} (left : getField h a k = .ok (.num x))
    (right : match form with
      | .same => getField h a l = .ok (.num y)
      | .across => getField h b l = .ok (.num y)
      | .scalar => b = .num y) :
    callFunction (if form = .scalar then 36 else 37) p path c.name (inputs form a b) h =
      answer op h x y := by
  simp only [Code.ok, Code.ok.decidesFresh, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨fresh, shape⟩, first⟩, second⟩, hop⟩ := good
  have worker := resolved shape
  have one := Read.observer first
  have mathRun := helper_run hop hx hy h
  generalize answer op h x y = response at mathRun ⊢
  simp at fresh
  obtain ⟨⟨hab, hau, hav, hao⟩, ⟨hbu, hbv, hbo⟩, ⟨huv, huo⟩, hvo⟩ := fresh
  cases form with
  | scalar =>
    change b = .num y at right
    subst b
    have get := observe_call one h a x hx left 13
    simp only [↓reduceIte, inputs]
    rw [callFunction, worker]
    simp only [Code.body, Code.params, save, List.map]
    cases response <;> simp [execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, hab, hau, hao, hbu, hbo, huo,
      get, mathRun, bind, Except.bind, pure, Except.pure]
  | same | across =>
    simp only [Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or] at second
    have two := Read.observer second
    have get := observe_call one h a x hx left 14
    have get2 := observe_call two h _ y hy right 13
    simp only [reduceCtorEq, ↓reduceIte, inputs]
    rw [callFunction, worker]
    simp only [Code.body, Code.params, save, List.map]
    cases response <;> simp [execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, hab, hau, hav, hao, hbu, hbv,
      hbo, huv, huo, hvo, get, get2, mathRun, bind, Except.bind, pure, Except.pure]

end JsCore.RecordWorker
