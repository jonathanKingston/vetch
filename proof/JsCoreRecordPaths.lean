import JsCorePathGuard

/-! Resolve every call in a path read, including the parent observations.
    The suggested names carry no authority without the syntax checks. -/
namespace JsCore.RecordPaths
open JsCore.RecordGuard JsCore.RecordEntry JsCore.RecordSyntax JsCore.RecordWorker
open JsCore.Scalar JsCore.Sym

variable {p : Program} {path publicName : String} {s t : Layout} {op : Op}

def loadBody (v z k : Name) : List Stmt :=
  [.decl true [(z, some (.field (.var v) k))],
   .branch (.not (.and (.and (.bin .strictEq (.typeOf (.var z)) (.lit (.str "object")))
     (.not (.bin .strictEq (.var z) .null))) (.not (.isArray (.var z)))))
     (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block [])),
   .ret (some (.var z))]

def loads (r : Read) (p : Program) (path k : String) : Bool :=
  decide (r.arg ≠ r.tmp) && resolves p path r.name [r.arg] (loadBody r.arg r.tmp k)

theorem load_run {r : Read} {k : Name} (pass : loads r p path k = true) {h : Heap} {v : Value}
    {a : Nat} (found : getField h v k = .ok (.ref a)) (array : arrayValue h (.ref a) = false)
    (n : Nat) : callFunction (n+18) p path r.name [v] h = .ok (.ref a,h) := by
  simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at pass
  rw [callFunction, resolved pass.2]
  simp [loadBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7,
    execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_7, evalExpr.eq_14, evalExpr.eq_15,
    evalExpr.eq_16, evalExpr.eq_17, evalExpr.eq_6, evalExpr.eq_2, evalExpr.eq_5, evalExpr.eq_21,
    lookup, bindParams, pass.1, found, binary, Lit.value, typeName, array, bind, Except.bind,
    pure, Except.pure]

structure Tree where
  name : Name
  arg : Name
  a : Name
  x : Name
  b : Name
  y : Name
  out : Name
  left : Read
  first : Read
  right : Read
  last : Read
  math : Name

structure Route where
  flip : Bool
  first : Bool
  last : Bool

def Tree.body (c : Tree) : List Stmt :=
  [save c.a c.left.name [c.arg], save c.x c.first.name [c.a],
   save c.b c.right.name [c.arg], save c.y c.last.name [c.b],
   save c.out c.math [c.x,c.y], .ret (some (.var c.out))]

def Tree.valid (c : Tree) (p : Program) (path : String) (s t : Layout)
    (r : Route) (op : Op) : Bool :=
  decide [c.arg,c.a,c.x,c.b,c.y,c.out].Nodup && resolves p path c.name [c.arg] c.body &&
  loads c.left p path (key s r.flip) && c.first.ok p path (key t r.first) &&
  loads c.right p path (key s (!r.flip)) && c.last.ok p path (key t r.last) &&
  arithmetic p path c.math op

def storage (s t : Layout) (a b : Pair) : Heap :=
  [a.obj t,b.obj t, .record [(s.x,.ref 0),(s.y,.ref 1)]]

def arg (s t : Layout) (a b : Pair) : Input :=
  .record [(s.x,a.input t),(s.y,b.input t)]

def selectRow (a b : Pair) (flip : Bool) := if flip then b else a
def slot (flip : Bool) : Nat := if flip then 1 else 0

variable {c : Tree} {r : Route}

theorem run_worker (pass : c.valid p path s t r op = true) (a b : Pair) :
    callFunction 44 p path c.name [.ref 2] (storage s t a b) =
      answer op (storage s t a b) ((selectRow a b r.flip).read r.first)
        ((selectRow a b (!r.flip)).read r.last) := by
  simp only [Tree.valid, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨fresh, shape⟩, left⟩, x⟩, right⟩, y⟩, math⟩ := pass
  have parent (flip : Bool) :
      getField (storage s t a b) (.ref 2) (key s flip) = .ok (.ref (slot flip)) := by
    have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
    cases flip <;> simp [storage, getField, key, slot, List.lookup, ne]
  have inner (flip : Bool) : arrayValue (storage s t a b) (.ref (slot flip)) = false := by
    cases flip <;> rfl
  have child (flip side : Bool) :
      getField (storage s t a b) (.ref (slot flip)) (key t side) =
        .ok (.num ((selectRow a b flip).read side)) := by
    have ne : (t.y == t.x) = false := by simpa using Ne.symm t.different
    cases flip <;> cases side <;>
      simp [storage, getField, key, slot, selectRow, Pair.obj, Pair.read, List.lookup, ne]
  have range (row : Pair) (side : Bool) : 0 ≤ row.read side ∧ row.read side ≤ u32Max := by
    cases side
    · exact row.bx
    · exact row.by'
  have one := load_run left (parent _) (inner _) 21
  have two := observe_call (Read.observer x) _ _ _ (range _ _) (child r.flip _) 20
  have three := load_run right (parent _) (inner _) 19
  have four := observe_call (Read.observer y) _ _ _ (range _ _) (child (!r.flip) _) 18
  have mathRun := callFunction_lift (helper_run math
    (range (selectRow a b r.flip) r.first) (range (selectRow a b (!r.flip)) r.last)
    (storage s t a b)) (by unfold answer; split <;> simp) (show 30 ≤ 35 by decide)
  generalize answer op _ _ _ = result at mathRun ⊢
  simp at fresh
  obtain ⟨⟨ha,hx,hb,hy,ho⟩,⟨hax,hab,hay,hao⟩,⟨hxb,hxy,hxo⟩,⟨hby,hbo⟩,hyo⟩ := fresh
  rw [callFunction, resolved shape]
  cases result <;> simp [Tree.body, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13,
    execDecl.eq_3, execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams,
    ha,hx,hb,hy,ho,hax,hab,hay,hao,hxb,hxy,hxo,hby,hbo,hyo,one,two,three,four,mathRun,
    bind, Except.bind, pure, Except.pure]


/-- Recover candidate names from the parsed module. Execution only uses
    these names after re-resolving the complete bodies below. -/
structure Shell where
  name : Name
  a : Name
  b : Name
  v : Name
  decoder : GuardNames
  worker : Name

def shell? (p : Program) (path publicName : String) : Option Shell := do
  let m ← p.lookup path
  let (name,_) ← m.exports.find? (·.2 == publicName)
  let wrapper ← called p path name
  let a :: rest := wrapper.params | none
  let .decl _ [(v,some (.call decode _))] :: _ := wrapper.body | none
  let .ret (some (.call worker _)) ← wrapper.body.getLast? | none
  let dec ← called p path decode
  let [arg] := dec.params | none
  let .branch (.not test) _ _ :: _ := dec.body | none
  let bound ← helperName test
  let helper ← called p path bound
  let [guardArg] := helper.params | none
  return ⟨name,a,rest.headD "",v,⟨decode,arg,bound,guardArg⟩,worker⟩

def step? : Stmt → Option (Name × Name)
  | .decl _ [(x,some (.call f _))] => some (x,f)
  | _ => none

def suggest (p : Program) (path publicName : String) : Option (Shell × Tree) := do
  let e ← shell? p path publicName
  let f ← called p path e.worker
  let [arg] := f.params | none
  let [sa,sx,sb,sy,so,_] := f.body | none
  let (a,l) ← step? sa
  let (x,i) ← step? sx
  let (b,r) ← step? sb
  let (y,j) ← step? sy
  let (out,m) ← step? so
  return (e,⟨e.worker,arg,a,x,b,y,out,← readNames p path l,← readNames p path i,
    ← readNames p path r,← readNames p path j,m⟩)

def wrapper (e : Shell) (c : Tree) : List Stmt :=
  [save e.v e.decoder.name [e.a], .ret (some (.call c.name [.var e.v]))]

def check (p : Program) (path publicName : String) (s t : Layout) (r : Route)
    (op : Op) (e : Shell) (c : Tree) : Bool :=
  boundTo p path publicName e.name && decide (e.a ≠ e.v) &&
    resolves p path e.name [e.a] (wrapper e c) && PathGuard.decoder e.decoder p path s t &&
    c.valid p path s t r op

def validates (p : Program) (path publicName : String) (s t : Layout) (r : Route) (op : Op) :=
  (suggest p path publicName).any fun (e,c) => check p path publicName s t r op e c

theorem checked (pass : validates p path publicName s t r op = true) :
    ∃ e c, check p path publicName s t r op e c = true := by
  unfold validates at pass
  cases h : suggest p path publicName with
  | none => simp [h] at pass
  | some ec => exact ⟨ec.1,ec.2,by simpa [h] using pass⟩

theorem bound_call {entry : Name} (bound : boundTo p path publicName entry = true)
    (args : List Input) (n : Nat) :
    callExport n p path publicName args =
      callFunction n p path entry (allocateAll [] args).1 (allocateAll [] args).2 := by
  unfold boundTo at bound
  split at bound
  · contradiction
  · rename_i m hm
    rw [beq_iff_eq] at bound
    unfold callExport
    rw [hm]
    dsimp only
    rw [bound]

def accepted (s t : Layout) (args : List Input) : Bool :=
  let (vs,h) := allocateAll [] args
  PathGuard.accepts s t h (first vs)

theorem dispatch {e : Shell} (pass : check p path publicName s t r op e c = true)
    (args : List Input) :
    callExport 49 p path publicName args =
    if accepted s t args then
      callFunction 44 p path c.name [first (allocateAll [] args).1] (allocateAll [] args).2
    else .error .thrown := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨exported, fresh⟩, shape⟩, dec⟩, _⟩ := pass
  rw [bound_call exported, callFunction, resolved shape]
  have decode := PathGuard.run dec _ (first_ok [] args) (first_children [] args)
  unfold accepted
  generalize allocateAll [] args = input at decode ⊢
  obtain ⟨vs,h⟩ := input
  have normalize : bindParams [e.a] vs = [⟨e.a,false,first vs⟩] := by cases vs <;> rfl
  dsimp only at decode ⊢
  rw [normalize]
  by_cases hv : PathGuard.accepts s t h (first vs) = true <;>
    simp [wrapper, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, fresh, decode, hv,
      bind, Except.bind, pure, Except.pure]
  cases callFunction 44 p path c.name [first vs] h <;> rfl

theorem denies (pass : validates p path publicName s t r op = true)
    (args : List Input) (bad : accepted s t args = false) :
    callExport 49 p path publicName args = .error .thrown := by
  obtain ⟨_,_,ok⟩ := checked pass
  rw [dispatch ok, ite_eq_right (by simp [bad])]

theorem stable (pass : validates p path publicName s t r op = true) (a b : Pair) :
    callExport 49 p path publicName [arg s t a b] =
      answer op (storage s t a b) ((selectRow a b r.flip).read r.first)
        ((selectRow a b (!r.flip)).read r.last) := by
  have ok : accepted s t [arg s t a b] = true := by
    have ns : (s.y == s.x) = false := by simpa using Ne.symm s.different
    have nt : (t.y == t.x) = false := by simpa using Ne.symm t.different
    have wordOk (x : Int) (hx : 0 ≤ x ∧ x ≤ u32Max) : word (.num x) = true := by
      have bound : x ≤ 4294967295 := hx.2
      simp [word,hx.1,bound]
    change PathGuard.accepts s t (storage s t a b) (.ref 2) = true
    simp [PathGuard.accepts, PathGuard.item, valid, checkedField, storage, Pair.obj, List.lookup,
      ns, nt, wordOk _ a.bx, wordOk _ a.by', wordOk _ b.bx, wordOk _ b.by']
  obtain ⟨e,c,checkedName⟩ := checked pass
  rw [dispatch checkedName, ite_eq_left ok]
  simp only [check, Bool.and_eq_true] at checkedName
  exact run_worker checkedName.2 a b

end JsCore.RecordPaths
