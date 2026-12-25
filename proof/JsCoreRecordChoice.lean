import JsCoreRecordPaths

/-! A boolean controls which of two live word fields is read. A name
    or a branch label alone does not justify either observation. -/
namespace JsCore.RecordChoice
open JsCore.RecordGuard JsCore.RecordEntry JsCore.RecordWorker JsCore.RecordSyntax
open JsCore.Scalar

/-- A branch may be inlined, or may tail-call its original two-parameter helper. -/
structure Arm where
  name : Option Name
  a : Name
  b : Name
  out : Name
  field : Read

def Arm.body (a : Arm) : List Stmt :=
  [save a.out a.field.name [a.a], .ret (some (.var a.out))]

def Arm.branch (a : Arm) (x y : Name) : Stmt :=
  match a.name with
  | some fn => .block [.ret (some (.call fn [.var x,.var y]))]
  | none => .block a.body

def Arm.valid (a : Arm) (p : Program) (path k x y : String) : Bool :=
  decide [a.a,a.b,a.out].Nodup &&
  (match a.name with
   | some fn => resolves p path fn [a.a,a.b] a.body
   | none => decide (a.a = x ∧ a.b = y)) && a.field.ok p path k

def arm? (p : Program) (path x y : String) : Stmt → Option Arm
  | .block [.ret (some (.call n _))] => do
      let f ← called p path n
      let [a,b] := f.params | none
      let stmt :: _ := f.body | none
      let (out,reader) ← RecordPaths.step? stmt
      return ⟨some n,a,b,out,← readNames p path reader⟩
  | .block [stmt, .ret _] => do
      let (out,reader) ← RecordPaths.step? stmt
      return ⟨none,x,y,out,← readNames p path reader⟩
  | _ => none

structure Choice where
  e : RecordPaths.Shell
  arg : Name
  flag : Name
  yes : Arm
  no : Arm

def suggest (p : Program) (path publicName : String) : Option Choice := do
  let e ← RecordPaths.shell? p path publicName
  let f ← called p path e.worker
  let [a,b] := f.params | none
  let [.branch _ y (some n)] := f.body | none
  return ⟨e,a,b,← arm? p path a b y,← arm? p path a b n⟩

def worker (c : Choice) : List Stmt :=
  [.branch (.var c.flag) (c.yes.branch c.arg c.flag) (some (c.no.branch c.arg c.flag))]

def boundary (e : RecordPaths.Shell) : List Stmt :=
  [save e.v e.decoder.name [e.a],
   .branch (.bin .strictNe (.typeOf (.var e.b)) (.lit (.str "boolean")))
      (.block [.throw (.newError .typeError [.lit (.str "Expected a Rust bool")])]) none,
   .ret (some (.call e.worker [.var e.v,.var e.b]))]

def check (p : Program) (path publicName : String) (s : Layout) (yes no : Bool) (c : Choice) :=
  boundTo p path publicName c.e.name && decide [c.e.a,c.e.b,c.e.v].Nodup &&
  resolves p path c.e.name [c.e.a,c.e.b] (boundary c.e) && c.e.decoder.ok p path s &&
  decide (c.arg ≠ c.flag) && resolves p path c.e.worker [c.arg,c.flag] (worker c) &&
  c.yes.valid p path (key s yes) c.arg c.flag && c.no.valid p path (key s no) c.arg c.flag

def validates (p : Program) (path publicName : String) (s : Layout) (yes no : Bool) :=
  (suggest p path publicName).any (check p path publicName s yes no)

variable {p : Program} {path publicName : String} {s : Layout} {c : Choice} {yes no : Bool}

theorem checked (pass : validates p path publicName s yes no = true) :
    ∃ c, check p path publicName s yes no c = true := by
  unfold validates at pass
  cases h : suggest p path publicName with
  | none => simp [h] at pass
  | some choice => exact ⟨choice,by simpa [h] using pass⟩

theorem field_run {field : Read} {which : Bool} (obs : field.ok p path (key s which) = true)
    (r : Pair) (n : Nat) :
    callFunction (n+18) p path field.name [.ref 0] [r.obj s] =
      .ok (.num (r.read which),[r.obj s]) := by
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  have got : getField [r.obj s] (.ref 0) (key s which) = .ok (.num (r.read which)) := by
    cases which <;> simp [Pair.obj,Pair.read,getField,List.lookup,ne,key]
  have range : 0 ≤ r.read which ∧ r.read which ≤ u32Max := by
    cases which
    · exact r.bx
    · exact r.by'
  exact observe_call (Read.observer obs) _ _ _ range got n

theorem helper_run {a : Arm} {which : Bool} {fn : Name}
    (pass : (decide [a.a,a.b,a.out].Nodup && resolves p path fn [a.a,a.b] a.body &&
      a.field.ok p path (key s which)) = true)
    (r : Pair) (b : Bool) :
    callFunction 29 p path fn [.ref 0,.bool b] [r.obj s] =
      .ok (.num (r.read which),[r.obj s]) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨fresh,shape⟩, obs⟩ := pass
  have read := field_run obs r 6
  rw [callFunction, resolved shape]
  simp at fresh
  simp [Arm.body, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
    evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, fresh.1.2, fresh.2,
    read, bind, Except.bind, pure, Except.pure]

theorem arm_run {a : Arm} {which : Bool} {x y : Name}
    (pass : a.valid p path (key s which) x y = true) (fresh : x ≠ y) (r : Pair) (b : Bool) :
    execStmt 33 p path (bindParams [x,y] [.ref 0,.bool b]) [r.obj s] (a.branch x y) =
      .ok (.ret (.num (r.read which)),bindParams [x,y] [.ref 0,.bool b],[r.obj s]) := by
  unfold Arm.valid at pass
  cases form : a.name with
  | some fn =>
    rw [form] at pass
    have run := helper_run (a := a) (s := s) (which := which) (fn := fn) pass r b
    simp [Arm.branch, form,execStmt.eq_6,execList.eq_3,execStmt.eq_13,evalExpr.eq_10,evalExpr.eq_6,
      evalList, lookup, bindParams, fresh, run, bind, Except.bind, pure, Except.pure]
  | none =>
    simp only [form, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨⟨distinct,ax,by'⟩,obs⟩ := pass
    subst x y
    have read := field_run obs r 10
    simp at distinct
    simp [Arm.branch, form,Arm.body,save,execStmt.eq_6,execList.eq_3,execStmt.eq_2,execStmt.eq_13,
      execDecl.eq_3,execDecl.eq_2,evalExpr.eq_10,evalExpr.eq_6,evalList,lookup,bindParams,
      distinct.1.2,distinct.2,read,bind,Except.bind,pure,Except.pure]

theorem worker_run (pass : check p path publicName s yes no c = true) (r : Pair) (b : Bool) :
    callFunction 36 p path c.e.worker [.ref 0,.bool b] [r.obj s] =
      .ok (.num (r.read (if b then yes else no)),[r.obj s]) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,fresh⟩,shape⟩,y⟩,n⟩ := pass
  rw [callFunction,resolved shape]
  have yr := arm_run y fresh r true
  have nr := arm_run n fresh r false
  simp only [bindParams] at yr nr
  cases b <;> simp [worker,execList.eq_3,execStmt.eq_7,evalExpr.eq_6,lookup,bindParams,fresh,yr,nr,
    bind,Except.bind,pure,Except.pure]

def flag : Value → Bool
  | .bool _ => true
  | _ => false

def accepted (s : Layout) (args : List Input) :=
  let (vs,h) := allocateAll [] args
  valid s h (first vs) && flag (second vs)

theorem dispatch (pass : check p path publicName s yes no c = true) (args : List Input) :
    callExport 42 p path publicName args =
    if accepted s args then
      callFunction 36 p path c.e.worker [first (allocateAll [] args).1,second (allocateAll [] args).1]
        (allocateAll [] args).2
    else .error .thrown := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨exported,fresh⟩,shape⟩,decoder⟩,_⟩,_⟩,_⟩,_⟩ := pass
  rw [RecordPaths.bound_call exported,callFunction,resolved shape]
  have decode := decode_call (GuardNames.decoder decoder) _ _ (first_ok [] args) 9
  unfold accepted
  generalize allocateAll [] args = input at decode ⊢
  obtain ⟨vs,h⟩ := input
  have normalize : bindParams [c.e.a,c.e.b] vs =
      [⟨c.e.a,false,first vs⟩,⟨c.e.b,false,second vs⟩] := by
    rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  dsimp only at decode ⊢
  rw [normalize]
  have go (a b : Value) (hd : callFunction 37 p path c.e.decoder.name [a] h =
      if valid s h a then .ok (a,h) else .error .thrown) :
      callFunction 42 p path c.e.name [a,b] h =
        if valid s h a && flag b then callFunction 36 p path c.e.worker [a,b] h
        else .error .thrown := by
    rw [callFunction,resolved shape]
    simp at fresh
    obtain ⟨⟨ab,av⟩,bv⟩ := fresh
    by_cases hv : valid s h a = true
    · cases b <;>
        simp [boundary,save,execList,execStmt,execDecl,evalExpr,evalList,lookup,bindParams,ab,av,bv,
          hd,hv,flag,binary,Lit.value,typeName,bind,Except.bind,pure,Except.pure]
      rename_i bit
      cases callFunction 36 p path c.e.worker [a,.bool bit] h <;> rfl
    · simp [boundary,save,execList.eq_3,execStmt.eq_2,execDecl.eq_3,evalExpr.eq_10,
        evalExpr.eq_6,evalList,lookup,bindParams,av,bv,hd,hv,bind,Except.bind,pure,Except.pure]
  have dispatch := go _ (second vs) decode
  rw [callFunction,resolved shape] at dispatch
  exact dispatch

theorem denies (pass : validates p path publicName s yes no = true)
    (args : List Input) (bad : accepted s args = false) :
    callExport 42 p path publicName args = .error .thrown := by
  obtain ⟨_,ok⟩ := checked pass
  rw [dispatch ok,ite_eq_right (by simp [bad])]

theorem stable (pass : validates p path publicName s yes no = true) (r : Pair) (b : Bool) :
    callExport 42 p path publicName [r.input s,.bool b] =
      .ok (.num (r.read (if b then yes else no)),[r.obj s]) := by
  obtain ⟨_,ok⟩ := checked pass
  have good : accepted s [r.input s,.bool b] = true := both s r r .same
  rw [dispatch ok,ite_eq_left good]
  exact worker_run ok r b

end JsCore.RecordChoice

/-! A single projected word has the same decoder and observation as a
    conditional projection. Its worker has only one parameter and must
    return precisely the observation, with no intervening operations. -/
namespace JsCore.RecordProjection
open JsCore.RecordGuard JsCore.RecordEntry JsCore.RecordWorker JsCore.RecordSyntax

structure Code where
  e : RecordPaths.Shell
  arg : Name
  out : Name
  field : Read

def suggest (p : Program) (path publicName : String) : Option Code := do
  let e ← RecordPaths.shell? p path publicName
  let f ← called p path e.worker
  let [arg] := f.params | none
  let [stmt,_] := f.body | none
  let (out,reader) ← RecordPaths.step? stmt
  return ⟨e,arg,out,← readNames p path reader⟩

def boundary (e : RecordPaths.Shell) : List Stmt :=
  [save e.v e.decoder.name [e.a], .ret (some (.call e.worker [.var e.v]))]

def worker (c : Code) : List Stmt :=
  [save c.out c.field.name [c.arg], .ret (some (.var c.out))]

def check (p : Program) (path publicName : String) (s : Layout) (which : Bool) (c : Code) :=
  boundTo p path publicName c.e.name && decide (c.e.a ≠ c.e.v) &&
  resolves p path c.e.name [c.e.a] (boundary c.e) && c.e.decoder.ok p path s &&
  decide (c.arg ≠ c.out) && resolves p path c.e.worker [c.arg] (worker c) &&
  c.field.ok p path (key s which)

def validates (p : Program) (path publicName : String) (s : Layout) (which : Bool) :=
  (suggest p path publicName).any (check p path publicName s which)

variable {p : Program} {path publicName : String} {s : Layout} {c : Code} {which : Bool}

private theorem checked (pass : validates p path publicName s which = true) :
    ∃ c, check p path publicName s which c = true := by
  unfold validates at pass
  cases h : suggest p path publicName with
  | none => simp [h] at pass
  | some code => exact ⟨code,by simpa [h] using pass⟩

private theorem worker_run (pass : check p path publicName s which c = true) (r : Pair) :
    callFunction 37 p path c.e.worker [.ref 0] [r.obj s] =
      .ok (.num (r.read which),[r.obj s]) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,fresh⟩,shape⟩,obs⟩ := pass
  have read := RecordChoice.field_run obs r 14
  rw [callFunction, resolved shape]
  simp [worker, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
    evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, fresh, read,
    bind, Except.bind, pure, Except.pure]

private theorem dispatch (pass : check p path publicName s which c = true) (args : List Input) :
    callExport 42 p path publicName args =
    if accepted s .same args then
      callFunction 37 p path c.e.worker [first (allocateAll [] args).1] (allocateAll [] args).2
    else .error .thrown := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨exported,fresh⟩,shape⟩,decoder⟩,_⟩,_⟩,_⟩ := pass
  rw [RecordPaths.bound_call exported,callFunction,resolved shape]
  have decode := decode_call (GuardNames.decoder decoder) _ _ (first_ok [] args) 9
  unfold accepted
  generalize allocateAll [] args = input at decode ⊢
  obtain ⟨vs,h⟩ := input
  have normalize : bindParams [c.e.a] vs = [⟨c.e.a,false,first vs⟩] := by cases vs <;> rfl
  dsimp only at decode ⊢
  rw [normalize]
  by_cases hv : valid s h (first vs) = true <;>
    simp [boundary, permits, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3,
      execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, fresh, decode, hv,
      bind, Except.bind, pure, Except.pure]
  cases callFunction 37 p path c.e.worker [first vs] h <;> rfl

theorem denies (pass : validates p path publicName s which = true)
    (args : List Input) (bad : accepted s .same args = false) :
    callExport 42 p path publicName args = .error .thrown := by
  obtain ⟨_,ok⟩ := checked pass
  rw [dispatch ok, ite_eq_right (by simp [bad])]

theorem stable (pass : validates p path publicName s which = true) (r : Pair) :
    callExport 42 p path publicName [r.input s] = .ok (.num (r.read which),[r.obj s]) := by
  obtain ⟨_,ok⟩ := checked pass
  have good : accepted s .same [r.input s] = true := both s r r .same
  rw [dispatch ok,ite_eq_left good]
  exact worker_run ok r

end JsCore.RecordProjection
