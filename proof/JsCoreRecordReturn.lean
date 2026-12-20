import JsCoreStoreStable

/-! A pure return can transfer, rebuild or discard a two-word record.
    Check the no-write workers independently of the live store ABI. -/
namespace JsCore.RecordReturn
open RecordGuard RecordSyntax RecordWorker Scalar Sym
open RecordEntry (first second first_ok second_ok boundTo Pair GuardNames)

inductive Kind where
  | fresh | argument | transfer
  deriving DecidableEq, Repr

def Kind.form : Kind → Form
  | .fresh | .transfer => .same
  | .argument => .scalar

structure Build where
  encode : Name
  slot : Name
  first : Read
  second : Read
  u : Name
  v : Name
  out : Name

def Build.pack (b : Build) (arg : Name) : List Stmt :=
  [save b.u b.first.name [arg],save b.v b.second.name [arg],
   .decl true [(b.out,some (.object .dense [("0",.var b.u),("1",.var b.v)]))],
   .ret (some (.var b.out))]

def Build.object (b : Build) (s : Layout) : List Stmt :=
  [.ret (some (.object .record [(s.x,.field (.var b.slot) "0"),(s.y,.field (.var b.slot) "1")]))]

structure Code where
  name : Name
  a : Name
  b : Name
  u : Name
  decoder : GuardNames
  worker : Name
  x : Name
  y : Name
  result : Option Build

def Code.body (c : Code) (kind : Kind) : List Stmt :=
  let start := save c.u c.decoder.name [c.a]
  match c.result with
  | none => match kind with
    | .transfer => [start,.ret (some (.call c.worker [.var c.u]))]
    | _ => [start,RecordEntry.guardWord c.b,.ret (some (.call c.worker [.var c.u,.var c.b]))]
  | some r => [start,.ret (some (.call r.encode [.call c.worker [.var c.u]]))]

def Code.check (c : Code) (p : Program) (path name : String) (s : Layout) (kind : Kind) : Bool :=
  boundTo p path name c.name && decide [c.a,c.b,c.u].Nodup &&
  resolves p path c.name (Store.params c.a c.b kind.form) (c.body kind) && c.decoder.ok p path s &&
  match kind,c.result with
  | .transfer,none => resolves p path c.worker [c.x] [.ret (some (.var c.x))]
  | .argument,none => decide (c.x ≠ c.y) &&
    resolves p path c.worker [c.x,c.y] [.ret (some (.var c.y))]
  | .fresh,some r => decide [c.x,r.u,r.v,r.out].Nodup &&
    resolves p path c.worker [c.x] (r.pack c.x) &&
    resolves p path r.encode [r.slot] (r.object s) &&
    r.first.ok p path s.y && r.second.ok p path s.x
  | _,_ => false

private def get (p : Program) (path name : Name) : Option Function :=
  (resolve p (p.length+1) path name).map Prod.snd

private def read (p : Program) (path name : Name) : Option Read := do
  let f ← get p path name
  let [arg] := f.params | none
  let .decl _ [(tmp,_)] :: _ := f.body | none
  return ⟨name,arg,tmp⟩

def suggest (p : Program) (path publicName : String) (kind : Kind) : Option Code := do
  let m ← p.lookup path
  let (name,_) ← m.exports.find? (·.2 == publicName)
  let e ← get p path name
  let a :: rest := e.params | none
  let .decl _ [(u,some (.call decode _))] :: _ := e.body | none
  let d ← get p path decode
  let [arg] := d.params | none
  let .branch (.not (.and _ (.call g _))) _ _ :: _ := d.body | none
  let bound ← get p path g
  let [v] := bound.params | none
  let decoder : GuardNames := ⟨decode,arg,g,v⟩
  let .ret (some (.call target args)) ← e.body.getLast? | none
  match kind with
  | .transfer =>
    let w ← get p path target
    let [x] := w.params | none
    return ⟨name,a,"",u,decoder,target,x,"",none⟩
  | .argument =>
    let w ← get p path target
    let [x,y] := w.params | none
    return ⟨name,a,rest.headD "",u,decoder,target,x,y,none⟩
  | .fresh =>
    let [.call worker _] := args | none
    let f ← get p path target
    let [slot] := f.params | none
    let w ← get p path worker
    let [x] := w.params | none
    let .decl _ [(l,some (.call lhs _))] :: .decl _ [(r,some (.call rhs _))] ::
      .decl _ [(out,_)] :: _ := w.body | none
    let first ← read p path lhs
    let second ← read p path rhs
    return ⟨name,a,"",u,decoder,worker,x,"",some ⟨target,slot,first,second,l,r,out⟩⟩

def validates (p : Program) (path name : String) (s : Layout) (kind : Kind) : Bool :=
  match suggest p path name kind with
  | none => false
  | some c => c.check p path name s kind

variable {p : Program} {path name : String} {s : Layout} {kind : Kind} {c : Code}

private theorem valid_code (pass : validates p path name s kind = true) :
    ∃ c : Code, c.check p path name s kind = true := by
  unfold validates at pass
  split at pass
  · contradiction
  · exact ⟨_,pass⟩

def evaluate (p : Program) (path : String) (c : Code) (kind : Kind) (a b : Value) (h : Heap) :
    Except Fault (Value × Heap) :=
  match c.result with
  | none => match kind with
    | .transfer => callFunction 37 p path c.worker [a] h
    | _ => callFunction 36 p path c.worker [a,b] h
  | some r => do
      let (value,heap) ← callFunction 35 p path c.worker [a] h
      callFunction 37 p path r.encode [value] heap

theorem wrapper (pass : c.check p path name s kind = true)
    (h : Heap) (a b : Value) (ha : supported h a) :
    callFunction 42 p path c.name (inputs kind.form a b) h =
      if RecordEntry.permits s h kind.form a b then evaluate p path c kind a b h
      else .error .thrown := by
  simp only [Code.check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,fresh⟩,shape⟩,good⟩,work⟩ := pass
  have entry := resolved shape
  have decode := GuardNames.decoder good
  simp at fresh
  obtain ⟨⟨hab,hau⟩,hbu⟩ := fresh
  have fst := decode_call decode h a ha 9
  cases kind with
  | transfer =>
    cases hr : c.result with
    | some _ => simp [hr] at work
    | none =>
      simp only [Kind.form, inputs, RecordEntry.permits, Bool.and_true]
      rw [callFunction, entry]
      cases hv : valid s h a <;>
        simp [Code.body, Store.params, save, Kind.form, hr, evaluate, execList.eq_3, execStmt.eq_2,
          execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList,
          lookup, bindParams, hau, fst, hv, bind, Except.bind, pure, Except.pure]
      cases callFunction 37 p path c.worker [a] h <;> rfl
  | argument =>
    cases hr : c.result with
    | some _ => simp [hr] at work
    | none =>
      have look : lookup [⟨c.a,false,a⟩,⟨c.b,false,b⟩,⟨c.u,true,a⟩] c.b = .ok b := by
        simp [lookup,hab]
      have snd := RecordEntry.word_run (p := p) (path := path) look h
      simp only [Kind.form, inputs, RecordEntry.permits]
      rw [callFunction, entry]
      rcases Bool.eq_false_or_eq_true (valid s h a) with hv | hv <;>
        rcases Bool.eq_false_or_eq_true (okTy h b .u32) with hw | hw <;>
        simp [Code.body, Store.params, save, Kind.form, hr, evaluate, execList.eq_3, execStmt.eq_2,
          execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList,
          lookup, bindParams, hab, hau, hbu, fst, snd, hv, hw, bind, Except.bind, pure, Except.pure]
      cases callFunction 36 p path c.worker [a,b] h <;> rfl
  | fresh =>
    cases hr : c.result with
    | none => simp [hr] at work
    | some r =>
      simp only [Kind.form, inputs, RecordEntry.permits, Bool.and_true]
      rw [callFunction, entry]
      cases hv : valid s h a <;>
        simp [Code.body, Store.params, save, Kind.form, hr, evaluate, execList.eq_3, execStmt.eq_2,
          execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList,
          lookup, bindParams, hau, fst, hv, bind, Except.bind, pure, Except.pure]
      cases callFunction 35 p path c.worker [a] h with
      | error _ => rfl
      | ok pair =>
        obtain ⟨v,h'⟩ := pair
        simp only
        cases callFunction 37 p path r.encode [v] h' <;> rfl

theorem dispatch (pass : c.check p path name s kind = true) (args : List Input)
    {vs : List Value} {h : Heap} (allocated : allocateAll [] args = (vs,h)) :
    callExport 42 p path name args =
      if RecordEntry.permits s h kind.form (first vs) (second vs) then
        evaluate p path c kind (first vs) (second vs) h
      else .error .thrown := by
  have normalize : callFunction 42 p path c.name vs h =
      callFunction 42 p path c.name (inputs kind.form (first vs) (second vs)) h := by
    simp only [Code.check, Bool.and_eq_true] at pass
    have entry := resolved pass.1.1.2
    cases kind <;> simp only [callFunction.eq_2, entry] <;>
      rcases vs with _ | ⟨a, _ | ⟨b, more⟩⟩ <;> rfl
  have link := pass
  simp only [Code.check, Bool.and_eq_true] at link
  have found := link.1.1.1.1
  unfold boundTo at found
  split at found
  · contradiction
  · rename_i m hm
    rw [beq_iff_eq] at found
    have ha := first_ok [] args
    rw [allocated] at ha
    unfold callExport
    rw [hm]
    dsimp only
    rw [found, allocated]
    exact normalize.trans (wrapper pass h _ _ ha)

theorem denies (pass : validates p path name s kind = true)
    (args : List Input) (bad : RecordEntry.accepted s kind.form args = false) :
    callExport 42 p path name args = .error .thrown := by
  obtain ⟨_,ok⟩ := valid_code pass
  rw [dispatch ok args rfl]
  simp only [RecordEntry.accepted] at bad
  simp [bad]

/-- A direct move returns the original reference with the heap unchanged. -/
theorem stable_transfer (pass : validates p path name s .transfer = true) (a : Pair) :
    callExport 42 p path name [a.input s] = .ok (.ref 0,[a.obj s]) := by
  obtain ⟨c,ok⟩ := valid_code pass
  rw [dispatch ok _ (vs := [.ref 0]) (h := [a.obj s]) rfl]
  have good := RecordEntry.both s a a .same
  change RecordEntry.permits s [a.obj s] .same (first [.ref 0]) (second [.ref 0]) = true at good
  simp only [Kind.form, good, ↓reduceIte]
  simp only [Code.check, Bool.and_eq_true] at ok
  have work := ok.2
  cases hr : c.result with
  | some _ => simp [hr] at work
  | none =>
    simp only [hr] at work
    unfold evaluate
    rw [hr]
    simp only
    rw [callFunction, resolved work]
    simp [execList.eq_3, execStmt.eq_13, evalExpr.eq_6, first, lookup,
      bindParams, bind, Except.bind, pure, Except.pure]

theorem stable_argument (pass : validates p path name s .argument = true) (a b : Pair) :
    callExport 42 p path name [a.input s,.num b.x] = .ok (.num b.x,[a.obj s]) := by
  obtain ⟨c,ok⟩ := valid_code pass
  rw [dispatch ok _ (vs := [.ref 0,.num b.x]) (h := [a.obj s]) rfl]
  have good := RecordEntry.both s a b .scalar
  change RecordEntry.permits s [a.obj s] .scalar (first [.ref 0,.num b.x])
    (second [.ref 0,.num b.x]) = true at good
  simp only [Kind.form, good, ↓reduceIte]
  simp only [Code.check, Bool.and_eq_true] at ok
  have work := ok.2
  cases hr : c.result with
  | some _ => simp [hr] at work
  | none =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at work
    unfold evaluate
    rw [hr]
    simp only
    rw [callFunction, resolved work.2]
    simp [execList.eq_3, execStmt.eq_13, evalExpr.eq_6, first, second, lookup,
      bindParams, work.1, bind, Except.bind, pure, Except.pure]

def packed (a : Pair) : Obj := .dense [("0",.num a.y),("1",.num a.x)]

theorem stable_fresh (pass : validates p path name s .fresh = true) (a : Pair) :
    callExport 42 p path name [a.input s] =
      .ok (.ref 2,[a.obj s,packed a,(Store.swap a).obj s]) := by
  obtain ⟨c,ok⟩ := valid_code pass
  rw [dispatch ok _ (vs := [.ref 0]) (h := [a.obj s]) rfl]
  have good := RecordEntry.both s a a .same
  change RecordEntry.permits s [a.obj s] .same (first [.ref 0]) (second [.ref 0]) = true at good
  simp only [Kind.form, good, ↓reduceIte]
  simp only [Code.check, Bool.and_eq_true] at ok
  have work := ok.2
  cases hr : c.result with
  | none => simp [hr] at work
  | some r =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at work
    obtain ⟨⟨⟨⟨fresh,body⟩,enc⟩,left⟩,right⟩ := work
    have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
    have one := observe_call (Read.observer left) [a.obj s] (.ref 0) a.y a.by'
      (by simp [Pair.obj, getField, List.lookup, ne]) 12
    have two := observe_call (Read.observer right) [a.obj s] (.ref 0) a.x a.bx
      (by simp [Pair.obj, getField, List.lookup]) 11
    simp at fresh
    obtain ⟨⟨hxu,hxv,hxo⟩,⟨huv,huo⟩,hvo⟩ := fresh
    have kernel : callFunction 35 p path c.worker [.ref 0] [a.obj s] =
        .ok (.ref 1,[a.obj s,packed a]) := by
      rw [callFunction, resolved body]
      simp [Build.pack, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3,
        execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalExpr.eq_9, evalList, evalFields,
        bindParams, lookup, hxu, hxv, hxo, huv, huo, hvo, one, two, packed, ObjectKind.make,
        bind, Except.bind, pure, Except.pure]
    simp [evaluate, hr, first, kernel, bind, Except.bind]
    rw [callFunction, resolved enc]
    simp [Build.object, execList.eq_3, execStmt.eq_13, evalExpr.eq_9, evalExpr.eq_7,
      evalExpr.eq_6, evalFields, lookup, bindParams, getField, packed, List.lookup,
      ObjectKind.make, Pair.obj, Store.swap, bind, Except.bind, pure, Except.pure]

end JsCore.RecordReturn
