import JsCoreStoreEntry

/-! Check the store worker in the parsed JavaScript. The hints recover names
    only. Resolution, operand order, guards, projections, assignments and
    the result are compared to the complete expected body. -/
namespace JsCore.Store
open RecordGuard RecordSyntax RecordWorker Scalar Sym

inductive Edit where
  | put | reload | toggle | copy | exchange (reverse : Bool)
  deriving Repr, DecidableEq

def Edit.form : Edit → Form
  | .put | .reload => .scalar
  | .copy => .across
  | _ => .same

def Edit.layout : Edit → Tail
  | .toggle | .copy => .flag
  | _ => .word

structure Worker where
  a : Name
  b : Name
  u : Name
  v : Name
  w : Name
  x : Name
  y : Name
  z : Name
  r : Name

def saveAs (n : Name) (value : Expr) : Stmt := .decl true [(n,some value)]
def put (a k v : Name) : Stmt := .assign (.field (.var a) k) .set (.var v)
def readInto (u a k : Name) : Stmt := saveAs u (.field (.var a) k)
def guardFlag (v : Name) : Stmt :=
  .branch (.bin .strictNe (.typeOf (.var v)) (.lit (.str "boolean")))
    (.block [.throw (.newError .typeError [.lit (.str "Expected a Rust bool")])]) none

def Worker.body (c : Worker) (s : Layout) : Edit → List Stmt
  | .put => [put c.a s.x c.b, saveAs c.u .undef, saveAs c.v .undef, .ret (some (.var c.v))]
  | .reload =>
    [put c.a s.x c.b, saveAs c.u .undef, readInto c.v c.a s.x,
      RecordEntry.guardWord c.v, saveAs c.w (.var c.v), .ret (some (.var c.w))]
  | .toggle =>
    [readInto c.u c.a s.y, guardFlag c.u, saveAs c.v (.var c.u),
      saveAs c.w (.bin .strictEq (.var c.v) (.bool false)), put c.a s.y c.w,
      saveAs c.x .undef, saveAs c.y .undef, .ret (some (.var c.y))]
  | .copy =>
    [readInto c.u c.b s.x, RecordEntry.guardWord c.u, saveAs c.v (.var c.u),
      put c.a s.x c.v, saveAs c.w .undef, saveAs c.x .undef, .ret (some (.var c.x))]
  | .exchange reverse =>
    let first := RecordEntry.key s reverse
    let second := RecordEntry.key s (!reverse)
    [readInto c.u c.a first, RecordEntry.guardWord c.u, saveAs c.v (.var c.u),
      readInto c.w c.a second, RecordEntry.guardWord c.w, saveAs c.x (.var c.w),
      put c.a first c.x, saveAs c.y .undef, put c.a second c.v,
      saveAs c.z .undef, saveAs c.r .undef, .ret (some (.var c.r))]

def Worker.names (c : Worker) : Edit → List Name
  | .put => [c.a,c.b,c.u,c.v]
  | .reload => [c.a,c.b,c.u,c.v,c.w]
  | .toggle => [c.a,c.u,c.v,c.w,c.x,c.y]
  | .copy => [c.a,c.b,c.u,c.v,c.w,c.x]
  | .exchange _ => [c.a,c.u,c.v,c.w,c.x,c.y,c.z,c.r]

def Worker.check (c : Worker) (p : Program) (path worker : String) (s : Layout) (edit : Edit) : Bool :=
  decide (c.names edit).Nodup &&
  resolves p path worker (params c.a c.b edit.form) (c.body s edit)

structure Binding where
  entry : Entry
  code : Worker

def Binding.check (b : Binding) (p : Program) (path exportName : String) (s : Layout)
    (edit : Edit) : Bool :=
  b.entry.check p path exportName s edit.layout edit.form &&
  b.code.check p path b.entry.worker s edit

def suggest (p : Program) (path exportName : String) : Option Binding := do
  let m ← p.lookup path
  let (name,_) ← m.exports.find? (·.2 == exportName)
  let (_,e) ← resolve p (p.length+1) path name
  let a :: other := e.params | none
  let .ret (some (.call worker _)) ← e.body.getLast? | none
  let guardName := match e.body[1]? with
    | some (Stmt.eval (.call g _)) => g
    | _ => ""
  let (_,f) ← resolve p (p.length+1) path worker
  let arg :: rest := f.params | none
  let names := f.body.filterMap fun st => match st with
    | .decl true [(v,_)] => some v
    | _ => none
  let slot := fun (i : Nat) => names[i]?.getD ""
  return ⟨⟨name,a,other.headD "",guardName,worker⟩,
    ⟨arg,rest.headD "",slot 0,slot 1,slot 2,slot 3,slot 4,slot 5,slot 6⟩⟩

def validates (p : Program) (path exportName : String) (s : Layout) (edit : Edit) : Bool :=
  match suggest p path exportName with
  | none => false
  | some b => b.check p path exportName s edit

variable {p : Program} {path exportName worker : String} {c : Worker} {s : Layout} {edit : Edit}

theorem checked (pass : validates p path exportName s edit = true) :
    ∃ b : Binding, b.entry.check p path exportName s edit.layout edit.form = true ∧
      b.code.check p path b.entry.worker s edit = true := by
  unfold validates at pass
  split at pass
  · contradiction
  · exact ⟨_,(Bool.and_eq_true _ _).mp pass⟩

theorem denies (pass : validates p path exportName s edit = true)
    (args : List Input) (bad : accepted s edit.layout edit.form args = false) :
    callExport 44 p path exportName args = .error .thrown := by
  obtain ⟨_,ok,_⟩ := checked pass
  exact rejects ok args bad

private theorem guard_word {ls : Locals} {q : Name} {n : Int} {f : Nat}
    (hf : 28 ≤ f) (hl : lookup ls q = .ok (.num n)) (good : 0 ≤ n ∧ n ≤ u32Max) (h : Heap) :
    execStmt f p path ls h (RecordEntry.guardWord q) = .ok (.next,ls,h) := by
  have ty : guardTy? ⟨"",[q],[RecordEntry.guardWord q]⟩ = some .u32 := by
    simp [guardTy?, RecordEntry.guardWord, isThrow]
    rfl
  have g := guard_stmt (p := p) (path := path) ty hl h
  simp [okTy, good] at g
  exact execStmt_lift g ok_ne_fuel hf

theorem worker_put (ok : c.check p path worker s .put = true)
    (h h' : Heap) (a b : Value) (write : setField h a s.x b = .ok h') :
    callFunction 38 p path worker [a,b] h = .ok (.undef,h') := by
  simp only [Worker.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fresh,shape⟩ := ok
  rw [callFunction, resolved shape]
  simp [Worker.names] at fresh
  obtain ⟨⟨hab,hau,hav⟩,⟨hbu,hbv⟩,huv⟩ := fresh
  simp [Worker.body, Edit.form, params, put, saveAs, execList.eq_3, execStmt.eq_2,
    execStmt.eq_4, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_6,
    evalExpr.eq_4, lookup, bindParams, hab, hau, hav, hbu, hbv, huv, write, combine,
    bind, Except.bind, pure, Except.pure]

theorem worker_reload (ok : c.check p path worker s .reload = true)
    (h h' : Heap) (a : Value) (n : Int) (good : 0 ≤ n ∧ n ≤ u32Max)
    (write : setField h a s.x (.num n) = .ok h') (read : getField h' a s.x = .ok (.num n)) :
    callFunction 38 p path worker [a,.num n] h = .ok (.num n,h') := by
  simp only [Worker.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fresh,shape⟩ := ok
  rw [callFunction, resolved shape]
  simp [Worker.names] at fresh
  obtain ⟨⟨hab,hau,hav,haw⟩,⟨hbu,hbv,hbw⟩,⟨huv,huw⟩,hvw⟩ := fresh
  have look : lookup [⟨c.a,false,a⟩,⟨c.b,false,.num n⟩,⟨c.u,true,.undef⟩,⟨c.v,true,.num n⟩]
      c.v = .ok (.num n) := by simp [lookup,hav,hbv,huv]
  have g := guard_word (p := p) (path := path) (f := 33) (by decide) look good h'
  simp [Worker.body, Edit.form, params, put, readInto, saveAs, execList.eq_3, execStmt.eq_2,
    execStmt.eq_4, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_6,
    evalExpr.eq_4, evalExpr.eq_7, lookup, bindParams, hab, hau, hav, haw, hbu, hbv, hbw,
    huv, huw, hvw, write, read, combine, g, bind, Except.bind, pure, Except.pure]

theorem worker_copy (ok : c.check p path worker s .copy = true)
    (h h' : Heap) (a b : Value) (n : Int) (good : 0 ≤ n ∧ n ≤ u32Max)
    (read : getField h b s.x = .ok (.num n)) (write : setField h a s.x (.num n) = .ok h') :
    callFunction 38 p path worker [a,b] h = .ok (.undef,h') := by
  simp only [Worker.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fresh,shape⟩ := ok
  rw [callFunction, resolved shape]
  simp [Worker.names] at fresh
  obtain ⟨⟨hab,hau,hav,haw,hax⟩,⟨hbu,hbv,hbw,hbx⟩,⟨huv,huw,hux⟩,⟨hvw,hvx⟩,hwx⟩ := fresh
  have look : lookup [⟨c.a,false,a⟩,⟨c.b,false,b⟩,⟨c.u,true,.num n⟩] c.u =
      .ok (.num n) := by simp [lookup,hau,hbu]
  have g := guard_word (p := p) (path := path) (f := 35) (by decide) look good h
  simp [Worker.body, Edit.form, params, put, readInto, saveAs, execList.eq_3, execStmt.eq_2,
    execStmt.eq_4, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_6,
    evalExpr.eq_4, evalExpr.eq_7, lookup, bindParams, combine, bind, Except.bind, pure, Except.pure, *]

theorem worker_toggle (ok : c.check p path worker s .toggle = true)
    (h h' : Heap) (a : Value) (bit : Bool) (read : getField h a s.y = .ok (.bool bit))
    (write : setField h a s.y (.bool (!bit)) = .ok h') :
    callFunction 39 p path worker [a] h = .ok (.undef,h') := by
  simp only [Worker.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fresh,shape⟩ := ok
  rw [callFunction, resolved shape]
  simp [Worker.names] at fresh
  obtain ⟨⟨hau,hav,haw,hax,hay⟩,⟨huv,huw,hux,huy⟩,⟨hvw,hvx,hvy⟩,⟨hwx,hwy⟩,hxy⟩ := fresh
  cases bit <;> simp at write <;>
    simp [Worker.body, Edit.form, params, put, readInto, saveAs, guardFlag, execList.eq_3,
      execStmt.eq_2, execStmt.eq_4, execStmt.eq_7, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      evalExpr.eq_6, evalExpr.eq_4, evalExpr.eq_7, evalExpr.eq_16, evalExpr.eq_14, evalExpr.eq_2,
      evalExpr.eq_3, typeName, Lit.value, binary, lookup, bindParams, combine, bind, Except.bind,
      pure, Except.pure, *]

theorem worker_exchange {reverse : Bool} (ok : c.check p path worker s (.exchange reverse) = true)
    (h h' h'' : Heap) (a : Value) (m n : Int)
    (goodM : 0 ≤ m ∧ m ≤ u32Max) (goodN : 0 ≤ n ∧ n ≤ u32Max)
    (readM : getField h a (RecordEntry.key s reverse) = .ok (.num m))
    (readN : getField h a (RecordEntry.key s (!reverse)) = .ok (.num n))
    (writeM : setField h a (RecordEntry.key s reverse) (.num n) = .ok h')
    (writeN : setField h' a (RecordEntry.key s (!reverse)) (.num m) = .ok h'') :
    callFunction 39 p path worker [a] h = .ok (.undef,h'') := by
  simp only [Worker.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fresh,shape⟩ := ok
  rw [callFunction, resolved shape]
  simp [Worker.names] at fresh
  obtain ⟨⟨hau,hav,haw,hax,hay,haz,har⟩,⟨huv,huw,hux,huy,huz,hur⟩,⟨hvw,hvx,hvy,hvz,hvr⟩,
    ⟨hwx,hwy,hwz,hwr⟩,⟨hxy,hxz,hxr⟩,⟨hyz,hyr⟩,hzr⟩ := fresh
  have left : lookup [⟨c.a,false,a⟩,⟨c.u,true,.num m⟩] c.u =
      .ok (.num m) := by simp [lookup,hau]
  have right : lookup [⟨c.a,false,a⟩,⟨c.u,true,.num m⟩,⟨c.v,true,.num m⟩,⟨c.w,true,.num n⟩]
      c.w = .ok (.num n) := by simp [lookup,haw,huw,hvw]
  have fst := guard_word (p := p) (path := path) (f := 36) (by decide) left goodM h
  have snd := guard_word (p := p) (path := path) (f := 33) (by decide) right goodN h
  simp [Worker.body, Edit.form, params, put, readInto, saveAs, execList.eq_3, execStmt.eq_2,
    execStmt.eq_4, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_6,
    evalExpr.eq_4, evalExpr.eq_7, lookup, bindParams, combine, bind, Except.bind, pure, Except.pure, *]

end JsCore.Store
