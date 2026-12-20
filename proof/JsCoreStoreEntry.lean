import JsCoreStoreGuard
import JsCoreRecordEntry

/-! The public live-store wrapper. Resolve the exported binding in the
    parsed bytes and prove that the entire guard runs before the worker.
    The worker and the extraction witness are checked separately. -/
namespace JsCore.Store
open RecordGuard RecordSyntax RecordWorker Scalar Sym
open RecordEntry (first second first_ok second_ok boundTo)

structure Entry where
  name : Name
  a : Name
  b : Name
  helper : Name
  worker : Name

def params (a b : Name) : Form → List Name
  | .same => [a]
  | _ => [a,b]

def Entry.body (e : Entry) (s : Layout) (t : Tail) (form : Form) : List Stmt :=
  let g := guard s t e.a
  let done := Stmt.ret (some (.call e.worker [.var e.a,.var e.b]))
  match form with
  | .same => [g,.ret (some (.call e.worker [.var e.a]))]
  | .scalar => [g,.eval (.call e.helper [.var e.b]),done]
  | .across => [g,guard s t e.b,done]

def Entry.check (e : Entry) (p : Program) (path publicName : String)
    (s : Layout) (t : Tail) (form : Form) : Bool :=
  boundTo p path publicName e.name && decide (e.a ≠ e.b) &&
  resolves p path e.name (params e.a e.b form) (e.body s t form) &&
  match form with
  | .scalar =>
    match resolve p (p.length + 1) path e.helper with
    | some (_,fn) => decide (guardTy? fn = some .u32)
    | none => false
  | _ => true

def allows (s : Layout) (t : Tail) (h : Heap) (form : Form) (a b : Value) : Bool :=
  accepts s t h a && match form with
  | .same => true
  | .scalar => okTy h b .u32
  | .across => accepts s t h b

def workerFuel : Form → Nat
  | .same => 39
  | _ => 38

variable {p : Program} {path publicName : String} {e : Entry}
  {s : Layout} {t : Tail} {form : Form}

theorem wrapper (pass : e.check p path publicName s t form = true)
    (h : Heap) (a b : Value) (ha : supported h a) (hb : supported h b) :
    callFunction 44 p path e.name (inputs form a b) h =
      if allows s t h form a b then
        callFunction (workerFuel form) p path e.worker (inputs form a b) h
      else .error .thrown := by
  simp only [Entry.check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,hab⟩,shape⟩,helper⟩ := pass
  have entry := resolved shape
  have one : lookup (bindParams [e.a] [a]) e.a = .ok a := by simp [lookup, bindParams]
  have left : lookup (bindParams [e.a,e.b] [a,b]) e.a = .ok a := by simp [lookup, bindParams]
  have right : lookup (bindParams [e.a,e.b] [a,b]) e.b = .ok b := by
    simp [lookup, bindParams, hab]
  cases form with
  | same =>
    have fst := run_guard (p := p) (path := path) s t one ha 16
    simp only [inputs, allows, Bool.and_true, workerFuel]
    rw [callFunction, entry]
    cases hv : accepts s t h a <;>
      simp [Entry.body, params, execList.eq_3, execStmt.eq_13, fst, hv,
        evalExpr.eq_10, evalExpr.eq_6, evalList, one, bind, Except.bind, pure, Except.pure]
    cases callFunction 39 p path e.worker [a] h <;> rfl
  | across =>
    have fst := run_guard (p := p) (path := path) s t left ha 16
    have snd := run_guard (p := p) (path := path) s t right hb 15
    simp only [inputs, allows, workerFuel]
    rw [callFunction, entry]
    rcases Bool.eq_false_or_eq_true (accepts s t h a) with hv | hv <;> rcases Bool.eq_false_or_eq_true (accepts s t h b) with hw | hw <;>
      simp [Entry.body, params, execList.eq_3, execStmt.eq_13, fst, snd, hv, hw,
        evalExpr.eq_10, evalExpr.eq_6, evalList, left, right, bind, Except.bind, pure, Except.pure]
    cases callFunction 38 p path e.worker [a,b] h <;> rfl
  | scalar =>
    have fst := run_guard (p := p) (path := path) s t left ha 16
    simp only at helper
    split at helper
    · rename_i owner fn hr
      have run : callFunction 39 p path e.helper [b] h =
          if okTy h b .u32 then .ok (.undef,h) else .error .thrown :=
        callFunction_lift (guard_call hr (of_decide_eq_true helper) b h) (by split <;> simp) (by decide)
      simp only [inputs, allows, workerFuel]
      rw [callFunction, entry]
      rcases Bool.eq_false_or_eq_true (accepts s t h a) with hv | hv <;> rcases Bool.eq_false_or_eq_true (okTy h b .u32) with hw | hw <;>
        simp [Entry.body, params, execList.eq_3, execStmt.eq_5, execStmt.eq_13, fst, run, hv, hw,
          evalExpr.eq_10, evalExpr.eq_6, evalList, left, right, bind, Except.bind, pure, Except.pure]
      cases callFunction 38 p path e.worker [a,b] h <;> rfl
    · contradiction

theorem dispatch (pass : e.check p path publicName s t form = true) (args : List Input)
    {vs : List Value} {h : Heap} (allocated : allocateAll [] args = (vs,h)) :
    callExport 44 p path publicName args =
      if allows s t h form (first vs) (second vs) then
        callFunction (workerFuel form) p path e.worker (inputs form (first vs) (second vs)) h
      else .error .thrown := by
  have normalize : callFunction 44 p path e.name vs h =
      callFunction 44 p path e.name (inputs form (first vs) (second vs)) h := by
    simp only [Entry.check, Bool.and_eq_true] at pass
    have entry := resolved pass.1.2
    cases form <;> simp only [callFunction.eq_2, entry] <;>
      rcases vs with _ | ⟨a, _ | ⟨b, more⟩⟩ <;> rfl
  have found := pass
  simp only [Entry.check, Bool.and_eq_true] at found
  have link := found.1.1.1
  unfold boundTo at link
  split at link
  · contradiction
  · rename_i m hm
    rw [beq_iff_eq] at link
    have ha := first_ok [] args
    have hb := second_ok [] args
    rw [allocated] at ha hb
    unfold callExport
    rw [hm]
    dsimp only
    rw [link, allocated]
    exact normalize.trans (wrapper pass h _ _ ha hb)

def accepted (s : Layout) (t : Tail) (form : Form) (args : List Input) : Bool :=
  let (vs,h) := allocateAll [] args
  allows s t h form (first vs) (second vs)

theorem rejects (pass : e.check p path publicName s t form = true)
    (args : List Input) (bad : accepted s t form args = false) :
    callExport 44 p path publicName args = .error .thrown := by
  rw [dispatch pass args rfl]
  simp only [accepted] at bad
  simp [bad]

end JsCore.Store
