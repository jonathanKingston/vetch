import JsCoreStoreStable

/-! A decoded record and a writable record use different generated wrappers.
    Both admit an in-range word followed by a Boolean. The heap theorems
    concern ordinary data properties. Live accessor effects are separate. -/
namespace JsCore.Flagged
open RecordGuard RecordSyntax RecordWorker Scalar Sym
open RecordEntry (Entry GuardNames boundTo first second first_ok second_ok)

variable {p : Program} {path publicName : String} {s : Layout} {op : Op}

-- Reuse the scalar store worker and require the Boolean guard at its entry.
def putCheck (p : Program) (path name : String) (s : Layout) (b : Store.Binding) : Bool :=
  b.entry.check p path name s .flag .scalar &&
  b.code.check p path b.entry.worker s .put

def validatesPut (p : Program) (path name : String) (s : Layout) : Bool :=
  (Store.suggest p path name).any (putCheck p path name s)

private theorem checkedPut (pass : validatesPut p path publicName s = true) :
    ∃ b : Store.Binding, b.entry.check p path publicName s .flag .scalar = true ∧
      b.code.check p path b.entry.worker s .put = true := by
  unfold validatesPut at pass
  cases h : Store.suggest p path publicName with
  | none => simp [h] at pass
  | some b => exact ⟨b,by simpa [h,putCheck] using pass⟩

theorem deniesPut (pass : validatesPut p path publicName s = true) (args : List Input)
    (bad : Store.accepted s .flag .scalar args = false) :
    callExport 44 p path publicName args = .error .thrown := by
  obtain ⟨_,entry,_⟩ := checkedPut pass
  exact Store.rejects entry args bad

def replace (a : Store.Flagged) (b : RecordEntry.Pair) : Store.Flagged := ⟨b.x,a.bit,b.bx⟩

theorem stablePut (pass : validatesPut p path publicName s = true)
    (a : Store.Flagged) (b : RecordEntry.Pair) :
    callExport 44 p path publicName [a.input s,.num b.x] =
      .ok (.undef,[(replace a b).obj s]) := by
  obtain ⟨_,entry,work⟩ := checkedPut pass
  rw [Store.dispatch entry _ (vs := [.ref 0,.num b.x]) (h := [a.obj s]) rfl]
  have good := Store.permits_flag s a [a.obj s] 0 rfl
  simp [Store.allows, first, second, good, okTy, b.bx, inputs, Store.workerFuel]
  apply Store.worker_put work
  simp [setField, Store.Flagged.obj, replace, setFieldIn]

def test (s : Layout) (v g : Name) : Expr :=
  Store.testFlag (fieldChecks (isRecord v) v g s.x) v s.y

private theorem test_run {g : Name} (w : Bound p path g) (s : Layout) {ls : Locals} {h : Heap}
    {v : Value} {arg : Name} (hl : lookup ls arg = .ok v) (ok : supported h v) (n : Nat) :
    evalExpr (n+24) p path ls h (test s arg g) = .ok (.bool (Store.accepts s .flag h v),h) := by
  have stop (early : evalExpr (n+22) p path ls h (fieldChecks (isRecord arg) arg g s.x) =
      .ok (.bool false,h)) : evalExpr (n+24) p path ls h (test s arg g) = .ok (.bool false,h) := by
    simp only [test, Store.testFlag, evalExpr.eq_17, early, bind, Except.bind, pure, Except.pure]
  have skip (early : evalExpr (n+18) p path ls h (isRecord arg) = .ok (.bool false,h)) :
      evalExpr (n+24) p path ls h (test s arg g) = .ok (.bool false,h) := by
    apply stop
    simp only [fieldChecks, evalExpr.eq_17, early, bind, Except.bind, pure, Except.pure]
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
        simp only [Store.accepts, ha]
        apply skip
        simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
          typeName, Lit.value, binary]
      | record fs =>
        have early : evalExpr (n+18) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        have left := field_checks w hl ha s.x (n+2) _ _ early
        simpa only [test, Store.accepts, ha, Bool.true_and] using
          Store.inline_flag hl ha s.y (n+6) _ _ left
      | bytes xs =>
        simp only [Store.accepts, ha]
        apply stop
        have early : evalExpr (n+18) p path ls h (isRecord arg) = .ok (.bool true,h) := by
          simp [isRecord, evalExpr, hl, arrayValue, ha, bind, Except.bind, pure, Except.pure,
            typeName, Lit.value, binary]
        simp only [fieldChecks, evalExpr.eq_17, early, evalExpr.eq_22, evalExpr.eq_6, hl,
          ownValue, ha, s.ordinary, Bool.false_and, bind, Except.bind, pure, Except.pure]
  | _ =>
    apply skip
    simp [isRecord, evalExpr, hl, bind, Except.bind, pure, Except.pure, typeName, Lit.value, binary]

def decoder (s : Layout) (d : GuardNames) : List Stmt :=
  [.branch (.not (test s d.arg d.guardFn))
    (.block [.throw (.newError .typeError [.lit (.str "Invalid Rust value")])]) (some (.block [])),
   .ret (some (.var d.arg))]

def validDecoder (p : Program) (path : String) (s : Layout) (d : GuardNames) : Bool :=
  resolves p path d.name [d.arg] (decoder s d) &&
  resolves p path d.guardFn [d.guardArg] (guardBody d.guardArg)

private theorem decode {d : GuardNames} (good : validDecoder p path s d = true)
    (h : Heap) (v : Value) (ok : supported h v) (n : Nat) :
    callFunction (n+28) p path d.name [v] h =
      if Store.accepts s .flag h v then .ok (v,h) else .error .thrown := by
  obtain ⟨dec,guard⟩ := (Bool.and_eq_true _ _).mp good
  have helper : Bound p path d.guardFn := ⟨path,d.guardFn,d.guardArg,resolved guard⟩
  have hl : lookup (bindParams [d.arg] [v]) d.arg = .ok v := by simp [lookup, bindParams]
  have run := test_run helper s hl ok n
  rw [callFunction, resolved dec]
  unfold decoder
  generalize test s d.arg d.guardFn = e at run ⊢
  simp only [execList.eq_3, execStmt.eq_7, evalExpr.eq_15, run, bind, Except.bind, pure, Except.pure]
  cases hv : Store.accepts s .flag h v <;>
    simp [execStmt.eq_6, execStmt.eq_13, execStmt.eq_14, execList.eq_3, execList.eq_2,
      evalExpr.eq_6, evalExpr.eq_13, evalExpr.eq_2, evalList, hl, Lit.value,
      bind, Except.bind, pure, Except.pure]

def check (p : Program) (path name : String) (s : Layout) (op : Op) (e : Entry) : Bool :=
  boundTo p path name e.name && decide [e.a,e.b,e.u,e.v].Nodup &&
  resolves p path e.name (RecordEntry.params e .across) (RecordEntry.body e .across) &&
  validDecoder p path s e.decoder && e.worker.ok p path .across s.x s.x op

def validates (p : Program) (path name : String) (s : Layout) (op : Op) : Bool :=
  (RecordEntry.suggest p path name .across).any (check p path name s op)

private theorem checked (pass : validates p path publicName s op = true) :
    ∃ e, check p path publicName s op e = true := by
  unfold validates at pass
  cases h : RecordEntry.suggest p path publicName .across with
  | none => simp [h] at pass
  | some e => exact ⟨e,by simpa [h] using pass⟩

variable {e : Entry}

private theorem wrapper (pass : check p path publicName s op e = true)
    (h : Heap) (a b : Value) (ha : supported h a) (hb : supported h b) :
    callFunction 43 p path e.name [a,b] h =
      if Store.allows s .flag h .across a b then
        callFunction 37 p path e.worker.name [a,b] h
      else .error .thrown := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,fresh⟩,shape⟩,good⟩,_⟩ := pass
  simp at fresh
  obtain ⟨⟨hab,hau,hav⟩,⟨hbu,hbv⟩,huv⟩ := fresh
  have one := decode good h a ha 10
  have two := decode good h b hb 9
  rw [callFunction, resolved shape]
  cases hv : Store.accepts s .flag h a <;> cases hw : Store.accepts s .flag h b <;>
    simp [RecordEntry.body, RecordEntry.params, Store.allows, save, execList.eq_3, execStmt.eq_2,
      execStmt.eq_13, execDecl.eq_3, execDecl.eq_2, evalExpr.eq_10, evalExpr.eq_6, evalList,
      lookup, bindParams, hab, hau, hav, hbu, hbv, huv, one, two, hv, hw,
      bind, Except.bind, pure, Except.pure]
  cases callFunction 37 p path e.worker.name [a,b] h <;> rfl

private theorem dispatch (pass : check p path publicName s op e = true) (args : List Input)
    {vs : List Value} {h : Heap} (allocated : allocateAll [] args = (vs,h)) :
    callExport 43 p path publicName args =
      if Store.allows s .flag h .across (first vs) (second vs) then
        callFunction 37 p path e.worker.name [first vs,second vs] h
      else .error .thrown := by
  have ok := pass
  simp only [check, Bool.and_eq_true] at ok
  have normal : callFunction 43 p path e.name vs h =
      callFunction 43 p path e.name [first vs,second vs] h := by
    simp only [callFunction.eq_2, resolved ok.1.1.2]
    rcases vs with _ | ⟨a, _ | ⟨b, more⟩⟩ <;> rfl
  have exposed := ok.1.1.1.1
  have ha := first_ok [] args
  have hb := second_ok [] args
  rw [allocated] at ha hb
  unfold boundTo at exposed
  split at exposed
  · contradiction
  · rename_i m hm
    rw [beq_iff_eq] at exposed
    unfold callExport
    rw [hm]
    dsimp only
    rw [exposed, allocated]
    exact normal.trans (wrapper pass h _ _ ha hb)

theorem denies (pass : validates p path publicName s op = true) (args : List Input)
    (bad : Store.accepted s .flag .across args = false) :
    callExport 43 p path publicName args = .error .thrown := by
  obtain ⟨_,ok⟩ := checked pass
  rw [dispatch ok args rfl]
  simp only [Store.accepted] at bad
  simp [bad]

theorem stable (pass : validates p path publicName s op = true)
    (a b : Store.Flagged) :
    callExport 43 p path publicName [a.input s,b.input s] =
      answer op [a.obj s,b.obj s] a.number b.number := by
  obtain ⟨_,ok⟩ := checked pass
  rw [dispatch ok _ (vs := [.ref 0,.ref 1]) (h := [a.obj s,b.obj s]) rfl]
  have left := Store.permits_flag s a [a.obj s,b.obj s] 0 rfl
  have right := Store.permits_flag s b [a.obj s,b.obj s] 1 rfl
  simp only [first, second, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Store.allows, left, right, Bool.and_self, ↓reduceIte]
  simp only [check, Bool.and_eq_true] at ok
  exact worker_run ok.2 a.good b.good (a := .ref 0) (b := .ref 1)
    (by simp [getField, Store.Flagged.obj, List.lookup])
    (by simp [getField, Store.Flagged.obj, List.lookup])

theorem shared (pass : validates p path publicName s op = true) (a : Store.Flagged) :
    ∃ n, boundTo p path publicName n = true ∧
      callFunction 43 p path n [.ref 0,.ref 0] [a.obj s] =
        answer op [a.obj s] a.number a.number := by
  obtain ⟨e,ok⟩ := checked pass
  have props := ok
  simp only [check, Bool.and_eq_true] at props
  refine ⟨e.name, props.1.1.1.1, ?_⟩
  have good := Store.permits_flag s a [a.obj s] 0 rfl
  have entry := wrapper ok [a.obj s] (.ref 0) (.ref 0) (by trivial) (by trivial)
  simp only [Store.allows, good, Bool.and_self, ↓reduceIte] at entry
  have read : getField [a.obj s] (.ref 0) s.x = .ok (.num a.number) := by
    simp [getField, Store.Flagged.obj, List.lookup]
  exact entry.trans (worker_run props.2 a.good a.good read (b := .ref 0) read)

end JsCore.Flagged
