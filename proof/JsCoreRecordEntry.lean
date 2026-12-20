import JsCoreRecordWorker

/-! The two-field record export checker follows the binding, guards and
    calls in the parsed module. Names are hints, checked against resolution. -/
namespace JsCore.RecordEntry
open JsCore.RecordGuard JsCore.RecordSyntax JsCore.RecordWorker JsCore.Scalar JsCore.Sym

structure GuardNames where
  name : Name
  arg : Name
  guardFn : Name
  guardArg : Name
  deriving Repr

def GuardNames.ok (g : GuardNames) (p : Program) (path : String) (s : Layout) : Bool :=
  resolves p path g.name [g.arg] (decodeBody g.arg g.guardFn s.x s.y) &&
  resolves p path g.guardFn [g.guardArg] (guardBody g.guardArg)

def GuardNames.decoder {g : GuardNames} {p : Program} {path : String} {s : Layout}
    (h : g.ok p path s = true) : Decoder p path g.name s :=
  let both := (Bool.and_eq_true _ _).mp h
  ⟨path, g.name, g.arg, g.guardFn, resolved both.1,
    ⟨path, g.guardFn, g.guardArg, resolved both.2⟩⟩

structure Entry where
  name : Name
  a : Name
  b : Name
  u : Name
  v : Name
  decoder : GuardNames
  worker : Code
  deriving Repr

def params (e : Entry) : Form → List Name
  | .same => [e.a]
  | _ => [e.a, e.b]

private def invalidWord : Stmt :=
  .block [.throw (.newError .rangeError [.lit (.str "Expected a Rust u32")])]

def guardWord (b : Name) : Stmt :=
  .branch (.isInteger (.var b))
    (.block [.branch (.bin .lt (.var b) (.lit (.num 0))) invalidWord none,
      .branch (.bin .gt (.var b) (.lit (.num 4294967295))) invalidWord none])
    (some invalidWord)

def body (e : Entry) (form : Form) : List Stmt :=
  let first := save e.u e.decoder.name [e.a]
  let done := fun arg => Stmt.ret (some (.call e.worker.name [.var e.u,.var arg]))
  match form with
  | .same => [first,.ret (some (.call e.worker.name [.var e.u]))]
  | .across => [first,save e.v e.decoder.name [e.b],done e.v]
  | .scalar => [first,guardWord e.b,done e.b]

def permits (s : Layout) (h : Heap) (form : Form) (a b : Value) : Bool :=
  valid s h a && match form with
  | .same => true
  | .across => valid s h b
  | .scalar => okTy h b .u32

def fuel : Form → Nat
  | .across => 43
  | _ => 42

def boundTo (p : Program) (path publicName n : String) : Bool :=
  match p.lookup path with
  | none => false
  | some m => m.exports.find? (·.2 == publicName) == some (n, publicName)

def check (p : Program) (path publicName : String) (s : Layout) (form : Form)
    (k l : Name) (op : Op) (e : Entry) : Bool :=
  boundTo p path publicName e.name &&
  decide [e.a,e.b,e.u,e.v].Nodup &&
  resolves p path e.name (params e form) (body e form) &&
  e.decoder.ok p path s && e.worker.ok p path form k l op

variable {p : Program} {path publicName : String} {s : Layout}
  {form : Form} {k l : Name} {op : Op} {e : Entry}

theorem word_run {ls : Locals} {q : Name} {b : Value} (hl : lookup ls q = .ok b) (h : Heap) :
    execStmt 39 p path ls h (guardWord q) =
      if okTy h b .u32 then .ok (.next, ls, h) else .error .thrown := by
  have good : guardTy? ⟨"", [q], [guardWord q]⟩ = some .u32 := by
    simp [guardTy?, guardWord, invalidWord, isThrow]
  exact execStmt_lift (guard_stmt good hl h) (by split <;> simp) (by decide)

private theorem wrapper (pass : check p path publicName s form k l op e = true)
    (h : Heap) (a b : Value) (ha : supported h a) (hb : supported h b) :
    callFunction (fuel form) p path e.name (inputs form a b) h =
      if permits s h form a b then
        callFunction (if form = .scalar then 36 else 37) p path e.worker.name (inputs form a b) h
      else .error .thrown := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_, fresh⟩, shape⟩, good⟩, _⟩ := pass
  have entry := resolved shape
  have decode := GuardNames.decoder good
  simp at fresh
  obtain ⟨⟨hab, hau, hav⟩, ⟨hbu, hbv⟩, huv⟩ := fresh
  cases form with
  | same =>
    have first := decode_call decode h a ha 9
    simp only [fuel, inputs, permits, reduceCtorEq, ↓reduceIte, Bool.and_true]
    rw [callFunction, entry]
    cases hv : valid s h a <;>
      simp [body, params, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
        evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, hau, first, hv,
        bind, Except.bind, pure, Except.pure]
    cases callFunction 37 p path e.worker.name [a] h <;> rfl
  | across =>
    have first := decode_call decode h a ha 10
    have second := decode_call decode h b hb 9
    simp only [fuel, inputs, permits, reduceCtorEq, ↓reduceIte]
    rw [callFunction, entry]
    cases hv : valid s h a <;> cases hw : valid s h b <;>
      simp [body, params, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
        evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, hab, hau, hav, hbu, hbv, huv,
        first, second, hv, hw, bind, Except.bind, pure, Except.pure]
    cases callFunction 37 p path e.worker.name [a,b] h <;> rfl
  | scalar =>
    have first := decode_call decode h a ha 9
    have look : lookup [⟨e.a,false,a⟩,⟨e.b,false,b⟩,⟨e.u,true,a⟩] e.b = .ok b := by
      simp [lookup,hab]
    have second := word_run (p:=p) (path:=path) look h
    simp only [fuel, inputs, permits, ↓reduceIte]
    rw [callFunction, entry]
    cases hv : valid s h a <;> cases hw : okTy h b .u32 <;>
      simp [body, params, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
        evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, hab, hau, hbu,
        first, second, hv, hw, bind, Except.bind, pure, Except.pure]
    cases callFunction 36 p path e.worker.name [a,b] h <;> rfl

def first (args : List Value) : Value := args[0]?.getD .undef
def second (args : List Value) : Value := args[1]?.getD .undef

private theorem normalize (pass : check p path publicName s form k l op e = true)
    (args : List Value) (h : Heap) :
    callFunction (fuel form) p path e.name args h =
    callFunction (fuel form) p path e.name (inputs form (first args) (second args)) h := by
  simp only [check, Bool.and_eq_true] at pass
  have entry := resolved pass.1.1.2
  cases form <;> simp only [fuel, callFunction.eq_2, entry] <;>
    rcases args with _ | ⟨a, _ | ⟨b, more⟩⟩ <;> rfl

theorem dispatch (pass : check p path publicName s form k l op e = true)
    (args : List Input) {vs : List Value} {h : Heap} (allocated : allocateAll [] args = (vs,h))
    (ha : supported h (first vs)) (hb : supported h (second vs)) :
    callExport (fuel form) p path publicName args =
      if permits s h form (first vs) (second vs) then
        callFunction (if form = .scalar then 36 else 37) p path e.worker.name
          (inputs form (first vs) (second vs)) h
      else .error .thrown := by
  have exposed := pass
  simp only [check, Bool.and_eq_true] at exposed
  have found := exposed.1.1.1.1
  unfold boundTo at found
  split at found
  · contradiction
  · rename_i m hm
    rw [beq_iff_eq] at found
    unfold callExport
    rw [hm]
    dsimp only
    rw [found, allocated]
    dsimp only
    exact (normalize pass vs h).trans (wrapper pass h _ _ ha hb)

theorem agrees (pass : check p path publicName s form k l op e = true)
    (args : List Input) {vs : List Value} {h : Heap} (allocated : allocateAll [] args = (vs,h))
    (ha : supported h (first vs)) (hb : supported h (second vs))
    (good : permits s h form (first vs) (second vs) = true)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max)
    (left : getField h (first vs) k = .ok (.num x))
    (right : match form with
      | .same => getField h (first vs) l = .ok (.num y)
      | .across => getField h (second vs) l = .ok (.num y)
      | .scalar => second vs = .num y) :
    callExport (fuel form) p path publicName args = answer op h x y := by
  rw [dispatch pass args allocated ha hb]
  simp only [good, ↓reduceIte]
  simp only [check, Bool.and_eq_true] at pass
  cases form <;> exact worker_run pass.2 hx hy left right

mutual
private theorem alloc_ext (h : Heap) (arg : Input) : ∃ tail, (allocate h arg).2 = h ++ tail := by
  cases arg with
  | bytes _ => exact ⟨_,rfl⟩
  | record fs =>
    obtain ⟨tail, ext⟩ := fields_ext h fs
    simp only [allocate]
    exact ⟨_,by rw [ext, List.append_assoc]⟩
  | _ => exact ⟨[],by simp [allocate]⟩
private theorem fields_ext (h : Heap) (fields : List (Name × Input)) :
    ∃ tail, (allocateFields h fields).2 = h ++ tail := by
  cases fields with
  | nil => exact ⟨[],by simp [allocateFields]⟩
  | cons item rest =>
    obtain ⟨k,arg⟩ := item
    obtain ⟨t₁,a⟩ := alloc_ext h arg
    obtain ⟨t₂,b⟩ := fields_ext (allocate h arg).2 rest
    exact ⟨t₁ ++ t₂, by simpa only [allocateFields,a,List.append_assoc] using b⟩
end

private theorem alloc_all_ext (h : Heap) (args : List Input) :
    ∃ tail, (allocateAll h args).2 = h ++ tail := by
  induction args generalizing h with
  | nil => exact ⟨[],by simp [allocateAll]⟩
  | cons arg rest ih =>
    obtain ⟨t₁,a⟩ := alloc_ext h arg
    obtain ⟨t₂,b⟩ := ih (allocate h arg).2
    exact ⟨t₁ ++ t₂, by simpa only [allocateAll,a,List.append_assoc] using b⟩

private theorem alloc_ok (h : Heap) (arg : Input) (tail : Heap) :
    supported ((allocate h arg).2 ++ tail) (allocate h arg).1 := by
  cases arg <;> simp [supported, allocate, List.append_assoc]

theorem first_ok (h : Heap) (args : List Input) :
    supported (allocateAll h args).2 (first (allocateAll h args).1) := by
  cases args with
  | nil => trivial
  | cons arg rest =>
    obtain ⟨tail, htail⟩ := alloc_all_ext (allocate h arg).2 rest
    simp [allocateAll, first, htail, alloc_ok]

/-- The first argument's own fields are themselves supported caller values.
    This matters for guards which validate a second record through a field. -/
def children (h : Heap) : Value → Prop
  | .ref a => match h[a]? with
    | some (.record fs) => ∀ k v, fs.lookup k = some v → supported h v
    | _ => True
  | _ => True

private theorem fields_ok (h : Heap) (fs : List (Name × Input)) (tail : Heap)
    (k : Name) (v : Value) (got : (allocateFields h fs).1.lookup k = some v) :
    supported ((allocateFields h fs).2 ++ tail) v := by
  induction fs generalizing h with
  | nil => simp [allocateFields] at got
  | cons entry rest ih =>
    obtain ⟨name,arg⟩ := entry
    simp only [allocateFields, List.lookup] at got ⊢
    split at got
    · cases got
      obtain ⟨suffix, ext⟩ := fields_ext (allocate h arg).2 rest
      rw [ext, List.append_assoc]
      exact alloc_ok _ _ _
    · exact ih _ got

theorem first_children (h : Heap) (args : List Input) :
    children (allocateAll h args).2 (first (allocateAll h args).1) := by
  cases args with
  | nil => trivial
  | cons arg rest =>
    obtain ⟨tail, htail⟩ := alloc_all_ext (allocate h arg).2 rest
    simp only [first, allocateAll, htail]
    cases arg <;> simp [allocate, children, List.append_assoc]
    intro k v got
    exact fields_ok _ _ _ k v got

theorem second_ok (h : Heap) (args : List Input) :
    supported (allocateAll h args).2 (second (allocateAll h args).1) := by
  cases args with
  | nil => trivial
  | cons arg rest => exact first_ok (allocate h arg).2 rest

def accepted (s : Layout) (form : Form) (args : List Input) : Bool :=
  let (vs,h) := allocateAll [] args
  permits s h form (first vs) (second vs)

/-- Includes missing arguments and invalid typed arrays, without assumptions
    on the heap allocated for an arbitrary argument list. -/
theorem rejects (pass : check p path publicName s form k l op e = true)
    (args : List Input) (bad : accepted s form args = false) :
    callExport (fuel form) p path publicName args = .error .thrown := by
  rw [dispatch pass args rfl (first_ok [] args) (second_ok [] args)]
  simp only [accepted] at bad
  simp [bad]

/-! Obtain candidate identifiers by inspecting the functions. This is a
    hint only. The checker resolves the names again and compares the full
    bodies before either execution theorem can be applied. -/
def called (p : Program) (path name : String) : Option Function :=
  (resolve p (p.length + 1) path name).map Prod.snd

def readNames (p : Program) (path name : String) : Option Read := do
  let f ← called p path name
  let [v] := f.params | none
  let .decl _ [(slot,_)] :: _ := f.body | none
  return ⟨name,v,slot⟩

def helperName : Expr → Option Name
  | .and _ (.call n _) => some n
  -- A Boolean field has two trailing checks after the word guard.
  -- The candidate still has to resolve to the exact guard and decoder.
  | .and (.and (.and _ (.call n _)) _) _ => some n
  | _ => none

def suggest (p : Program) (path publicName : String) (form : Form) : Option Entry := do
  let m ← p.lookup path
  let (name,_) ← m.exports.find? (·.2 == publicName)
  let entry ← called p path name
  let a :: rest := entry.params | none
  let b := rest.headD ""
  let .decl _ [(u,some (.call decode _))] :: tail := entry.body | none
  -- Unused slots also participate in the freshness test. Give them
  -- distinct non-identifiers, which cannot alias a parsed binding.
  let v := match tail with
    | .decl _ [(tmp,_)] :: _ => tmp
    | _ => " "
  let .ret (some (.call worker _)) ← entry.body.getLast? | none
  let dec ← called p path decode
  let [arg] := dec.params | none
  let .branch (.not test) _ _ :: _ := dec.body | none
  let bound ← helperName test
  let helper ← called p path bound
  let [guardArg] := helper.params | none
  let f ← called p path worker
  let x :: more := f.params | none
  let .decl _ [(left,some (.call firstName _))] :: following := f.body | none
  let first ← readNames p path firstName
  let (tmp,second,last) ← match form, following with
    | .scalar,_ => some ("",first,following)
    | _,.decl _ [(t,some (.call n _))] :: last => do
      let reader ← readNames p path n
      some (t,reader,last)
    | _,_ => none
  let .decl _ [(result,some (.call math _))] :: _ := last | none
  return ⟨name,a,b,u,v,⟨decode,arg,bound,guardArg⟩,
    ⟨worker,x,more.headD "",left,tmp,result,first,second,math⟩⟩

def validates (p : Program) (path publicName : String) (s : Layout) (form : Form)
    (k l : Name) (op : Op) : Bool :=
  (suggest p path publicName form).any (check p path publicName s form k l op)

theorem checked (pass : validates p path publicName s form k l op = true) :
    ∃ e, check p path publicName s form k l op e = true := by
  unfold validates at pass
  cases h : suggest p path publicName form with
  | none => simp [h] at pass
  | some e => exact ⟨e,by simpa [h] using pass⟩

theorem denies (pass : validates p path publicName s form k l op = true)
    (args : List Input) (bad : accepted s form args = false) :
    callExport (fuel form) p path publicName args = .error .thrown := by
  obtain ⟨_,ok⟩ := checked pass
  exact rejects ok args bad

/-! Stable own-data inputs. The model of the public boundary accepts
    additional properties. The positive theorem needs only the two declared
    ones. The two-record case uses two allocations, as in callExport. -/
structure Pair where
  x : Int
  y : Int
  bx : 0 ≤ x ∧ x ≤ u32Max
  by' : 0 ≤ y ∧ y ≤ u32Max

def key (s : Layout) (useSecond : Bool) := if useSecond then s.y else s.x
def Pair.read (r : Pair) (useSecond : Bool) := if useSecond then r.y else r.x
def Pair.input (r : Pair) (s : Layout) : Input := .record [(s.x,.num r.x),(s.y,.num r.y)]
def Pair.obj (r : Pair) (s : Layout) : Obj := .record [(s.x,.num r.x),(s.y,.num r.y)]

def arguments (s : Layout) (a b : Pair) : Form → List Input
  | .same => [a.input s]
  | .across => [a.input s,b.input s]
  | .scalar => [a.input s,.num b.x]

def heap (s : Layout) (a b : Pair) : Form → Heap
  | .across => [a.obj s,b.obj s]
  | _ => [a.obj s]

def refs (b : Pair) : Form → List Value
  | .same => [.ref 0]
  | .across => [.ref 0,.ref 1]
  | .scalar => [.ref 0,.num b.x]

def rightValue (a b : Pair) (other : Bool) : Form → Int
  | .same => a.read other
  | .across => b.read other
  | .scalar => b.x

private theorem read_range (a : Pair) (which : Bool) :
    0 ≤ a.read which ∧ a.read which ≤ u32Max := by
  cases which
  · exact a.bx
  · exact a.by'

theorem both (s : Layout) (a b : Pair) (form : Form) :
    permits s (heap s a b form) form (first (refs b form)) (second (refs b form)) = true := by
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  have h (x : Int) (hx : 0 ≤ x ∧ x ≤ u32Max) : word (.num x) = true := by
    have bound : x ≤ 4294967295 := hx.2
    simp [word, hx.1, bound]
  have ok (hs : Heap) : okTy hs (.num b.x) .u32 = true := by simp [okTy,b.bx]
  cases form <;>
    simp [permits, valid, checkedField, refs, first, second, heap, Pair.obj,
      List.lookup, ne, h _ a.bx, h _ a.by', h _ b.bx, h _ b.by', ok]

theorem stable {left right : Bool}
    (pass : validates p path publicName s form (key s left) (key s right) op = true)
    (a b : Pair) :
    callExport (fuel form) p path publicName (arguments s a b form) =
      answer op (heap s a b form) (a.read left) (rightValue a b right form) := by
  obtain ⟨_,checkedName⟩ := checked pass
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  have allocated : allocateAll [] (arguments s a b form) = (refs b form,heap s a b form) := by
    cases form <;> rfl
  refine agrees checkedName _ allocated ?_ ?_ (both s a b form) (read_range a left) ?_ ?_ ?_
  · cases form <;> trivial
  · cases form <;> trivial
  · cases form with
    | same => exact read_range a right
    | across => exact read_range b right
    | scalar => exact b.bx
  · cases form <;> cases left <;>
      simp [getField, heap, refs, Pair.obj, first, key, Pair.read, List.lookup, ne]
  · cases form <;> cases right <;>
      simp [getField, heap, refs, Pair.obj, first, second, key, Pair.read, rightValue,
        List.lookup, ne]

/-- The caller may pass one reference twice. The ordinary input builder
    allocates fresh records, so run the resolved export on this heap directly.
    This is still an ordinary data record, with no effectful getters. -/
theorem stable_shared {left right : Bool}
    (pass : validates p path publicName s .across (key s left) (key s right) op = true)
    (a : Pair) :
    ∃ n, boundTo p path publicName n = true ∧
      callFunction (fuel .across) p path n [.ref 0, .ref 0] [a.obj s] =
        answer op [a.obj s] (a.read left) (a.read right) := by
  obtain ⟨e,ok⟩ := checked pass
  have props := ok
  simp only [check, Bool.and_eq_true] at props
  refine ⟨e.name, props.1.1.1.1, ?_⟩
  have accepted : valid s [a.obj s] (.ref 0) = true := by
    simpa [permits, heap, refs, first] using both s a a .same
  have validBoth : permits s [a.obj s] .across (.ref 0) (.ref 0) = true := by
    simp [permits, accepted]
  have entry := wrapper ok [a.obj s] (.ref 0) (.ref 0) (by trivial) (by trivial)
  rw [ite_eq_left validBoth] at entry
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  have read (field : Bool) : getField [a.obj s] (.ref 0) (key s field) = .ok (.num (a.read field)) := by
    cases field <;> simp [getField, Pair.obj, key, Pair.read, List.lookup, ne]
  exact entry.trans (worker_run props.2 (read_range a left) (read_range a right)
    (read left) (b := .ref 0) (read right))

end JsCore.RecordEntry
