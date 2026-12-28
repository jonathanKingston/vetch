import JsCoreSym
import JsCoreMono
import JsCoreSymMaps

/-!
# Soundness of the symbolic executor

`symExport_sound`: whenever `symExport` computes a tree for an export,
calling that export under the `JsCore` semantics with any arguments either
throws, when some argument is not of its parameter type, or behaves exactly as
the tree: it returns the tree's value, or throws where the tree panics. The
proof is once for every program and is independent of any particular module.

Fuel: JsCore's interpreter takes a fuel bound. The theorems here say that
*some* fuel gives the answer; `JsCoreMono.lean` shows every larger fuel gives
the same one.
-/
/-! ## Facts about scalar values and calls -/

namespace JsCore.Scalar
set_option linter.unusedSimpArgs false
open JsCore

theorem eq_some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

theorem getElem?_append_of_some {α : Type} {l : List α} (more : List α) {i : Nat} {a : α}
    (h : l[i]? = some a) : (l ++ more)[i]? = some a := by
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  rw [List.getElem?_append_left hi]; exact h

theorem applyWrites_append (locals more : List Value) :
    ∀ (w : List (Nat × Nat)) (en r : List (Value × Value)),
      applyWrites locals en w = some r → applyWrites (locals ++ more) en w = some r := by
  intro w
  induction w with
  | nil => intro en r h; simpa [applyWrites] using h
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    intro en r h
    simp only [applyWrites, bind, Option.bind] at h ⊢
    cases hk : locals[k]? with
    | none => simp [hk] at h
    | some a =>
      cases hv : locals[v]? with
      | none => simp [hk, hv] at h
      | some b =>
        simp only [hk, hv] at h
        simp only [getElem?_append_of_some more hk, getElem?_append_of_some more hv]
        exact ih _ _ h

theorem mapAfter_append (params : Ctx) (locals more : List Value) (s i : Nat) (w : List (Nat × Nat))
    (r : List (Value × Value)) (h : mapAfter params locals s i w = some r) :
    mapAfter params (locals ++ more) s i w = some r := by
  simp only [mapAfter, bind, Option.bind] at h ⊢
  cases he : mapEntries params s i with
  | none => simp [he] at h
  | some en => simp only [he] at h; exact applyWrites_append locals more w en r h

theorem evalE_append (params : Ctx) (locals more : List Value) :
    ∀ (s : SExpr) (v : Value), evalE params locals s = some v → evalE params (locals ++ more) s = some v := by
  intro s
  induction s with
  | param i => intro v h; simpa [evalE] using h
  | «local» i =>
    intro v h
    simp only [evalE] at h ⊢
    have hi : i < locals.length := by
      rcases Nat.lt_or_ge i locals.length with hi | hi
      · exact hi
      · rw [List.getElem?_eq_none hi] at h; cases h
    rw [List.getElem?_append_left hi]; exact h
  | lit n => intro v h; simpa [evalE] using h
  | boolean b => intro v h; simpa [evalE] using h
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb
  | equal a b iha ihb | different a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha, compareNum, equalValues] at h
    | some va =>
      cases hb : evalE params locals b with
      | none => cases va <;> simp [ha, hb, compareNum, equalValues] at h
      | some vb => rw [iha va ha, ihb vb hb]; rw [ha, hb] at h; exact h
  | «not» a iha =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va => rw [iha va ha]; rw [ha] at h; exact h
  | plus a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va =>
      cases hb : evalE params locals b with
      | none => cases va <;> simp [ha, hb] at h
      | some vb => rw [iha va ha, ihb vb hb]; rw [ha, hb] at h; exact h
  | byteLen i => intro v h; simpa [evalE] using h
  | null => intro v h; simpa [evalE] using h
  | undef => intro v h; simpa [evalE] using h
  | str _ => intro v h; simpa [evalE] using h
  | pfield _ _ => intro v h; simpa [evalE] using h
  | tagIs _ _ => intro v h; simpa [evalE] using h
  | big _ => intro v h; simpa [evalE] using h
  | byteAt i a iha =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va => rw [iha va ha]; rw [ha] at h; exact h
  | rem a b iha ihb | bit _ a b iha ihb | sum _ a b iha ihb | shl a b iha ihb | shr a b iha ihb
  | concat a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va =>
      cases hb : evalE params locals b with
      | none => cases va <;> simp [ha, hb] at h
      | some vb => rw [iha va ha, ihb vb hb]; rw [ha, hb] at h; exact h
  | toU32 a iha | toBig a iha | narrowBig _ a iha =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va => rw [iha va ha]; rw [ha] at h; exact h
  | mapHas s i w a iha | mapGet s i w a iha =>
    intro v h
    simp only [evalE, bind, Option.bind] at h ⊢
    cases hm : mapAfter params locals s i w with
    | none => simp [hm] at h
    | some en =>
      cases ha : evalE params locals a with
      | none => simp [hm, ha] at h
      | some va =>
        rw [mapAfter_append params locals more s i w en hm, iha va ha]
        simpa [hm, ha] using h
  | mapSize s i w =>
    intro v h
    simp only [evalE, bind, Option.bind] at h ⊢
    cases hm : mapAfter params locals s i w with
    | none => simp [hm] at h
    | some en =>
      rw [mapAfter_append params locals more s i w en hm]
      simpa [hm] using h
  | parseOr sg a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va =>
      rw [iha va ha]; rw [ha] at h
      cases va with
      | str t =>
        simp only at h ⊢
        by_cases hl : (utf16 t).length < 9007199254740992
        · rw [ite_eq_left hl] at h ⊢
          cases hp : TextParse.parse sg (utf16 t) with
          | some n => simp only [hp] at h ⊢; exact h
          | none => simp only [hp] at h ⊢; exact ihb v h
        · rw [ite_eq_right hl] at h; cases h
      | _ => simp at h

theorem hasTy_u32 {v : Value} (h : hasTy v .u32) : ∃ n, v = .num n ∧ 0 ≤ n ∧ n ≤ u32Max := by
  cases v <;> simp_all [hasTy]

theorem hasTy_bool {v : Value} (h : hasTy v .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [hasTy]

theorem resolve_local {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m)
    {g : Name} {fn : Function} (hg : m.function? g = some fn) (k : Nat) :
    resolve prog (k + 1) path g = some (path, fn) := by
  simp [resolve, hm, hg, bind, Option.bind]

/-- A field of an object argument is of its type. -/
def okScalar : Value → FTy → Bool
  | .num n, .u32 => decide (0 ≤ n ∧ n ≤ u32Max)
  | .bool _, .bool => true
  | .num n, .u8 => decide (0 ≤ n ∧ n ≤ 255)
  | _, _ => false

/-- Every field `fs` names is in `vs`, of its type. -/
def okFields (vs : List (Name × Value)) (fs : List (Name × FTy)) : Bool :=
  fs.all fun f => match vs.lookup f.1 with
    | some w => okScalar w f.2
    | none => false

/-- `t` is a key of the `WeakMap` at `s` that holds a `Map`, and the record at
`r` names that store as its `u32` field. -/
def tokenOk (h : Heap) (r s t : Nat) : Bool :=
  (match h[r]? with
    | some (.record fs) => fs.lookup "u32" == some (.ref s)
    | _ => false) &&
  match h[s]? with
  | some (.weakMap es) => match es.lookup t with
    | some (.ref m) => match h[m]? with
      | some (.map _) => true
      | _ => false
    | _ => false
  | _ => false

/-- An argument is of its parameter type (byte arrays and objects are checked in the heap). -/
def okTy (h : Heap) : Value → Ty → Bool
  | .num n, .u32 => decide (0 ≤ n ∧ n ≤ u32Max)
  | .str _, .text => true
  | .bool _, .bool => true
  | .num n, .u8 => decide (0 ≤ n ∧ n ≤ 255)
  | .num n, .i32 => decide (-2147483648 ≤ n ∧ n < 2147483648)
  | .num n, .wide => decide (-17179869184 < n ∧ n < 17179869184)
  | .big n, .u64 => decide (0 ≤ n ∧ n ≤ u64Max)
  | .ref t, .mapToken r s => tokenOk h r s t
  | .ref a, .bytes => match h[a]? with
    | some (.bytes cs) => decide ((cs.length : Int) ≤ u32Max)
    | _ => false
  | .ref a, .obj fs => match h[a]? with
    | some (.record vs) => okFields vs fs
    | _ => false
  | .ref a, .cell => match h[a]? with
    | some (.record vs) => match vs.lookup "value" with
      | some (.str _) => true
      | _ => false
    | _ => false
  | .ref a, .pay vars => match h[a]? with
    | some (.record vs) => match vs.lookup "$tag" with
      | some (.str n) => match vars.lookup n with
        | some fs => okFields vs fs
        | none => false
      | _ => false
    | _ => false
  | _, _ => false

theorem okTy_iff {h : Heap} (v : Value) (t : Ty) (ht : t ≠ .bytes)
    (ho : ∀ fs, t ≠ .obj fs := by intro _ h; cases h)
    (hp : ∀ vs, t ≠ .pay vs := by intro _ h; cases h)
    (hm : ∀ r s, t ≠ .mapToken r s := by intro _ _ h; cases h)
    (hc : t ≠ .cell := by intro h; cases h) : okTy h v t = true ↔ hasTy v t := by
  cases t
  case cell => exact absurd rfl hc
  case obj fs => exact absurd rfl (ho fs)
  case pay vs => exact absurd rfl (hp vs)
  case mapToken r s => exact absurd rfl (hm r s)
  all_goals cases v <;> simp_all [okTy, hasTy]

/-- No parameter is an object: only then are ill-typed arguments claimed to throw
(a missing field of an object argument is outside the JavaScript model). -/
def plainTys (ts : List Ty) : Bool := ts.all fun t => match t with
  | .obj _ | .pay _ | .mapToken _ _ | .cell => false
  | _ => true

theorem plain_tail {t : Ty} {ts : List Ty} (h : plainTys (t :: ts) = true) : plainTys ts = true := by
  simp only [plainTys, List.all_cons, Bool.and_eq_true] at h ⊢; exact h.2

theorem okScalar_ty {w : Value} {t : FTy} (h : okScalar w t = true) : hasTy w t.slotTy := by
  cases t <;> cases w <;> simp only [okScalar, FTy.slotTy, hasTy, decide_eq_true_eq, Bool.false_eq_true, reduceCtorEq] at h ⊢ <;> first | trivial | exact h | (unfold u32Max; omega)

theorem okScalar_okTy {hp : Heap} {w : Value} {t : FTy} (hu : t ≠ .u8) (h : okScalar w t = true) :
    okTy hp w t.ty = true := by
  cases t <;> cases w <;> simp_all [okScalar, FTy.ty, okTy]

theorem okFields_lookup {vs : List (Name × Value)} {fs : List (Name × FTy)} (h : okFields vs fs = true)
    {k : Name} {t : FTy} (hk : fs.lookup k = some t) : ∃ w, vs.lookup k = some w ∧ okScalar w t = true := by
  induction fs with
  | nil => simp at hk
  | cons f fs ih =>
    obtain ⟨k0, t0⟩ := f
    simp only [okFields, List.all_cons, Bool.and_eq_true] at h
    by_cases e : k = k0
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hk; subst hk
      cases hw : vs.lookup k with
      | none => simp [hw] at h
      | some w => exact ⟨w, rfl, by simpa [hw] using h.1⟩
    · have : (k == k0) = false := by simp [e]
      simp only [List.lookup_cons, this] at hk
      exact ih h.2 hk

def Lookups (ls : Locals) : List Name → List Value → Prop
  | [], [] => True
  | p :: ps, w :: ws => lookup ls p = .ok w ∧ Lookups ls ps ws
  | _, _ => False

def allOk (h : Heap) : List Value → List Ty → Bool
  | [], [] => true
  | w :: ws, t :: ts => okTy h w t && allOk h ws ts
  | _, _ => false

/-- The arguments a function with `n` parameters sees: missing ones are `undefined`. -/
def pad : Nat → List Value → List Value
  | 0, _ => []
  | n + 1, [] => .undef :: pad n []
  | n + 1, v :: vs => v :: pad n vs

theorem lookups_cons {ls : Locals} {b : Binding} :
    ∀ {ps : List Name} {ws : List Value}, (∀ q ∈ ps, b.name ≠ q) → Lookups ls ps ws → Lookups (b :: ls) ps ws
  | [], [], _, _ => trivial
  | q :: qs, w :: ws, hn, ⟨hq, hr⟩ => by
    have hb : (b.name == q) = false := by simpa using hn q (by simp)
    exact ⟨by simpa [lookup, List.find?, hb] using hq,
      lookups_cons (fun q' hq' => hn q' (by simp [hq'])) hr⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem lookups_bindParams : ∀ (ps : List Name) (vs : List Value), distinct ps = true →
    Lookups (bindParams ps vs) ps (pad ps.length vs)
  | [], _, _ => trivial
  | p :: ps, vs, hd => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hp, hd⟩ := hd
    have hn : ∀ q ∈ ps, p ≠ q := fun q hq e => by subst e; simp [hq] at hp
    cases vs with
    | nil =>
      exact ⟨by simp [bindParams, lookup, List.find?], lookups_cons hn (lookups_bindParams ps [] hd)⟩
    | cons v vs =>
      exact ⟨by simp [bindParams, lookup, List.find?], lookups_cons hn (lookups_bindParams ps vs hd)⟩

end JsCore.Scalar

namespace JsCore.Sym
open JsCore JsCore.Scalar
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Lists related pointwise -/

inductive L2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : L2 R [] []
  | cons {a b as bs} : R a b → L2 R as bs → L2 R (a :: as) (b :: bs)

theorem L2.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : L2 R as bs → L2 S as bs := by
  intro hl
  induction hl with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

theorem L2.length {R : α → β → Prop} : L2 R as bs → as.length = bs.length := by
  intro hl
  induction hl with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem L2.append {R : α → β → Prop} : L2 R as bs → L2 R cs ds → L2 R (as ++ cs) (bs ++ ds) := by
  intro h1 h2
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem L2.take {R : α → β → Prop} : L2 R as bs → ∀ n, L2 R (as.take n) (bs.take n) := by
  intro hl
  induction hl with
  | nil => intro n; simpa using L2.nil
  | cons hr _ ih => intro n; cases n with
    | zero => exact .nil
    | succ n => exact .cons hr (ih n)

/-! ## What symbolic values denote -/

section
variable (ps : Ctx) (base : Nat)

/-- Argument `i` is a byte array the caller allocated below `base`. -/
def BytesArg (i : Nat) (v : Value) : Prop :=
  ps.args[i]? = some v ∧ ∃ a cs, v = .ref a ∧ a < base ∧ ps.heap[a]? = some (.bytes cs) ∧
    (cs.length : Int) ≤ u32Max

/-- Argument `i`, a payload enum object: its `$tag` names one of `vars`, and it
has that variant's fields. -/
def PayArg (i : Nat) (vars : List (Name × List (Name × FTy))) (v : Value) : Prop :=
  ps.args[i]? = some v ∧ ∃ a vs n fs, v = .ref a ∧ a < base ∧ ps.heap[a]? = some (.record vs) ∧
    vs.lookup "$tag" = some (.str n) ∧ vars.lookup n = some fs ∧
    ∀ k t, fs.lookup k = some t → ∃ w, vs.lookup k = some w ∧ hasTy w t.slotTy

/-- Argument `i` is a record the caller allocated below `base`, whose fields
`fs` name hold values of their types. -/
def ObjArg (i : Nat) (fs : List (Name × FTy)) (v : Value) : Prop :=
  ps.args[i]? = some v ∧ ∃ a vs, v = .ref a ∧ a < base ∧ ps.heap[a]? = some (.record vs) ∧
    ∀ k t, fs.lookup k = some t → ∃ w, vs.lookup k = some w ∧ hasTy w t.slotTy

/-- Argument `i` is a token whose store, `$maps` record and `Map` the caller
allocated below `base`. -/
def TokenArg (r s i : Nat) (v : Value) : Prop :=
  ps.args[i]? = some v ∧ ∃ t, v = .ref t ∧ r < base ∧ s < base ∧
    (∃ fs, ps.heap[r]? = some (.record fs) ∧ fs.lookup "u32" = some (.ref s)) ∧
    ∃ es m en, ps.heap[s]? = some (.weakMap es) ∧ es.lookup t = some (.ref m) ∧ m < base ∧
      ps.heap[m]? = some (.map en)

/-- Argument `i` is a record the caller allocated below `base`, holding a
string in its `value` field (a `&mut String` cell). -/
def CellArg (i : Nat) (v : Value) : Prop :=
  ps.args[i]? = some v ∧ ∃ a fs t, v = .ref a ∧ a < base ∧ ps.heap[a]? = some (.record fs) ∧
    fs.lookup "value" = some (.str t)

def SVal.Den (lv : List Value) : SVal → Value → Prop
  | .scalar s t, v => evalE ps lv s = some v ∧ hasTy v t
  | .undef, v => v = .undef
  | .ref a, v => v = .ref (base + a)
  | .bytes i, v => BytesArg ps base i v
  | .havoc, _ => True
  | .null, v => v = .null
  | .str s, v => v = .str s
  | .pobj i fs, v => ObjArg ps base i fs v
  | .ppay i vars, v => PayArg ps base i vars v
  | .ptoken r s i, v => TokenArg ps base r s i v
  | .pmap s i, v => ∃ m en, mapRef ps s i = some m ∧ v = .ref m ∧ m < base ∧ ps.heap[m]? = some (.map en)
  | .parsed sg t, v => ∃ s, evalE ps lv t = some (.str s) ∧ (utf16 s).length < 9007199254740992 ∧
      v = ParseHelper.jsParse sg (utf16 s)
  | .pcell i, v => CellArg ps base i v

def SlotDen (lv : List Value) (s : Slot) (b : Binding) : Prop :=
  s.name = b.name ∧ (b.constant = true → s.constant = true) ∧ SVal.Den ps base lv s.value b.value

def EnvDen (lv : List Value) : SEnv → Locals → Prop := L2 (SlotDen ps base lv)

def FieldDen (lv : List Value) (a : Name × SVal) (b : Name × Value) : Prop :=
  a.1 = b.1 ∧ SVal.Den ps base lv a.2 b.2

def FieldsDen (lv : List Value) : SRecord → List (Name × Value) → Prop := L2 (FieldDen ps base lv)

/-- The caller's heap after the writes `l` logs: the `Map` they went to holds
the entries `mapAfter` computes. -/
def callerHeap (lv : List Value) : Option MapLog → Option Heap
  | none => some ps.heap
  | some l => do
    let m ← mapRef ps l.store l.param
    let en ← mapAfter ps lv l.store l.param l.writes
    return ps.heap.set m (.map en)

/-- Caller object `o` at `a` as the concrete heap `h` has it: unchanged,
unless it is the cell argument the code wrote, whose `value` field now holds
the string `e` denotes. -/
def CellAt (lv : List Value) (cell : Option (Nat × SExpr)) (a : Nat) (o : Obj) (h : Heap) : Prop :=
  match cell with
  | none => h[a]? = some o
  | some (i, e) =>
    if ps.args[i]? = some (.ref a) then
      ∃ fs t, o = .record fs ∧ evalE ps lv e = some (.str t) ∧
        h[a]? = some (.record (setFieldIn fs "value" (.str t)))
    else h[a]? = some o

/-- The concrete heap is `base` objects the code never sees, followed by
objects matching the symbolic heap. -/
def HeapDen (lv : List Value) (sh : SHeap) (h : Heap) : Prop :=
  h.length = base + sh.objs.length ∧
  (∀ a r, sh.objs[a]? = some r →
    ∃ fs, h[base + a]? = some (r.kind.make fs) ∧ FieldsDen ps base lv r.fields fs) ∧
  -- The caller's objects (byte arrays and argument records) are still there,
  -- and the `Map` the code wrote to holds what the writes put there.
  ∃ H, callerHeap ps lv sh.log = some H ∧ ∀ a (o : Obj), a < base → H[a]? = some o → CellAt ps lv sh.cell a o h

def Corr (lv : List Value) (st : St) (ls : Locals) (h : Heap) : Prop :=
  EnvDen ps base lv st.env ls ∧ HeapDen ps base lv st.heap h ∧ lv.length = st.n

/-- At a loop head: every local outside the loop state keeps a value that the
locals before the loop (`lv`) already determine. -/
def FixedDen (pin : List Name) (lv : List Value) : SEnv → Locals → Prop :=
  L2 (fun s b => isState pin s = false → SVal.Den ps base lv s.value b.value)

end

/-! ## Running a symbolic tree -/

inductive Res (α : Type) where
  | ok (a : α) (lv : List Value)
  | panic
  | stuck

def STree.run {α : Type} (ps : Ctx) : List Value → STree α → Res α
  | lv, .leaf a => .ok a lv
  | _, .panic => .panic
  | lv, .branch c y n => match evalE ps lv c with
    | some (.bool true) => y.run ps lv
    | some (.bool false) => n.run ps lv
    | _ => .stuck
  | lv, .bind op a b t => match checked op (evalE ps lv a) (evalE ps lv b) with
    | .ok v => t.run ps (lv ++ [v])
    | .panic => .panic
    | _ => .stuck
  | lv, .let_ e t => match evalE ps lv e with
    | some v => t.run ps (lv ++ [v])
    | none => .stuck
  | lv, .loop init body after => match evalAll ps lv init with
    | some vs => match iterate (fun vs => evalT ps (lv ++ vs) body) .exit ps.fuel vs with
      | .exit vs' => after.run ps (lv ++ vs')
      | .panic => .panic
      | _ => .stuck
    | none => .stuck

theorem run_ext {α : Type} (ps : Ctx) :
    ∀ (t : STree α) (lv lv' : List Value) (a : α), t.run ps lv = .ok a lv' → ∃ more, lv' = lv ++ more := by
  intro t
  induction t with
  | leaf a => intro lv lv' a' h; simp only [STree.run, Res.ok.injEq] at h; exact ⟨[], by simp [h.2]⟩
  | panic => intro lv lv' a h; simp [STree.run] at h
  | branch c y n ihy ihn =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · exact ihy _ _ _ h
    · exact ihn _ _ _ h
    · cases h
  | bind op x y t ih =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · rename_i v _
      obtain ⟨more, rfl⟩ := ih _ _ _ h
      exact ⟨v :: more, by simp⟩
    · cases h
    · cases h
  | let_ e t ih =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · rename_i v _
      obtain ⟨more, rfl⟩ := ih _ _ _ h
      exact ⟨v :: more, by simp⟩
    · cases h
  | loop i b t ih =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · split at h
      · rename_i vs' _
        obtain ⟨more, rfl⟩ := ih _ _ _ h
        exact ⟨vs' ++ more, by simp⟩
      · cases h
      · cases h
    · cases h

theorem run_graft {α β : Type} (ps : Ctx) {k : α → Option (STree β)} :
    ∀ (t : STree α) (T : STree β), t.graft k = some T → ∀ lv,
      match t.run ps lv with
      | .ok a lv' => ∃ t', k a = some t' ∧ T.run ps lv = t'.run ps lv'
      | .panic => T.run ps lv = .panic
      | .stuck => T.run ps lv = .stuck := by
  intro t
  induction t with
  | leaf a => intro T h lv; exact ⟨T, h, rfl⟩
  | panic => intro T h lv; simp only [STree.graft, Option.some.injEq] at h; subst h; rfl
  | branch c y n ihy ihn =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases hy : y.graft k with
    | none => simp [hy] at h
    | some Y =>
      cases hn : n.graft k with
      | none => simp [hy, hn] at h
      | some N =>
        simp only [hy, hn, pure, Option.some.injEq] at h
        subst h
        simp only [STree.run]
        have hY := ihy Y hy lv
        have hN := ihn N hn lv
        generalize evalE ps lv c = e
        rcases e with _ | (_ | (_ | _) | _ | _ | _ | _) <;> first | exact hY | exact hN | rfl
  | bind op x y t ih =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases ht : t.graft k with
    | none => simp [ht] at h
    | some T' =>
      simp only [ht, pure, Option.some.injEq] at h
      subst h
      simp only [STree.run]
      generalize checked op (evalE ps lv x) (evalE ps lv y) = o
      rcases o with v | _ | _ | _ | _ | _ | _ | _ | _
      · exact ih T' ht _
      all_goals rfl
  | let_ e t ih =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases ht : t.graft k with
    | none => simp [ht] at h
    | some T' =>
      simp only [ht, pure, Option.some.injEq] at h
      subst h
      simp only [STree.run]
      cases evalE ps lv e with
      | some v => exact ih T' ht _
      | none => rfl
  | loop i b t ih =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases ht : t.graft k with
    | none => simp [ht] at h
    | some T' =>
      simp only [ht, pure, Option.some.injEq] at h
      subst h
      simp only [STree.run]
      cases evalAll ps lv i with
      | none => rfl
      | some vs =>
        simp only
        generalize iterate _ _ _ vs = o
        rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
        all_goals first | rfl | exact ih T' ht _

/-- `C` (some fuel of it) does what the tree says, for every outcome. -/
def Sim {α β : Type} (ps : Ctx) (lv : List Value) (T : STree α) (G : α → List Value → β → Prop)
    (C : Nat → Except Fault β) : Prop :=
  match T.run ps lv with
  | .ok a lv' => ∃ f b, C f = .ok b ∧ G a lv' b
  | .panic => ∃ f, C f = .error .thrown
  | .stuck => True

theorem graft_sim {α β γ δ : Type} {ps : Ctx} {lv : List Value} {t : STree α} {k : α → Option (STree β)}
    {T : STree β} (hg : t.graft k = some T)
    {C1 : Nat → Except Fault γ} {C : Nat → Except Fault δ} {G1 : α → List Value → γ → Prop}
    {G : β → List Value → δ → Prop} {D : γ → Nat → Except Fault δ}
    (h1 : Sim ps lv t G1 C1)
    (hk : ∀ a lv' c t', G1 a lv' c → t.run ps lv = .ok a lv' → k a = some t' → Sim ps lv' t' G (D c))
    (hseq : ∀ a lv' c t' f f' r, G1 a lv' c → t.run ps lv = .ok a lv' → k a = some t' →
      C1 f = .ok c → D c f' = r → r ≠ .error .fuel → ∃ F, C F = r)
    (hthrow : ∀ f, C1 f = .error .thrown → ∃ F, C F = .error .thrown) :
    Sim ps lv T G C := by
  have hr := run_graft ps t T hg lv
  unfold Sim at h1 ⊢
  revert h1 hr
  cases hrun : t.run ps lv with
  | ok a lv' =>
    intro h1 hr
    obtain ⟨t', hk', hT⟩ := hr
    obtain ⟨f, c, hc, hG⟩ := h1
    have hs := hk a lv' c t' hG hrun hk'
    unfold Sim at hs
    rw [hT]
    revert hs
    cases t'.run ps lv' with
    | ok b lv'' =>
      intro ⟨f', d, hd, hG'⟩
      obtain ⟨F, hF⟩ := hseq a lv' c t' f f' _ hG hrun hk' hc hd (by simp)
      exact ⟨F, d, hF, hG'⟩
    | panic =>
      intro ⟨f', hd⟩
      exact hseq a lv' c t' f f' _ hG hrun hk' hc hd (by simp)
    | stuck => intro _; trivial
  | panic =>
    intro ⟨f, hf⟩ hr
    rw [hr]
    exact hthrow f hf
  | stuck => intro _ hr; rw [hr]; trivial

theorem sim_leaf {α β : Type} {ps : Ctx} {lv : List Value} {a : α} {G : α → List Value → β → Prop}
    {C : Nat → Except Fault β} : Sim ps lv (.leaf a) G C ↔ ∃ f b, C f = .ok b ∧ G a lv b := Iff.rfl

/-- Change the concrete computation and the relation of a simulation. -/
theorem sim_post {α β γ : Type} {ps : Ctx} {lv : List Value} {T : STree α} {G : α → List Value → β → Prop}
    {G' : α → List Value → γ → Prop} {C : Nat → Except Fault β} {C' : Nat → Except Fault γ}
    (hs : Sim ps lv T G C)
    (hok : ∀ f a lv' b, T.run ps lv = .ok a lv' → C f = .ok b → G a lv' b → ∃ F b', C' F = .ok b' ∧ G' a lv' b')
    (hthrow : ∀ f, C f = .error .thrown → ∃ F, C' F = .error .thrown) : Sim ps lv T G' C' := by
  unfold Sim at hs ⊢
  revert hs
  cases hr : T.run ps lv with
  | ok a lv' => intro ⟨f, b, h1, h2⟩; exact hok f a lv' b hr h1 h2
  | panic => intro ⟨f, h⟩; exact hthrow f h
  | stuck => intro _; trivial

/-! ## Recognised helpers behave as their shapes say -/

theorem ok_ne_fuel {α : Type} {a : α} : (Except.ok a : Except Fault α) ≠ .error .fuel := by simp

theorem thrown_ne_fuel {α : Type} : (Except.error .thrown : Except Fault α) ≠ .error .fuel := by simp


theorem isThrow_cases {t : Stmt} (h : isThrow t = true) :
    ∃ c m, t = .throw (.newError c [.lit (.str m)]) ∨ t = .block [.throw (.newError c [.lit (.str m)])] := by
  unfold isThrow at h
  split at h
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩
  · cases h

theorem isEmptyElse_cases {o : Option Stmt} (h : isEmptyElse o = true) : o = none ∨ o = some (.block []) := by
  unfold isEmptyElse at h
  split at h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · cases h

theorem throw_exec {p : Program} {path : String} {t : Stmt} (ht : isThrow t = true) (ls : Locals) (h : Heap) :
    execStmt 10 p path ls h t = .error .thrown := by
  obtain ⟨c, m, rfl | rfl⟩ := isThrow_cases ht <;>
    simp [execStmt, execList, evalExpr, evalList, Lit.value, bind, Except.bind, pure, Except.pure]

def helperBody (l r s : Name) (yes : Stmt) (no : Option Stmt) : Op → List Stmt
  | .add => [.decl true [(s, some (.bin .add (.var l) (.var r)))],
      .branch (.bin .gt (.var s) (.lit (.num 4294967295))) yes no, .ret (some (.var s))]
  | .sub => [.decl true [(s, some (.bin .sub (.var l) (.var r)))],
      .branch (.bin .lt (.var s) (.lit (.num 0))) yes no, .ret (some (.var s))]
  | .div => [.branch (.bin .strictEq (.var r) (.lit (.num 0))) yes no, .ret (some (.floorDiv (.var l) (.var r)))]
  | .rem => [.branch (.bin .strictEq (.var r) (.lit (.num 0))) yes no, .ret (some (.bin .rem (.var l) (.var r)))]
  | .mul => [.decl true [(s, some (.bin .mul (.var l) (.var r)))],
      .branch (.bin .gt (.var s) (.lit (.num 4294967295))) yes no, .ret (some (.var s))]

theorem helper?_spec {fn : Function} {op : Op} (h : helper? fn = some op) :
    ∃ l r s yes no, fn.params = [l, r] ∧ l ≠ r ∧ ((op = .add ∨ op = .sub ∨ op = .mul) → s ≠ l ∧ s ≠ r) ∧
      isThrow yes = true ∧ isEmptyElse no = true ∧ fn.body = helperBody l r s yes no op := by
  unfold helper? at h
  split at h
  · rename_i l r s bop l' r' cop s1 bound yes no s2 hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, hlr, hsl, hsr, hy, hn⟩ := hc
      split at h
      · rename_i hk
        obtain ⟨rfl, rfl, rfl⟩ := hk
        cases h
        exact ⟨_, _, _, _, _, hp, hlr, fun _ => ⟨hsl, hsr⟩, hy, hn, hb⟩
      · split at h
        · rename_i hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          cases h
          exact ⟨_, _, _, _, _, hp, hlr, fun _ => ⟨hsl, hsr⟩, hy, hn, hb⟩
        · split at h
          · rename_i hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            cases h
            exact ⟨_, _, _, _, _, hp, hlr, fun _ => ⟨hsl, hsr⟩, hy, hn, hb⟩
          · cases h
    · cases h
  · rename_i l r r' yes no e hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, hlr, hy, hn⟩ := hc
      split at h
      · split at h
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; cases h
          exact ⟨_, _, default, _, _, hp, hlr, by simp, hy, hn, hb⟩
        · cases h
      · split at h
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; cases h
          exact ⟨_, _, default, _, _, hp, hlr, by simp, hy, hn, hb⟩
        · cases h
      · cases h
    · cases h
  · cases h

def shift64Body (l r : Name) (yes : Stmt) (no : Option Stmt) (shl : Bool) : List Stmt :=
  [.branch (.bin .le (.lit (.big 64)) (.var r)) yes no,
   .ret (some (if shl then .bin .rem (.bin .shl (.var l) (.var r)) (.lit (.big 18446744073709551616))
               else .bin .shr (.var l) (.var r)))]

theorem shift64?_spec {fn : Function} {shl : Bool} (h : shift64? fn = some shl) :
    ∃ l r yes no, fn.params = [l, r] ∧ l ≠ r ∧ isThrow yes = true ∧ isEmptyElse no = true ∧
      fn.body = shift64Body l r yes no shl := by
  unfold shift64? at h
  split at h
  · rename_i l r r' yes no e hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, hlr, hy, hn⟩ := hc
      split at h <;> try cases h
      all_goals
        split at h
        · rename_i hk
          obtain ⟨rfl, rfl⟩ := hk
          cases h
          exact ⟨_, _, _, _, hp, hlr, hy, hn, hb⟩
        · cases h
    · cases h
  · cases h

def narrow64Body (v r : Name) (m : Int) : List Stmt :=
  [.branch (.bin .strictEq (.typeOf (.var v)) (.lit (.str "bigint")))
      (.block [.decl true [(r, some (.bin .rem (.var v) (.lit (.big m))))],
        .ret (some (.toNumber (.var r)))]) (some (.block [])),
    .ret (some (.bin .rem (.var v) (.lit (.num m))))]

theorem narrow64?_spec {fn : Function} {m : Nat} (hh : narrow64? fn = some m) :
    ∃ v r, fn.params = [v] ∧ r ≠ v ∧ (m = 256 ∨ m = 4294967296) ∧ fn.body = narrow64Body v r m := by
  unfold narrow64? at hh
  split at hh
  · rename_i v a r b i s c k hp hb
    split at hh
    · rename_i cond
      obtain ⟨rfl, rfl, rfl, rfl, hrv, rfl, hi⟩ := cond
      rcases hi with rfl | rfl <;> cases hh
      · exact ⟨_, _, hp, hrv, .inl rfl, hb⟩
      · exact ⟨_, _, hp, hrv, .inr rfl, hb⟩
    · cases hh
  · cases hh

theorem narrow64_bounds {m : Nat} (hm : m = 256 ∨ m = 4294967296) (x : Int) :
    0 ≤ x % m ∧ x % m ≤ u32Max := by
  have hpos : 0 < (m : Int) := by omega
  have lt := Int.emod_lt_of_pos x hpos
  unfold u32Max
  exact ⟨Int.emod_nonneg _ (by omega), by omega⟩

theorem narrow64_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {m : Nat} (hh : narrow64? fn = some m)
    {x : Int} (hx : 0 ≤ x) (h : Heap) :
    callFunction 30 p path g [.big x] h = .ok (.num (x % m), h) := by
  obtain ⟨v, r, hp, hrv, hm, hb⟩ := narrow64?_spec hh
  have hrv' : (r == v) = false := by simpa using hrv
  have hvr : (v == r) = false := by simpa using Ne.symm hrv
  have hpos : 0 < m := by omega
  have ex : -exactLimit ≤ x % m ∧ x % m ≤ exactLimit := by
    have bound := narrow64_bounds hm x
    unfold u32Max at bound
    unfold exactLimit
    omega
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  simp [narrow64Body, execList, execStmt, execDecl, evalExpr, lookup, List.find?, List.any, hrv', hvr,
    binary, Lit.value, bind, Except.bind, pure, Except.pure, typeName, List.take, JsCore.exact, ex, hx, hpos]

def shift64Val (shl : Bool) (x y : Nat) : Nat :=
  if shl then (x <<< y) % 18446744073709551616 else x >>> y

theorem shift64_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {shl : Bool} (hs : shift64? fn = some shl)
    {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Heap) :
    callFunction 30 p path g [.big x, .big y] h =
      if 64 ≤ y then .error .thrown else .ok (.big (shift64Val shl x.toNat y.toNat), h) := by
  obtain ⟨l, r, yes, no, hp, hlr, hy', hn, hb⟩ := shift64?_spec hs
  have hrl : (r == l) = false := by simpa using Ne.symm hlr
  have hlr' : (l == r) = false := by simpa using hlr
  have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
    fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  by_cases hc : 64 ≤ y
  · simp [shift64Body, execList.eq_3, execList.eq_2, execStmt.eq_7, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2,
      lookup, List.find?, hrl, hlr', binary, Lit.value, bind, Except.bind, pure, Except.pure, hc, ht]
  · have hy' : y < 64 := by omega
    have hnn : 0 ≤ (max x 0 <<< y.toNat : Int) := by simpa using Int.ofNat_nonneg (x.toNat <<< y.toNat)
    rcases isEmptyElse_cases hn with rfl | rfl <;> cases shl <;>
      simp [shift64Body, shift64Val, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, hrl, hlr', binary, Lit.value,
        bind, Except.bind, pure, Except.pure, List.take, hc, hy', hx, hy, hnn, Int.natCast_emod]

def helper64Body (l r s : Name) (yes : Stmt) (no : Option Stmt) : Op → List Stmt
  | .sub => [.decl true [(s, some (.bin .sub (.var l) (.var r)))],
      .branch (.bin .lt (.var s) (.lit (.big 0))) yes no, .ret (some (.var s))]
  | .mul => [.decl true [(s, some (.bin .mul (.var l) (.var r)))],
      .branch (.bin .gt (.var s) (.lit (.big 18446744073709551615))) yes no, .ret (some (.var s))]
  | _ => [.decl true [(s, some (.bin .add (.var l) (.var r)))],
      .branch (.bin .gt (.var s) (.lit (.big 18446744073709551615))) yes no, .ret (some (.var s))]

theorem helper64?_spec {fn : Function} {op : Op} (h : helper64? fn = some op) :
    ∃ l r s yes no, fn.params = [l, r] ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r ∧ (op = .add ∨ op = .sub ∨ op = .mul) ∧
      isThrow yes = true ∧ isEmptyElse no = true ∧ fn.body = helper64Body l r s yes no op := by
  unfold helper64? at h
  split at h
  · rename_i l r s bop l' r' cop s1 bound yes no s2 hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, hlr, hsl, hsr, hy, hn⟩ := hc
      split at h
      · rename_i hk
        obtain ⟨rfl, rfl, rfl⟩ := hk
        cases h
        exact ⟨_, _, _, _, _, hp, hlr, hsl, hsr, .inl rfl, hy, hn, hb⟩
      · split at h
        · rename_i hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          cases h
          exact ⟨_, _, _, _, _, hp, hlr, hsl, hsr, .inr (.inl rfl), hy, hn, hb⟩
        · split at h
          · rename_i hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            cases h
            exact ⟨_, _, _, _, _, hp, hlr, hsl, hsr, .inr (.inr rfl), hy, hn, hb⟩
          · cases h
    · cases h
  · cases h

theorem helper64_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {op : Op} (hh : helper64? fn = some op)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u64Max) (hy : 0 ≤ y ∧ y ≤ u64Max) (h : Heap) :
    callFunction 30 p path g [.big x, .big y] h =
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u64Max then .ok (.big (op.apply x y), h) else .error .thrown := by
  obtain ⟨l, r, s, yes, no, hp, hlr, hsl, hsr, hop, hy', hn, hb⟩ := helper64?_spec hh
  have hrl : (r == l) = false := by simpa using Ne.symm hlr
  have hlr' : (l == r) = false := by simpa using hlr
  have hsl' : (s == l) = false := by simpa using hsl
  have hsr' : (s == r) = false := by simpa using hsr
  have hls : (l == s) = false := by simpa using Ne.symm hsl
  have hrs : (r == s) = false := by simpa using Ne.symm hsr
  have hm : u64Max = 18446744073709551615 := rfl
  have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
    fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  have hp0 := Int.mul_nonneg hx.1 hy.1
  rcases hop with rfl | rfl | rfl
  case' inl => by_cases hc : x + y > 18446744073709551615
  case' inr.inl => by_cases hc : x - y < 0
  case' inr.inr => by_cases hc : x * y > 18446744073709551615
  all_goals
    rcases isEmptyElse_cases hn with rfl | rfl <;>
    simp [helper64Body, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
      execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
      hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, Lit.value, bind, Except.bind, pure, Except.pure,
      List.cons_append, List.nil_append, ↓reduceIte, List.take, hc, ht, Op.apply, hm] <;>
    omega

/-- The concrete call a division or remainder helper stands for. -/
theorem divHelper_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {op : Op} (hop : op = .div ∨ op = .rem)
    {l r s : Name} {yes : Stmt} {no : Option Stmt} (hp : fn.params = [l, r]) (hlr : l ≠ r)
    (hy' : isThrow yes = true) (hn : isEmptyElse no = true) (hb : fn.body = helperBody l r s yes no op)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max) (h : Heap) :
    callFunction 30 p path g [.num x, .num y] h =
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y), h) else .error .thrown := by
  have hrl : (r == l) = false := by simpa using Ne.symm hlr
  have hlr' : (l == r) = false := by simpa using hlr
  have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
    fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
  have hm : u32Max = 4294967295 := rfl
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  by_cases h0 : y = 0
  · subst h0
    have hno : ¬ (0 ≤ op.apply x 0 ∧ op.apply x 0 ≤ u32Max) := by
      rcases hop with rfl | rfl <;> simp [Op.apply]
    simp only [hno, ↓reduceIte]
    rcases isEmptyElse_cases hn with rfl | rfl <;> rcases hop with rfl | rfl <;>
    simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
      evalExpr, lookup, List.find?, List.any, hrl, hlr', beq_self_eq_true, binary, Lit.value,
      bind, Except.bind, pure, Except.pure, ht]
  · have hy0 : 0 < y := by omega
    have hxl : x ≤ exactLimit := by unfold exactLimit; omega
    have hq : 0 ≤ x / y ∧ x / y ≤ u32Max :=
      ⟨Int.ediv_nonneg hx.1 (by omega), Int.le_trans (Int.ediv_le_self y hx.1) hx.2⟩
    have hrm : 0 ≤ x % y ∧ x % y ≤ u32Max := by
      have := Int.emod_lt_of_pos x hy0; have := Int.emod_nonneg x (by omega : y ≠ 0); omega
    rcases isEmptyElse_cases hn with rfl | rfl <;> rcases hop with rfl | rfl <;>
    simp [Op.apply, h0, hq, hrm, helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6,
      execStmt.eq_7, execStmt.eq_13, evalExpr, lookup, List.find?, List.any, hrl, hlr', beq_self_eq_true, binary, Lit.value,
      bind, Except.bind, pure, Except.pure, hy0, hx.1, hxl]

/-- The concrete call a checked-helper `bind` stands for. -/
theorem roundDouble_small {n : Int} (h0 : 0 ≤ n) (h : n ≤ 9007199254740992) : roundDouble n = n := by
  unfold roundDouble
  have : n.natAbs ≤ 2 ^ 53 := by omega
  simp [this]

theorem roundDouble_big {n : Int} (h : 9007199254740992 < n) : 4503599627370496 ≤ roundDouble n := by
  unfold roundDouble
  have ha : ¬ n.natAbs ≤ 2 ^ 53 := by omega
  have hn : ¬ n < 0 := by omega
  simp only [ha, hn, ite_false]
  generalize hA : n.natAbs = a at *
  have a0 : a ≠ 0 := by omega
  have hlog : 53 ≤ a.log2 := by
    apply Classical.byContradiction; intro hc
    have h1 := Nat.lt_log2_self (n := a)
    have h2 : 2 ^ (a.log2 + 1) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq : 2 ^ 52 ≤ a / 2 ^ (a.log2 - 52) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
    have : 52 + (a.log2 - 52) = a.log2 := by omega
    rw [this]; exact Nat.log2_self_le a0
  have hp : 1 ≤ 2 ^ (a.log2 - 52) := Nat.one_le_two_pow
  generalize 2 ^ (a.log2 - 52) = E at *
  generalize a / E = q at *
  have key : ∀ q' : Nat, q ≤ q' → 4503599627370496 ≤ ((q' * E : Nat) : Int) := by
    intro q' hq'
    have : 2 ^ 52 * 1 ≤ q' * E := Nat.mul_le_mul (by omega) hp
    omega
  split
  · exact key _ (by omega)
  · exact key _ (by omega)

theorem helper_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {op : Op} (hh : helper? fn = some op)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max) (h : Heap) :
    callFunction 30 p path g [.num x, .num y] h =
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y), h) else .error .thrown := by
  obtain ⟨l, r, s, yes, no, hp, hlr, hss, hy', hn, hb⟩ := helper?_spec hh
  cases op
  case div => exact divHelper_call hr (.inl rfl) hp hlr hy' hn hb hx hy h
  case rem => exact divHelper_call hr (.inr rfl) hp hlr hy' hn hb hx hy h
  case add =>
    obtain ⟨hsl, hsr⟩ := hss (by simp)
    have hrl : (r == l) = false := by simpa using Ne.symm hlr
    have hlr' : (l == r) = false := by simpa using hlr
    have hsl' : (s == l) = false := by simpa using hsl
    have hsr' : (s == r) = false := by simpa using hsr
    have hls : (l == s) = false := by simpa using Ne.symm hsl
    have hrs : (r == s) = false := by simpa using Ne.symm hsr
    have hm : u32Max = 4294967295 := rfl
    have hex : ∀ z : Int, -4294967296 ≤ z → z ≤ 8589934590 → exact z = .ok (.num z) := by
      intro z h1 h2; unfold exact; split
      · rfl
      · exfalso; unfold exactLimit at *; omega
    have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
      fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
    simp only [callFunction.eq_2, hr, hp, hb, bindParams]
    have hz := hex (x + y) (by omega) (by omega)
    by_cases hok : 0 ≤ Op.add.apply x y ∧ Op.add.apply x y ≤ u32Max
    · simp only [hok, and_self, ↓reduceIte]
      have hc : ¬ (x + y > 4294967295) := by simp [Op.apply] at hok; omega
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc]
    · simp only [hok, ↓reduceIte]
      have hc : x + y > 4294967295 := by simp [Op.apply] at hok; omega
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc, ht]
  case mul =>
    obtain ⟨hsl, hsr⟩ := hss (by simp)
    have hrl : (r == l) = false := by simpa using Ne.symm hlr
    have hlr' : (l == r) = false := by simpa using hlr
    have hsl' : (s == l) = false := by simpa using hsl
    have hsr' : (s == r) = false := by simpa using hsr
    have hls : (l == s) = false := by simpa using Ne.symm hsl
    have hrs : (r == s) = false := by simpa using Ne.symm hsr
    have hm : u32Max = 4294967295 := rfl
    have hex : ∀ z : Int, -4294967296 ≤ z → z ≤ 8589934590 → exact z = .ok (.num z) := by
      intro z h1 h2; unfold exact; split
      · rfl
      · exfalso; unfold exactLimit at *; omega
    have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
      fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
    simp only [callFunction.eq_2, hr, hp, hb, bindParams]
    have hz : ∀ P : Int, roundDouble (x * y) = P →
        binary .mul (.num x) (.num y) = .ok (.num P) := by
      intro P hP; subst hP; unfold binary
      have hxa : x.natAbs ≤ 2 ^ 53 := by omega
      have hya : y.natAbs ≤ 2 ^ 53 := by omega
      have hnz : ¬ (x * y = 0 ∧ (x < 0 ∨ y < 0)) := by omega
      simp [hxa, hya, hnz]
    have hg : ∀ v : Int, binary .gt (.num v) (.num 4294967295) = .ok (.bool (decide (v > 4294967295))) :=
      fun _ => rfl
    by_cases hok : 0 ≤ Op.mul.apply x y ∧ Op.mul.apply x y ≤ u32Max
    · simp only [hok, and_self, ↓reduceIte]
      have hc : ¬ (x * y > 4294967295) := by simp [Op.apply] at hok; omega
      have hz := hz (x * y) (roundDouble_small (Int.mul_nonneg hx.1 hy.1) (by simp [Op.apply] at hok; omega))
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, hz, hg, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc]
    · simp only [hok, ↓reduceIte]
      have hc' : x * y > 4294967295 := by
        have h0 := Int.mul_nonneg hx.1 hy.1
        simp only [Op.apply] at hok
        apply Classical.byContradiction; intro hc; exact hok ⟨h0, by unfold u32Max; omega⟩
      have hR : roundDouble (x * y) > 4294967295 := by
        by_cases hs : x * y ≤ 9007199254740992
        · rw [roundDouble_small (Int.mul_nonneg hx.1 hy.1) hs]; exact hc'
        · have := roundDouble_big (n := x * y) (by omega); omega
      have hz := hz _ rfl
      have hc := hR
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, hz, hg, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc, ht]
  case sub =>
    obtain ⟨hsl, hsr⟩ := hss (by simp)
    have hrl : (r == l) = false := by simpa using Ne.symm hlr
    have hlr' : (l == r) = false := by simpa using hlr
    have hsl' : (s == l) = false := by simpa using hsl
    have hsr' : (s == r) = false := by simpa using hsr
    have hls : (l == s) = false := by simpa using Ne.symm hsl
    have hrs : (r == s) = false := by simpa using Ne.symm hsr
    have hm : u32Max = 4294967295 := rfl
    have hex : ∀ z : Int, -4294967296 ≤ z → z ≤ 8589934590 → exact z = .ok (.num z) := by
      intro z h1 h2; unfold exact; split
      · rfl
      · exfalso; unfold exactLimit at *; omega
    have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
      fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
    simp only [callFunction.eq_2, hr, hp, hb, bindParams]
    have hz := hex (x - y) (by omega) (by omega)
    by_cases hok : 0 ≤ Op.sub.apply x y ∧ Op.sub.apply x y ≤ u32Max
    · simp only [hok, and_self, ↓reduceIte]
      have hc : ¬ (x - y < 0) := by simp [Op.apply] at hok; omega
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc]
    · simp only [hok, ↓reduceIte]
      have hc : x - y < 0 := by simp [Op.apply] at hok; omega
      rcases isEmptyElse_cases hn with rfl | rfl <;> (try simp only [Op.apply]) <;>
      simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
        execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
        hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, ↓reduceIte, List.take, hc, ht]

def u32Nested (v : Name) (t1 t2 t3 : Stmt) : List Stmt :=
  [.branch (.isInteger (.var v))
    (.block [.branch (.bin .lt (.var v) (.lit (.num 0))) t1 none,
             .branch (.bin .gt (.var v) (.lit (.num 4294967295))) t2 none]) (some t3)]

def u32Or (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.or (.or (.not (.isInteger (.var v))) (.bin .lt (.var v) (.lit (.num 0))))
    (.bin .gt (.var v) (.lit (.num 4294967295)))) t none]

def boolCheck (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.bin .strictNe (.typeOf (.var v)) (.lit (.str "boolean"))) t none]

def bytesCheck (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.or (.not (.isBytes (.var v)))
    (.bin .gt (.field (.var v) "length") (.lit (.num 4294967295)))) t none]

def u64Check (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.or (.or (.bin .strictNe (.typeOf (.var v)) (.lit (.str "bigint")))
      (.bin .lt (.var v) (.lit (.big 0)))) (.bin .gt (.var v) (.lit (.big 18446744073709551615)))) t none]

def i32Check (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.or (.or (.or (.not (.isInteger (.var v))) (.bin .lt (.var v) (.lit (.num (-2147483648)))))
      (.bin .gt (.var v) (.lit (.num 2147483647)))) (.bin .strictNe (.var v) (.var v))) t none]

theorem guardTy?_spec {fn : Function} {t : Ty} (h : guardTy? fn = some t) :
    ∃ v, fn.params = [v] ∧
      ((t = .u32 ∧ ∃ t1 t2 t3, isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true ∧
          fn.body = u32Nested v t1 t2 t3) ∨
       (t = .u32 ∧ ∃ t1, isThrow t1 = true ∧ fn.body = u32Or v t1) ∨
       (t = .bool ∧ ∃ t1, isThrow t1 = true ∧ fn.body = boolCheck v t1) ∨
       (t = .bytes ∧ ∃ t1, isThrow t1 = true ∧ fn.body = bytesCheck v t1) ∨
       (t = .u64 ∧ ∃ t1, isThrow t1 = true ∧ fn.body = u64Check v t1) ∨
       (t = .i32 ∧ ∃ t1, isThrow t1 = true ∧ fn.body = i32Check v t1)) := by
  unfold guardTy? at h
  split at h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, h1, h2, h3⟩ := hc
      cases h
      exact ⟨_, hp, Or.inl ⟨rfl, _, _, _, h1, h2, h3, hb⟩⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inl ⟨rfl, _, h1, hb⟩)⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inr (Or.inl ⟨rfl, _, h1, hb⟩))⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, h1, hb⟩)))⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, h1, hb⟩))))⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, _, h1, hb⟩))))⟩
    · cases h
  · cases h

theorem guard_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {t : Ty} (hg : guardTy? fn = some t)
    (w : Value) (h : Heap) :
    callFunction 30 p path g [w] h = if okTy h w t then .ok (.undef, h) else .error .thrown := by
  obtain ⟨v, hp, hs⟩ := guardTy?_spec hg
  have ht : ∀ t1 : Stmt, isThrow t1 = true → ∀ ls f, 10 ≤ f → execStmt f p path' ls h t1 = .error .thrown :=
    fun t1 h1 ls f hf => execStmt_lift (throw_exec h1 ls h) thrown_ne_fuel hf
  simp only [callFunction.eq_2, hr, hp, bindParams]
  rcases hs with ⟨rfl, t1, t2, t3, h1, h2, h3, hb⟩ | ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ |
      ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ <;>
    simp only [hb, u32Nested, u32Or, boolCheck, bytesCheck, u64Check, i32Check]
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, ht t2 h2, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .u32 = true := (okTy_iff _ _ (by decide)).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        ht t3 h3, bind, Except.bind, pure, Except.pure]
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .u32 = true := (okTy_iff _ _ (by decide)).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w <;>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        binary, typeName, Lit.value, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · have hm : u32Max = 4294967295 := rfl
    cases w with
    | ref a =>
      cases ha : h[a]? with
      | none =>
        simp [okTy, ha, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr,
          lookup, List.find?, ht t1 h1, bind, Except.bind, pure, Except.pure]
      | some o =>
        cases o with
        | bytes cs =>
          by_cases hl : (cs.length : Int) > 4294967295
          · have : ¬ ((cs.length : Int) ≤ u32Max) := by rw [hm]; omega
            simp [okTy, ha, this, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7,
              evalExpr, lookup, List.find?, getField, binary, Lit.value, hl, ht t1 h1, bind, Except.bind,
              pure, Except.pure]
          · have : ((cs.length : Int) ≤ u32Max) := by rw [hm]; omega
            simp [okTy, ha, this, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7,
              evalExpr, lookup, List.find?, getField, binary, Lit.value, hl, bind, Except.bind,
              pure, Except.pure]
        | _ =>
          simp [okTy, ha, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr,
            lookup, List.find?, ht t1 h1, bind, Except.bind, pure, Except.pure]
    | _ =>
      simp [okTy, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup,
        List.find?, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w with
    | big n =>
      by_cases n1 : n < 0
      · have : okTy h (.big n) .u64 = false := by simp only [okTy, u64Max]; exact decide_eq_false (by omega)
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, typeName, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 18446744073709551615
        · have : okTy h (.big n) .u64 = false := by simp only [okTy, u64Max]; exact decide_eq_false (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, typeName, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.big n) .u64 = true := by simp only [okTy, u64Max]; exact decide_eq_true (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, typeName, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        binary, typeName, Lit.value, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w with
    | num n =>
      by_cases n1 : n < -2147483648
      · have : okTy h (.num n) .i32 = false := by simp only [okTy]; exact decide_eq_false (by omega)
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 2147483647
        · have : okTy h (.num n) .i32 = false := by simp only [okTy]; exact decide_eq_false (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .i32 = true := by simp only [okTy]; exact decide_eq_true (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        ht t1 h1, bind, Except.bind, pure, Except.pure]

/-- The same guard printed inline, on a local. -/
theorem guard_stmt {p : Program} {path : String} {q : Name} {st : Stmt} {t : Ty}
    (hg : guardTy? ⟨"", [q], [st]⟩ = some t) {ls : Locals} {w : Value} (hlk : lookup ls q = .ok w) (h : Heap) :
    execStmt 28 p path ls h st = if okTy h w t then .ok (.next, ls, h) else .error .thrown := by
  have hfind : ∃ bq, ls.find? (fun x => x.name == q) = some bq ∧ bq.value = w := by
    unfold lookup at hlk; split at hlk <;> simp_all
  obtain ⟨bq, hbq, hw⟩ := hfind
  obtain ⟨v, hp, hs⟩ := guardTy?_spec hg
  have ht : ∀ t1 : Stmt, isThrow t1 = true → ∀ ls f, 10 ≤ f → execStmt f p path ls h t1 = .error .thrown :=
    fun t1 h1 ls f hf => execStmt_lift (throw_exec h1 ls h) thrown_ne_fuel hf
  simp only [List.cons.injEq, and_true] at hp; subst hp
  rcases hs with ⟨rfl, t1, t2, t3, h1, h2, h3, hb⟩ | ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ |
      ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ <;>
    simp only [u32Nested, u32Or, boolCheck, bytesCheck, u64Check, i32Check, List.cons.injEq, and_true] at hb <;> subst hb
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, ht t2 h2, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .u32 = true := (okTy_iff _ _ (by decide)).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
        ht t3 h3, bind, Except.bind, pure, Except.pure]
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy h (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _ (by decide)).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .u32 = true := (okTy_iff _ _ (by decide)).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
        ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w <;>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
        binary, typeName, Lit.value, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · have hm : u32Max = 4294967295 := rfl
    cases w with
    | ref a =>
      cases ha : h[a]? with
      | none =>
        simp [okTy, ha, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr,
          hlk, hbq, hw, ht t1 h1, bind, Except.bind, pure, Except.pure]
      | some o =>
        cases o with
        | bytes cs =>
          by_cases hl : (cs.length : Int) > 4294967295
          · have : ¬ ((cs.length : Int) ≤ u32Max) := by rw [hm]; omega
            simp [okTy, ha, this, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7,
              evalExpr, hlk, hbq, hw, getField, binary, Lit.value, hl, ht t1 h1, bind, Except.bind,
              pure, Except.pure]
          · have : ((cs.length : Int) ≤ u32Max) := by rw [hm]; omega
            simp [okTy, ha, this, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7,
              evalExpr, hlk, hbq, hw, getField, binary, Lit.value, hl, bind, Except.bind,
              pure, Except.pure]
        | _ =>
          simp [okTy, ha, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr,
            hlk, hbq, hw, ht t1 h1, bind, Except.bind, pure, Except.pure]
    | _ =>
      simp [okTy, isBytesValue, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk,
        hbq, hw, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w with
    | big n =>
      by_cases n1 : n < 0
      · have : okTy h (.big n) .u64 = false := by simp only [okTy, u64Max]; exact decide_eq_false (by omega)
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
          binary, typeName, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 18446744073709551615
        · have : okTy h (.big n) .u64 = false := by simp only [okTy, u64Max]; exact decide_eq_false (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, typeName, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.big n) .u64 = true := by simp only [okTy, u64Max]; exact decide_eq_true (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, typeName, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
        binary, typeName, Lit.value, ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w with
    | num n =>
      by_cases n1 : n < -2147483648
      · have : okTy h (.num n) .i32 = false := by simp only [okTy]; exact decide_eq_false (by omega)
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 2147483647
        · have : okTy h (.num n) .i32 = false := by simp only [okTy]; exact decide_eq_false (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy h (.num n) .i32 = true := by simp only [okTy]; exact decide_eq_true (by omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, hlk, hbq, hw,
        ht t1 h1, bind, Except.bind, pure, Except.pure]


theorem sim_congr {α β : Type} {ps : Ctx} {lv : List Value} {T T' : STree α} {G : α → List Value → β → Prop}
    {C : Nat → Except Fault β} (he : T'.run ps lv = T.run ps lv) (hs : Sim ps lv T G C) : Sim ps lv T' G C := by
  unfold Sim at hs ⊢; rw [he]; exact hs

/-! ## Recognised branches -/

def bigintE (v : Name) : Expr := .bin .strictEq (.typeOf (.var v)) (.lit (.str "bigint"))

def indexGuardE (v : Name) (b : Int) : Expr :=
  .or (.or (.not (.or (bigintE v) (.isInteger (.var v)))) (.bin .lt (.var v) (.lit (.num 0))))
    (.bin .ge (.var v) (.lit (.num b)))

theorem tagTest?_spec {c : Expr} {q : Name} {name : String} (h : tagTest? c = some (q, name)) :
    c = .bin .strictEq (.field (.var q) "$tag") (.lit (.str name)) := by
  unfold tagTest? at h
  split at h <;> simp_all

theorem bigintTest?_spec {c : Expr} {v : Name} (h : bigintTest? c = some v) : c = bigintE v := by
  unfold bigintTest? at h; split at h <;> simp_all [bigintE]

theorem indexGuard?_spec {c : Expr} {v : Name} {b : Int} (h : indexGuard? c = some (v, b)) :
    c = indexGuardE v b := by
  unfold indexGuard? at h
  split at h
  · rename_i t v2 v3 v4 b'
    cases ht : bigintTest? t with
    | none => simp [ht] at h
    | some v' =>
      simp only [ht] at h
      split at h
      · rename_i hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [bigintTest?_spec ht]; rfl
      · cases h
  · cases h

theorem hasTy_not_bigint {v : Value} {t : Ty} (h : hasTy v t) (ht : t ≠ .u64) : typeName v ≠ "bigint" := by
  cases v <;> cases t <;> simp_all [hasTy, typeName]

theorem eval_bigint {p : Program} {path : String} {ls : Locals} {h : Heap} {v : Name} {x : Value}
    (hl : lookup ls v = .ok x) (this : typeName x ≠ "bigint") (f : Nat) :
    evalExpr (f + 3) p path ls h (bigintE v) = .ok (.bool false, h) := by
  simp [bigintE, evalExpr.eq_16, evalExpr.eq_14, evalExpr.eq_6, evalExpr.eq_2, hl, binary, Lit.value, this,
    bind, Except.bind, pure, Except.pure]

theorem eval_index_guard {p : Program} {path : String} {ls : Locals} {h : Heap} {v : Name} {x : Int}
    (hl : lookup ls v = .ok (.num x)) (hx : 0 ≤ x) (b : Int) (f : Nat) :
    evalExpr (f + 7) p path ls h (indexGuardE v b) = .ok (.bool (decide (x ≥ b)), h) := by
  have hb := eval_bigint (p := p) (path := path) (h := h) hl (by simp [typeName]) f
  have hx' : ¬ x < 0 := by omega
  simp only [indexGuardE] at *
  simp [evalExpr.eq_18, evalExpr.eq_15, evalExpr.eq_11, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, hl, hb,
    binary, Lit.value, hx', bind, Except.bind, pure, Except.pure]

/-! ## Denotations survive new locals -/

section
variable {ps : Ctx} {base : Nat}

theorem den_append {lv : List Value} (more : List Value) :
    ∀ {v : SVal} {w : Value}, SVal.Den ps base lv v w → SVal.Den ps base (lv ++ more) v w
  | .scalar s t, w, ⟨he, ht⟩ => ⟨evalE_append ps lv more s w he, ht⟩
  | .undef, _, h => h
  | .ref _, _, h => h
  | .bytes _, _, h => h
  | .havoc, _, h => h
  | .null, _, h => h
  | .str _, _, h => h
  | .pobj _ _, _, h => h
  | .ppay _ _, _, h => h
  | .ptoken _ _ _, _, h => h
  | .pcell _, _, h => h
  | .pmap _ _, _, h => h
  | .parsed _ t, _, ⟨x, he, hl, hv⟩ => ⟨x, evalE_append ps lv more t _ he, hl, hv⟩

theorem envDen_append {lv : List Value} (more : List Value) {env : SEnv} {ls : Locals}
    (h : EnvDen ps base lv env ls) : EnvDen ps base (lv ++ more) env ls :=
  L2.imp (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, den_append more h3⟩) h

theorem fieldsDen_append {lv : List Value} (more : List Value) {r : SRecord} {fs : List (Name × Value)}
    (h : FieldsDen ps base lv r fs) : FieldsDen ps base (lv ++ more) r fs :=
  L2.imp (fun _ _ ⟨h1, h2⟩ => ⟨h1, den_append more h2⟩) h

theorem callerHeap_append {lv : List Value} (more : List Value) {l : Option MapLog} {H : Heap}
    (h : callerHeap ps lv l = some H) : callerHeap ps (lv ++ more) l = some H := by
  cases l with
  | none => exact h
  | some l =>
    simp only [callerHeap, bind, Option.bind] at h ⊢
    cases hm : mapRef ps l.store l.param with
    | none => simp [hm] at h
    | some m =>
      cases ha : mapAfter ps lv l.store l.param l.writes with
      | none => simp [hm, ha] at h
      | some en =>
        simp only [hm, ha] at h
        simp only [mapAfter_append ps lv more _ _ _ en ha]
        exact h

theorem cellAt_append {lv : List Value} (more : List Value) {c : Option (Nat × SExpr)} {a : Nat} {o : Obj}
    {h : Heap} (hc : CellAt ps lv c a o h) : CellAt ps (lv ++ more) c a o h := by
  match c with
  | none => exact hc
  | some (i, e) =>
    by_cases hi : ps.args[i]? = some (.ref a)
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢
      obtain ⟨fs, t, ho, he, hh⟩ := hc
      exact ⟨fs, t, ho, evalE_append ps lv more e _ he, hh⟩
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢; exact hc

/-- `CellAt` depends on the heap only at `a`. -/
theorem cellAt_heap {lv : List Value} {c : Option (Nat × SExpr)} {a : Nat} {o : Obj} {h h' : Heap}
    (heq : h'[a]? = h[a]?) (hc : CellAt ps lv c a o h) : CellAt ps lv c a o h' := by
  match c with
  | none => simp only [CellAt] at hc ⊢; rw [heq]; exact hc
  | some (i, e) =>
    by_cases hi : ps.args[i]? = some (.ref a)
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢
      obtain ⟨fs, t, ho, he, hh⟩ := hc
      exact ⟨fs, t, ho, he, by rw [heq]; exact hh⟩
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢; rw [heq]; exact hc

theorem heapDen_append {lv : List Value} (more : List Value) {sh : SHeap} {h : Heap}
    (hh : HeapDen ps base lv sh h) : HeapDen ps base (lv ++ more) sh h :=
  ⟨hh.1, fun a r hr => let ⟨fs, h1, h2⟩ := hh.2.1 a r hr; ⟨fs, h1, fieldsDen_append more h2⟩,
    let ⟨H, h1, h2⟩ := hh.2.2
    ⟨H, callerHeap_append more h1, fun a o ha hH => cellAt_append more (h2 a o ha hH)⟩⟩

theorem applyWrites_below (L M : List Value) : ∀ (w : List (Nat × Nat)) (en : List (Value × Value)),
    (w.all fun (k, v) => decide (k < L.length) && decide (v < L.length)) = true →
    applyWrites (L ++ M) en w = applyWrites L en w
  | [], _, _ => rfl
  | (k, v) :: rest, en, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [applyWrites, List.getElem?_append_left h.1.1, List.getElem?_append_left h.1.2]
    cases L[k]? <;> cases L[v]? <;> simp [bind, Option.bind, applyWrites_below L M rest _ h.2]

theorem mapAfter_below (L M : List Value) (s i : Nat) (w : List (Nat × Nat))
    (h : (w.all fun (k, v) => decide (k < L.length) && decide (v < L.length)) = true) :
    mapAfter ps (L ++ M) s i w = mapAfter ps L s i w := by
  simp only [mapAfter, bind, Option.bind]
  cases mapEntries ps s i <;> simp [applyWrites_below L M w _ h]

theorem evalE_below (L M : List Value) : ∀ s : SExpr, SExpr.below L.length s = true →
    evalE ps (L ++ M) s = evalE ps L s
  | .param _, _ => rfl
  | .local i, h => by
    simp only [SExpr.below, decide_eq_true_eq] at h
    simp [evalE, List.getElem?_append_left h]
  | .lit _, _ => rfl
  | .boolean _, _ => rfl
  | .less a b, h | .greater a b, h | .lessEq a b, h | .greaterEq a b, h | .equal a b, h
  | .different a b, h | .plus a b, h | .rem a b, h | .bit _ a b, h | .sum _ a b, h
  | .shl a b, h | .shr a b, h | .concat a b, h | .parseOr _ a b, h => by
    simp only [SExpr.below, Bool.and_eq_true] at h
    simp only [evalE, evalE_below L M a h.1, evalE_below L M b h.2]
  | .not a, h | .toU32 a, h | .toBig a, h | .narrowBig _ a, h => by
    simp only [SExpr.below] at h
    simp only [evalE, evalE_below L M a h]
  | .byteLen _, _ => rfl
  | .null, _ => rfl
  | .undef, _ => rfl
  | .str _, _ => rfl
  | .pfield _ _, _ => rfl
  | .tagIs _ _, _ | .big _, _ => rfl
  | .byteAt _ a, h => by
    simp only [SExpr.below] at h
    simp only [evalE, evalE_below L M a h]
  | .mapHas _ _ w a, h | .mapGet _ _ w a, h => by
    simp only [SExpr.below, Bool.and_eq_true] at h
    simp only [evalE, evalE_below L M a h.2, mapAfter_below L M _ _ w h.1]
  | .mapSize _ _ w, h => by
    simp only [SExpr.below] at h
    simp only [evalE, mapAfter_below L M _ _ w h]

theorem den_below {L M : List Value} {v : SVal} {w : Value} (hb : SVal.below L.length v = true)
    (h : SVal.Den ps base (L ++ M) v w) : SVal.Den ps base L v w := by
  cases v with
  | scalar s t =>
    simp only [SVal.below] at hb
    exact ⟨by rw [← evalE_below L M s hb]; exact h.1, h.2⟩
  | parsed sg t =>
    simp only [SVal.below] at hb
    obtain ⟨x, he, hl, hv⟩ := h
    exact ⟨x, by rw [← evalE_below L M t hb]; exact he, hl, hv⟩
  | _ => exact h

theorem callerHeap_below {L M : List Value} {l : Option MapLog} (hb : l.all (MapLog.below L.length) = true) :
    callerHeap ps (L ++ M) l = callerHeap ps L l := by
  cases l with
  | none => rfl
  | some l =>
    simp only [Option.all_some, MapLog.below] at hb
    simp only [callerHeap, mapAfter_below L M _ _ _ hb]

theorem cellAt_below {L M : List Value} {c : Option (Nat × SExpr)} {a : Nat} {o : Obj} {h : Heap}
    (hb : (c.all fun (_, e) => SExpr.below L.length e) = true)
    (hc : CellAt ps (L ++ M) c a o h) : CellAt ps L c a o h := by
  match c with
  | none => exact hc
  | some (i, e) =>
    simp only [Option.all_some] at hb
    by_cases hi : ps.args[i]? = some (.ref a)
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢
      obtain ⟨fs, t, ho, he, hh⟩ := hc
      exact ⟨fs, t, ho, by rw [← evalE_below L M e hb]; exact he, hh⟩
    · simp only [CellAt, hi, ↓reduceIte] at hc ⊢; exact hc

theorem heapDen_below {L M : List Value} {sh : SHeap} {h : Heap} (hb : SHeap.below L.length sh = true)
    (hh : HeapDen ps base (L ++ M) sh h) : HeapDen ps base L sh h := by
  simp only [SHeap.below, Bool.and_eq_true] at hb
  refine ⟨hh.1, fun a r hr => ?_, ?_⟩
  rotate_left
  · obtain ⟨H, h1, h2⟩ := hh.2.2
    exact ⟨H, by rw [← callerHeap_below hb.1.2]; exact h1, fun a o ha hH => cellAt_below hb.2 (h2 a o ha hH)⟩
  obtain ⟨fs, h1, h2⟩ := hh.2.1 a r hr
  have hr' : r ∈ sh.objs := List.mem_of_getElem? hr
  have hall : r.fields.all (fun (_, v) => SVal.below L.length v) = true := by
    simp only [List.all_eq_true] at hb
    simpa [List.all_eq_true] using hb.1.1 r hr'
  refine ⟨fs, h1, ?_⟩
  clear h1 hr hr'
  generalize r.fields = rf at h2 hall
  induction h2 with
  | nil => exact .nil
  | cons hd _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact .cons ⟨hd.1, den_below hall.1 hd.2⟩ (ih hall.2)

theorem den_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {v : SVal} {w : Value}
    (h : SVal.Den ps base lv v w) : SVal.Den ps base lv' v w := by
  obtain ⟨more, rfl⟩ := ext; exact den_append more h

theorem envDen_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {env : SEnv} {ls : Locals}
    (h : EnvDen ps base lv env ls) : EnvDen ps base lv' env ls := by
  obtain ⟨more, rfl⟩ := ext; exact envDen_append more h

theorem heapDen_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {sh : SHeap} {h : Heap}
    (hh : HeapDen ps base lv sh h) : HeapDen ps base lv' sh h := by
  obtain ⟨more, rfl⟩ := ext; exact heapDen_append more hh

/-! ## Locals -/

theorem lookupS_sound {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    {x : Name} {v : SVal} (hl : lookupS env x = some v) :
    ∃ w, lookup ls x = .ok w ∧ SVal.Den ps base lv v w := by
  induction he with
  | nil => simp [lookupS] at hl
  | @cons s b env ls hsb _ ih =>
    obtain ⟨hn, hc, hv⟩ := hsb
    by_cases hx : (s.name == x) = true
    · have hb : (b.name == x) = true := by rw [← hn]; exact hx
      simp only [lookupS, List.find?, hx, Option.map_some, Option.some.injEq] at hl
      subst hl
      exact ⟨b.value, by simp [lookup, List.find?, hb], hv⟩
    · have hb : (b.name == x) = false := by rw [← hn]; simpa using hx
      have hx' : (s.name == x) = false := by simpa using hx
      simp only [lookupS, List.find?, hx'] at hl
      obtain ⟨w, h1, h2⟩ := ih hl
      exact ⟨w, by simpa [lookup, List.find?, hb] using h1, h2⟩

theorem any_den {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls) (x : Name) :
    env.any (·.name == x) = ls.any (·.name == x) := by
  induction he with
  | nil => rfl
  | cons hsb _ ih => simp only [List.any_cons, ih, hsb.1]

theorem refineS_sound {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    {x : Name} {w : Value} (hw : lookup ls x = .ok w) {v' : SVal} (hv' : SVal.Den ps base lv v' w) :
    EnvDen ps base lv (refineS env x v') ls := by
  induction he with
  | nil => exact .nil
  | @cons s b env ls hsb htl ih =>
    obtain ⟨hn, hc, hv⟩ := hsb
    by_cases hx : (s.name == x) = true
    · have hb : (b.name == x) = true := by rw [← hn]; exact hx
      simp only [lookup, List.find?, hb, Except.ok.injEq] at hw
      subst hw
      simp only [refineS, hx, ↓reduceIte]
      exact .cons ⟨hn, hc, hv'⟩ htl
    · have hb : (b.name == x) = false := by rw [← hn]; simpa using hx
      have hx' : (s.name == x) = false := by simpa using hx
      simp only [lookup, List.find?, hb] at hw
      simp only [refineS, hx', Bool.false_eq_true, ↓reduceIte]
      exact .cons ⟨hn, hc, hv⟩ (ih hw)

theorem lookup_filter_ne {β : Type} : ∀ (l : List (Name × β)) (name n : Name), n ≠ name →
    (l.filter (·.1 ≠ name)).lookup n = l.lookup n
  | [], _, _, _ => rfl
  | (k, v) :: l, name, n, hne => by
    have ih := lookup_filter_ne l name n hne
    by_cases hk : k = name
    · subst hk
      have : (n == k) = false := by simpa using hne
      simp only [List.filter, List.lookup, this, decide_true, Bool.not_true]
      simpa using ih
    · have hd : decide (k ≠ name) = true := by simpa using hk
      simp only [List.filter, hd, List.lookup]
      cases n == k
      · exact ih
      · rfl
theorem storeS_sound {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    {x : Name} {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) {env' : SEnv}
    (hs : storeS env x v = some env') : ∃ ls', store ls x w = .ok ls' ∧ EnvDen ps base lv env' ls' := by
  induction he generalizing env' with
  | nil => simp [storeS] at hs
  | @cons s b env ls hsb _ ih =>
    obtain ⟨hn, hc, hv'⟩ := hsb
    by_cases hx : (s.name == x) = true
    · have hb : (b.name == x) = true := by rw [← hn]; exact hx
      simp only [storeS, hx, ↓reduceIte] at hs
      by_cases hk : s.constant = true
      · simp [hk] at hs
      · have hk' : b.constant = false := by
          cases h : b.constant
          · rfl
          · exact absurd (hc h) hk
        rw [if_neg hk, Option.some.injEq] at hs
        subst hs
        refine ⟨{ b with value := w } :: ls, ?_, .cons ⟨hn, hc, hv⟩ (by assumption)⟩
        simp only [store, hb, hk', ↓reduceIte]; rfl
    · have hb : (b.name == x) = false := by rw [← hn]; simpa using hx
      have hx' : (s.name == x) = false := by simpa using hx
      simp only [storeS, hx', Bool.false_eq_true, ↓reduceIte] at hs
      cases hr : storeS env x v with
      | none => simp [hr] at hs
      | some env'' =>
        simp only [hr, Option.map_eq_map, Option.map_some, Option.some.injEq] at hs
        subst hs
        obtain ⟨ls', h1, h2⟩ := ih hr
        exact ⟨b :: ls', by simp [store, hb, h1, bind, Except.bind, pure, Except.pure], .cons ⟨hn, hc, hv'⟩ h2⟩

theorem envDen_snoc {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    (x : Name) (c : Bool) {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) :
    EnvDen ps base lv (env ++ [⟨x, c, v⟩]) (ls ++ [⟨x, c, w⟩]) :=
  L2.append he (.cons ⟨rfl, id, hv⟩ .nil)

/-! ## The heap -/

theorem fields_lookup {lv : List Value} {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs)
    {k : Name} {v : SVal} (hk : r.lookup k = some v) : ∃ w, fs.lookup k = some w ∧ SVal.Den ps base lv v w := by
  induction hr with
  | nil => simp [List.lookup] at hk
  | @cons a b r fs hab _ ih =>
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨ka, va⟩ := a
    obtain ⟨kb, vb⟩ := b
    simp only at h1 h2
    subst h1
    by_cases hx : k = ka
    · subst hx; simp [List.lookup] at hk ⊢; subst hk; exact h2
    · have : (k == ka) = false := by simpa using hx
      simp only [List.lookup, this] at hk ⊢
      exact ih hk

theorem fields_set {lv : List Value} {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs)
    (k : Name) {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) :
    FieldsDen ps base lv (setFieldS r k v) (setFieldIn fs k w) := by
  induction hr with
  | nil => exact .cons ⟨rfl, hv⟩ .nil
  | @cons a b r fs hab _ ih =>
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨ka, va⟩ := a
    obtain ⟨kb, vb⟩ := b
    simp only at h1 h2
    subst h1
    by_cases hx : ka = k
    · subst hx; simp only [setFieldS, setFieldIn, beq_self_eq_true, ↓reduceIte]; exact .cons ⟨rfl, hv⟩ (by assumption)
    · have : (ka == k) = false := by simpa using hx
      simp only [setFieldS, setFieldIn, this, Bool.false_eq_true, ↓reduceIte]
      exact .cons ⟨rfl, h2⟩ ih

/-- Before any cell write, the caller's objects are as `callerHeap` has them. -/
theorem callerKeeps {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (hcell : sh.cell = none) :
    ∃ H, callerHeap ps lv sh.log = some H ∧ ∀ a (o : Obj), a < base → H[a]? = some o → h[a]? = some o := by
  obtain ⟨H, hH, hc⟩ := hh.2.2
  exact ⟨H, hH, fun a o ha hH' => by have := hc a o ha hH'; rw [hcell] at this; exact this⟩

/-- `callerHeap` changes only `Map`s. -/
theorem callerHeap_keeps {lv : List Value} {l : Option MapLog} {H : Heap} (hH : callerHeap ps lv l = some H)
    {a : Nat} {o : Obj} (hpa : ps.heap[a]? = some o) (hno : ∀ en, o ≠ .map en) : H[a]? = some o := by
  cases l with
  | none => simp only [callerHeap, Option.some.injEq] at hH; subst hH; exact hpa
  | some l =>
    simp only [callerHeap, bind, Option.bind] at hH
    cases hm : mapRef ps l.store l.param with
    | none => simp [hm] at hH
    | some m =>
      cases ha : mapAfter ps lv l.store l.param l.writes with
      | none => simp [hm, ha] at hH
      | some en =>
        simp only [hm, ha, pure, Option.some.injEq] at hH; subst hH
        have hmap : ∃ en', ps.heap[m]? = some (.map en') := by
          simp only [mapAfter, mapEntries, hm, bind, Option.bind] at ha
          cases hpm : ps.heap[m]? with
          | none => simp [hpm] at ha
          | some o' => cases o' <;> simp [hpm] at ha ⊢
        obtain ⟨en', hen'⟩ := hmap
        have hne : m ≠ a := by
          rintro rfl; rw [hpa] at hen'; cases hen'; exact hno _ rfl
        rw [List.getElem?_set_ne hne]; exact hpa

/-- Caller objects other than `Map`s are as the caller left them. -/
theorem heapDen_caller {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (hcell : sh.cell = none)
    {a : Nat} {o : Obj} (hab : a < base) (hpa : ps.heap[a]? = some o) (hno : ∀ en, o ≠ .map en) :
    h[a]? = some o := by
  obtain ⟨H, hH, hc⟩ := callerKeeps hh hcell
  exact hc a o hab (callerHeap_keeps hH hpa hno)

theorem lookup_setFieldIn_self : ∀ (fs : List (Name × Value)) (k : Name) (v : Value),
    (setFieldIn fs k v).lookup k = some v
  | [], k, v => by simp [setFieldIn, List.lookup]
  | (k', v') :: rest, k, v => by
    by_cases hk : k' = k
    · subst hk; simp [setFieldIn, List.lookup]
    · have : (k' == k) = false := by simpa using hk
      have h2 : (k == k') = false := by simpa using (Ne.symm hk)
      simp only [setFieldIn, this, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, h2]
      exact lookup_setFieldIn_self rest k v

/-- `cell.value` for the cell argument `i`: the string it holds now. -/
theorem cell_read {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h) {i : Nat} {w : Value}
    (hw : CellArg ps base i w) {e : SExpr} (he : cellNow sh i = some e) :
    ∃ t, getField h w "value" = .ok (.str t) ∧ evalE ps lv e = some (.str t) := by
  obtain ⟨harg, a, fs, t, rfl, hab, hpa, hval⟩ := hw
  obtain ⟨H, hH, hc⟩ := hh.2.2
  have hHa := callerHeap_keeps hH hpa (by intro _ h; cases h)
  have hca := hc a _ hab hHa
  unfold cellNow at he
  cases hcl : sh.cell with
  | none =>
    rw [hcl] at he hca; simp only [Option.some.injEq] at he; subst he
    simp only [CellAt] at hca
    exact ⟨t, by simp [getField, hca, hval], by simp [evalE, fieldOf, harg, hpa, hval]⟩
  | some c =>
    obtain ⟨j, e'⟩ := c
    rw [hcl] at he hca
    simp only at he
    split at he
    · rename_i hji; subst hji
      simp only [Option.some.injEq] at he; subst he
      simp only [CellAt, harg, ↓reduceIte] at hca
      obtain ⟨fs', t', ho, he', hh'⟩ := hca
      cases ho
      exact ⟨t', by simp [getField, hh', lookup_setFieldIn_self], he'⟩
    · cases he

theorem setFieldIn_twice : ∀ (fs : List (Name × Value)) (k : Name) (x y : Value),
    setFieldIn (setFieldIn fs k x) k y = setFieldIn fs k y
  | [], k, x, y => by simp [setFieldIn]
  | (k', v') :: rest, k, x, y => by
    by_cases hk : k' = k
    · subst hk; simp [setFieldIn]
    · have : (k' == k) = false := by simpa using hk
      simp only [setFieldIn, this, Bool.false_eq_true, ↓reduceIte]
      rw [setFieldIn_twice rest k x y]

/-- `cell.value = t` for the cell argument `i`: the heap where the cell now
holds `t`, and nothing else changed. -/
theorem cell_write {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h) {i : Nat} {w : Value}
    (hw : CellArg ps base i w) (hci : (sh.cell.all fun (j, _) => j = i) = true) {e : SExpr} {t : String}
    (het : evalE ps lv e = some (.str t)) :
    ∃ h', setField h w "value" (.str t) = .ok h' ∧ HeapDen ps base lv { sh with cell := some (i, e) } h' := by
  obtain ⟨harg, a, fs, t0, rfl, hab, hpa, hval⟩ := hw
  obtain ⟨H, hH, hc⟩ := hh.2.2
  have hHa := callerHeap_keeps hH hpa (by intro _ h; cases h)
  have hca := hc a _ hab hHa
  have hcur : ∃ cur, h[a]? = some (.record cur) ∧
      setFieldIn cur "value" (.str t) = setFieldIn fs "value" (.str t) := by
    cases hcl : sh.cell with
    | none => rw [hcl] at hca; exact ⟨fs, hca, rfl⟩
    | some c =>
      obtain ⟨j, e'⟩ := c
      rw [hcl] at hca hci
      simp only [Option.all_some, decide_eq_true_eq] at hci; subst hci
      simp only [CellAt, harg, ↓reduceIte] at hca
      obtain ⟨fs', t', ho, -, hh'⟩ := hca
      cases ho
      exact ⟨_, hh', setFieldIn_twice _ _ _ _⟩
  obtain ⟨cur, hcur, hcurw⟩ := hcur
  have hlt : a < h.length := (List.getElem?_eq_some_iff.mp hcur).1
  refine ⟨h.set a (.record (setFieldIn cur "value" (.str t))), by simp [setField, hcur], ?_, ?_, ?_⟩
  · simp [hh.1]
  · intro b r hr
    obtain ⟨fs', h1, h2⟩ := hh.2.1 b r hr
    exact ⟨fs', by rw [List.getElem?_set_ne (by omega)]; exact h1, h2⟩
  · refine ⟨H, hH, fun a' o ha' hH' => ?_⟩
    by_cases heq : a' = a
    · subst heq
      rw [hHa] at hH'; cases hH'
      simp only [CellAt, harg, ↓reduceIte]
      exact ⟨fs, t, rfl, het, by rw [List.getElem?_set_self hlt, hcurw]⟩
    · have hne : ¬ ps.args[i]? = some (.ref a') := by
        rw [harg]; intro hx; cases hx; exact heq rfl
      simp only [CellAt, hne, ↓reduceIte]
      rw [List.getElem?_set_ne (Ne.symm heq)]
      have hold := hc a' o ha' hH'
      cases hcl : sh.cell with
      | none => rw [hcl] at hold; exact hold
      | some c =>
        obtain ⟨j, e'⟩ := c
        rw [hcl] at hold hci
        simp only [Option.all_some, decide_eq_true_eq] at hci; subst hci
        simp only [CellAt, hne, ↓reduceIte] at hold
        exact hold

theorem getField_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    {a : Nat} {r : SObject} (ha : sh.objs[a]? = some r) {k : Name} {v : SVal} (hk : r.fields.lookup k = some v) :
    ∃ w, getField h (.ref (base + a)) k = .ok w ∧ SVal.Den ps base lv v w := by
  obtain ⟨fs, h1, h2⟩ := hh.2.1 a r ha
  obtain ⟨w, h3, h4⟩ := fields_lookup h2 hk
  exact ⟨w, by cases hk : r.kind <;> simp [getField, h1, hk, ObjectKind.make, h3], h4⟩

theorem setField_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    {a : Nat} {r : SObject} (ha : sh.objs[a]? = some r) (k : Name) {v : SVal} {w : Value}
    (hv : SVal.Den ps base lv v w)
    (writable : r.kind = .record ∨ (r.fields.lookup k).isSome = true) :
    ∃ h', setField h (.ref (base + a)) k w = .ok h' ∧
      HeapDen ps base lv { sh with objs := sh.objs.set a { r with fields := setFieldS r.fields k v } } h' := by
  obtain ⟨fs, h1, h2⟩ := hh.2.1 a r ha
  refine ⟨h.set (base + a) (r.kind.make (setFieldIn fs k w)), ?_, ?_, ?_, ?_⟩
  · cases hk : r.kind with
    | record => simp [setField, h1, hk, ObjectKind.make]
    | dense =>
      have hs := writable.resolve_left (by simp [hk])
      obtain ⟨old, ho⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨_, hw, _⟩ := fields_lookup h2 ho
      simp [setField, h1, hk, ObjectKind.make, hw]
  · simp [hh.1]
  · intro b r' hb
    by_cases hab : b = a
    · subst hab
      have hlt : b < sh.objs.length := by
        rcases Nat.lt_or_ge b sh.objs.length with hl | hl
        · exact hl
        · rw [List.getElem?_eq_none hl] at ha; cases ha
      simp only [List.getElem?_set_self hlt, Option.some.injEq] at hb
      subst hb
      have hlt' : base + b < h.length := by rw [hh.1]; omega
      exact ⟨_, by simp [List.getElem?_set_self hlt'], fields_set h2 k hv⟩
    · rw [List.getElem?_set_ne (Ne.symm hab)] at hb
      rw [List.getElem?_set_ne (by omega)]
      exact hh.2.1 b r' hb
  · obtain ⟨H, hH, hc⟩ := hh.2.2
    refine ⟨H, hH, fun a' cs ha' hc' => cellAt_heap (List.getElem?_set_ne (by omega)) (hc a' cs ha' hc')⟩

theorem alloc_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (kind : ObjectKind) {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs) :
    HeapDen ps base lv { sh with objs := sh.objs ++ [⟨kind, r⟩] } (h ++ [kind.make fs]) ∧ h.length = base + sh.objs.length := by
  refine ⟨⟨by simp [hh.1]; omega, ?_, ?_⟩, hh.1⟩
  rotate_left
  · obtain ⟨H, hH, hc⟩ := hh.2.2
    refine ⟨H, hH, fun a' cs ha' hc' => ?_⟩
    have : a' < h.length := by rw [hh.1]; omega
    exact cellAt_heap (List.getElem?_append_left this) (hc a' cs ha' hc')
  intro a r' ha
  rcases Nat.lt_or_ge a sh.objs.length with hl | hl
  · rw [List.getElem?_append_left hl] at ha
    obtain ⟨fs', h1, h2⟩ := hh.2.1 a r' ha
    have hl' : base + a < h.length := by rw [hh.1]; omega
    exact ⟨fs', by rw [List.getElem?_append_left hl']; exact h1, h2⟩
  · rw [List.getElem?_append_right hl] at ha
    have : a - sh.objs.length = 0 := by
      rcases Nat.lt_or_ge (a - sh.objs.length) 1 with h0 | h0
      · omega
      · rw [List.getElem?_eq_none (by simpa using h0)] at ha; cases ha
    simp only [this, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    have hl' : h.length ≤ base + a := by rw [hh.1]; omega
    refine ⟨fs, ?_, hr⟩
    rw [List.getElem?_append_right hl']
    have : base + a - h.length = 0 := by rw [hh.1]; omega
    simp [this]

/-! ## Writes to a caller's `Map` -/

theorem applyWrites_snoc (L : List Value) (k v : Nat) :
    ∀ (w : List (Nat × Nat)) (en : List (Value × Value)),
      applyWrites L en (w ++ [(k, v)]) = (applyWrites L en w).bind fun e => do
        return setEntry e (← L[k]?) (← L[v]?)
  | [], en => by
    simp only [List.nil_append, applyWrites, Option.bind_some]
    cases L[k]? <;> cases L[v]? <;> rfl
  | (k', v') :: rest, en => by
    simp only [List.cons_append, applyWrites]
    cases L[k']? <;> cases L[v']?
    · rfl
    · rfl
    · rfl
    · exact applyWrites_snoc L k v rest _

/-- The `Map` of token argument `i` as the code has left it so far: its entries
after the logged writes, at its address in the concrete heap. -/
theorem cur_map {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (hcell : sh.cell = none) {s i m : Nat}
    {w : List (Nat × Nat)} {en0 : List (Value × Value)} (hw : logWrites sh s i = some w)
    (hm : mapRef ps s i = some m) (hmb : m < base) (hpm : ps.heap[m]? = some (.map en0)) :
    ∃ en, mapAfter ps lv s i w = some en ∧ h[m]? = some (.map en) ∧
      ∀ a o, a < base → a ≠ m → ps.heap[a]? = some o → h[a]? = some o := by
  obtain ⟨H, hH, hc⟩ := callerKeeps hh hcell
  have hme : mapEntries ps s i = some en0 := by simp [mapEntries, hm, hpm]
  have hml : m < ps.heap.length := (List.getElem?_eq_some_iff.mp hpm).1
  unfold logWrites at hw
  cases hl : sh.log with
  | none =>
    rw [hl] at hw hH
    simp only [Option.some.injEq] at hw; subst hw
    simp only [callerHeap, Option.some.injEq] at hH; subst hH
    exact ⟨en0, by simp [mapAfter, hme, applyWrites], hc m _ hmb hpm, fun a o ha _ hpa => hc a o ha hpa⟩
  | some l =>
    rw [hl] at hw hH
    simp only at hw
    split at hw
    · rename_i hli
      obtain ⟨rfl, rfl⟩ := hli
      simp only [Option.some.injEq] at hw; subst hw
      simp only [callerHeap, hm, bind, Option.bind] at hH
      cases ha : mapAfter ps lv l.store l.param l.writes with
      | none => simp [ha] at hH
      | some en =>
        simp only [ha, pure, Option.some.injEq] at hH; subst hH
        refine ⟨en, rfl, hc m _ hmb (by simp [List.getElem?_set_self hml]), fun a o hab hne hpa => ?_⟩
        exact hc a o hab (by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hpa)
    · cases hw

/-- After `map.set(key, value)` on the token's `Map`, with the key and value
bound as locals `n` and `n + 1`. -/
theorem write_heapDen {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (hcell : sh.cell = none) {s i m n : Nat}
    {w : List (Nat × Nat)} {en0 en : List (Value × Value)} (hw : logWrites sh s i = some w)
    (hm : mapRef ps s i = some m) (hmb : m < base) (hpm : ps.heap[m]? = some (.map en0))
    (ha : mapAfter ps lv s i w = some en)
    (hold : ∀ a o, a < base → a ≠ m → ps.heap[a]? = some o → h[a]? = some o)
    (hn : lv.length = n) (kv vv : Value) :
    HeapDen ps base (lv ++ [kv, vv]) { sh with log := some ⟨s, i, w ++ [(n, n + 1)]⟩ }
      (h.set m (.map (setEntry en kv vv))) := by
  have hml : m < ps.heap.length := (List.getElem?_eq_some_iff.mp hpm).1
  refine ⟨by simp [hh.1], fun a r hr => ?_, ?_⟩
  · obtain ⟨fs, h1, h2⟩ := hh.2.1 a r hr
    exact ⟨fs, by rw [List.getElem?_set_ne (by omega)]; exact h1, fieldsDen_append _ h2⟩
  · have ha' : mapAfter ps (lv ++ [kv, vv]) s i (w ++ [(n, n + 1)]) = some (setEntry en kv vv) := by
      cases he : mapEntries ps s i with
      | none => simp [mapAfter, he] at ha
      | some e0 =>
        simp only [mapAfter, he, bind, Option.bind] at ha ⊢
        rw [applyWrites_snoc, applyWrites_append _ _ w e0 en ha]
        subst hn
        simp
    refine ⟨ps.heap.set m (.map (setEntry en kv vv)), by simp [callerHeap, hm, ha', pure], fun a o hab hpa => ?_⟩
    simp only [hcell, CellAt]
    by_cases hne : a = m
    · subst hne
      simp only [List.getElem?_set_self hml, Option.some.injEq] at hpa; subst hpa
      have : a < h.length := by rw [hh.1]; omega
      simp [List.getElem?_set_self this]
    · rw [List.getElem?_set_ne (Ne.symm hne)] at hpa
      rw [List.getElem?_set_ne (Ne.symm hne)]
      exact hold a o hab hne hpa

/-! ## Expressions without effects -/

theorem eval_max {p : Program} {path : String} {ls : Locals} {h : Heap} {e : Expr} {f g : Nat}
    {r : Value × Heap} (run : evalExpr f p path ls h e = .ok r) : evalExpr (max f g) p path ls h e = .ok r :=
  evalExpr_lift run ok_ne_fuel (Nat.le_max_left _ _)

theorem eval_max' {p : Program} {path : String} {ls : Locals} {h : Heap} {e : Expr} {f g : Nat}
    {r : Value × Heap} (run : evalExpr f p path ls h e = .ok r) : evalExpr (max g f) p path ls h e = .ok r :=
  evalExpr_lift run ok_ne_fuel (Nat.le_max_right _ _)

theorem den_u32 {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .u32) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) ∧ 0 ≤ x ∧ x ≤ u32Max := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, rfl, hx⟩ := hasTy_u32 h2
  exact ⟨x, rfl, h1, hx⟩

theorem den_u64 {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .u64) w) :
    ∃ x, w = .big x ∧ evalE ps lv s = some (.big x) ∧ 0 ≤ x ∧ x ≤ u64Max := by
  obtain ⟨h1, h2⟩ := h
  cases w <;> simp [hasTy] at h2
  exact ⟨_, rfl, h1, h2⟩

theorem den_u8 {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .u8) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) := by
  obtain ⟨h1, h2⟩ := h
  cases w <;> simp [hasTy] at h2
  exact ⟨_, rfl, h1⟩

/-- A count masked to fewer bits than a guard tests is below that guard. -/
theorem masked_eval {ps} {lv : List Value} {x : SExpr} {k m : Nat} (hk : k < m) {v : Value}
    (hv : evalE ps lv (.greaterEq (.toU32 (.bit .and x (.lit k))) (.lit m)) = some v) : v = .bool false := by
  simp only [evalE] at hv
  generalize evalE ps lv x = ex at hv
  by_cases hkm : (k : Int) ≤ u32Max <;> by_cases hm : (m : Int) ≤ u32Max <;>
    simp only [hkm, hm, ↓reduceIte] at hv <;>
    rcases ex with _ | ⟨x' | _ | _ | _ | _ | _⟩ <;> simp [compareNum] at hv
  simp only [bitwise] at hv
  simp only [Option.some.injEq] at hv
  subst hv
  have hu : u32Max = 4294967295 := rfl
  have h1 : toUint32 (k : Int) = k := by unfold toUint32; omega
  have h2 : (toUint32 x').land k ≤ k := Nat.and_le_right
  have h3 : ∀ n : Nat, n < 4294967296 → toUint32 (ofInt32Bits n) = n := by
    intro n hn; unfold ofInt32Bits toUint32; split <;> omega
  simp only [BitOp.bits, h1]
  generalize (toUint32 x').land k = a at h2 ⊢
  rw [h3 _ (Nat.mod_lt _ (by decide))]
  have h4 := Nat.mod_le a 4294967296
  simp; omega

/-- A condition the executor decides evaluates to that decision, wherever it evaluates. -/
theorem litBool_eval {s : SExpr} {b : Bool} (h : litBool s = some b) {ps} {lv : List Value} {v : Value}
    (hv : evalE ps lv s = some v) : v = .bool b := by
  unfold litBool at h
  split at h
  · cases h; simp only [evalE, Option.some.injEq] at hv; exact hv.symm
  · cases h; simp only [evalE, Option.some.injEq] at hv; exact hv.symm
  · split at h
    · cases h; exact masked_eval (by assumption) hv
    · cases h
  · rename_i x y
    split at h
    · rename_i hr
      cases h
      simp only [evalE, hr.1, hr.2, ↓reduceIte, equalValues, Int.ofNat_inj, Option.some.injEq] at hv
      subst hv
      by_cases e : x = y <;> simp [e]
    · cases h
  · cases h

theorem den_i32 {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .i32) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) := by
  obtain ⟨h1, h2⟩ := h
  cases w <;> simp [hasTy] at h2
  exact ⟨_, rfl, h1⟩

theorem den_wide {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .wide) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) := by
  obtain ⟨h1, h2⟩ := h
  cases w <;> simp [hasTy] at h2
  exact ⟨_, rfl, h1⟩

theorem den_word_range {lv : List Value} {s : SExpr} {t : Ty} {w : Value} (ht : t.word)
    (h : SVal.Den ps base lv (.scalar s t) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) ∧ -2147483648 ≤ x ∧ x ≤ 4294967295 := by
  rcases ht with rfl | rfl
  · obtain ⟨x, rfl, hx, h0, h1⟩ := den_u32 h; exact ⟨x, rfl, hx, by omega, h1⟩
  · obtain ⟨h1, h2⟩ := h
    cases w <;> simp [hasTy] at h2
    exact ⟨_, rfl, h1, by omega, by omega⟩

theorem den_word {lv : List Value} {s : SExpr} {t : Ty} {w : Value} (ht : t.word)
    (h : SVal.Den ps base lv (.scalar s t) w) : ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) := by
  rcases ht with rfl | rfl
  · obtain ⟨x, rfl, hx, -⟩ := den_u32 h; exact ⟨x, rfl, hx⟩
  · exact den_i32 h

theorem bitwise_i32 (f : Nat → Nat → Nat) (x y : Int) : hasTy (bitwise f x y) .i32 := by
  simp only [bitwise, hasTy, ofInt32Bits]
  have := Nat.mod_lt (f (toUint32 x) (toUint32 y)) (by decide : 4294967296 > 0)
  split <;> omega

theorem ushr_zero (x : Int) : binary .ushr (.num x) (.num 0) = .ok (.num (toUint32 x)) := by
  simp [binary, toUint32]

theorem toUint32_le (x : Int) : 0 ≤ (toUint32 x : Int) ∧ (toUint32 x : Int) ≤ u32Max := by
  simp only [toUint32, u32Max]; omega

theorem shl_i32 (x y : Int) :
    hasTy (.num (ofInt32Bits ((toUint32 x <<< (toUint32 y % 32)) % 4294967296))) .i32 := by
  simp only [hasTy, ofInt32Bits]
  have := Nat.mod_lt (toUint32 x <<< (toUint32 y % 32)) (by decide : 4294967296 > 0)
  split <;> omega

theorem shr_u32 (x y : Int) :
    0 ≤ ((toUint32 x >>> (toUint32 y % 32) : Nat) : Int) ∧ ((toUint32 x >>> (toUint32 y % 32) : Nat) : Int) ≤ u32Max := by
  have h1 : toUint32 x >>> (toUint32 y % 32) ≤ toUint32 x := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  have h2 := toUint32_le x
  generalize toUint32 x >>> (toUint32 y % 32) = n at h1 ⊢
  omega

theorem den_bool {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .bool) w) :
    ∃ b, w = .bool b ∧ evalE ps lv s = some (.bool b) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b, rfl⟩ := hasTy_bool h2
  exact ⟨b, rfl, h1⟩

theorem word_dec {w : Value} {t : Ty} (ht : t.word) (h : hasTy w t) :
    ∃ n, w = .num n ∧ n.natAbs ≤ 9007199254740992 := by
  rcases ht with rfl | rfl <;> cases w <;> simp only [hasTy, u32Max] at h <;> exact ⟨_, rfl, by omega⟩

theorem concat_den {lv : List Value} {sa sb : SExpr} {ta tb : Ty} {wa wb : Value} (ht : ta.concat tb)
    (ha : SVal.Den ps base lv (.scalar sa ta) wa) (hb : SVal.Den ps base lv (.scalar sb tb) wb) :
    ∃ s, binary .add wa wb = .ok (.str s) ∧ evalE ps lv (.concat sa sb) = some (.str s) := by
  obtain ⟨ea, hta⟩ := ha
  obtain ⟨eb, htb⟩ := hb
  rcases ht with ⟨rfl, rfl | hw | rfl⟩ | ⟨hw | rfl, rfl⟩
  · cases wa <;> simp only [hasTy] at hta
    cases wb <;> simp only [hasTy] at htb
    rename_i x y
    exact ⟨x ++ y, rfl, by simp [evalE, ea, eb, binary]⟩
  · cases wa <;> simp only [hasTy] at hta
    rename_i x
    obtain ⟨n, rfl, hn⟩ := word_dec hw htb
    exact ⟨x ++ intDecimal n, by simp [binary, hn], by simp [evalE, ea, eb, binary, hn]⟩
  · cases wa <;> simp only [hasTy] at hta
    cases wb <;> simp only [hasTy] at htb
    rename_i x b
    exact ⟨x ++ toString b, rfl, by simp [evalE, ea, eb, binary]⟩
  · cases wb <;> simp only [hasTy] at htb
    rename_i y
    obtain ⟨n, rfl, hn⟩ := word_dec hw hta
    exact ⟨intDecimal n ++ y, by simp [binary, hn], by simp [evalE, ea, eb, binary, hn]⟩
  · cases wa <;> simp only [hasTy] at hta
    cases wb <;> simp only [hasTy] at htb
    rename_i b y
    exact ⟨toString b ++ y, rfl, by simp [evalE, ea, eb, binary]⟩

/-- A half-word times an unsigned word fits in 48 bits. JavaScript's
floating-point multiplication is exact here, including when either is zero. -/
private theorem halfProduct {x y : Int} (hx : 0 ≤ x ∧ x < 65536) (hy : 0 ≤ y ∧ y ≤ u32Max) :
    binary .mul (.num x) (.num y) = .ok (.num (x * y)) ∧ 0 ≤ x * y ∧ x * y < 2 ^ 48 := by
  unfold u32Max at hy
  have ht := Int.mul_le_mul (show x ≤ 65535 by omega) hy.2 hy.1 (by decide)
  have hz := Int.mul_nonneg hx.1 hy.1
  refine ⟨?_, hz, by omega⟩
  simp only [binary, if_pos (by omega : x.natAbs ≤ 2 ^ 53 ∧ y.natAbs ≤ 2 ^ 53 ∧
    ¬ (x * y = 0 ∧ (x < 0 ∨ y < 0))), roundDouble_small hz (by omega)]

private theorem halves {x : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) :
    binary .band (.num x) (.num 65535) = .ok (.num (x % 65536)) ∧
    binary .ushr (.num x) (.num 16) = .ok (.num (x / 65536)) := by
  unfold u32Max at hx
  have hu : toUint32 x = x.toNat := by unfold toUint32; omega
  have ha : Nat.land x.toNat 65535 = x.toNat % 65536 := Nat.and_two_pow_sub_one_eq_mod _ 16
  constructor
  · simp only [binary, bitwise, hu, show toUint32 65535 = 65535 by decide, ha,
      ofInt32Bits, Value.num.injEq, Except.ok.injEq]
    split <;> omega
  · simp only [binary, hu, show toUint32 16 % 32 = 16 by decide,
      Nat.shiftRight_eq_div_pow, Value.num.injEq, Except.ok.injEq]
    omega

private theorem joinHalves (x y : Int) :
    binary .ushr (.num (x % 65536 * y +
      ofInt32Bits ((toUint32 (x / 65536 * y) <<< 16) % 4294967296))) (.num 0) =
      .ok (.num (toUint32 (x * y))) := by
  have h : x % 65536 * y + 65536 * (x / 65536 * y) = x * y := by
    rw [← Int.mul_assoc, ← Int.add_mul, Int.emod_add_mul_ediv]
  rw [ushr_zero]
  simp only [toUint32, ofInt32Bits, Nat.shiftLeft_eq, show (2 : Nat) ^ 16 = 65536 by decide, Value.num.injEq, Except.ok.injEq]
  simp only [Int.natCast_emod, Int.natCast_mul,
    show ((65536 : Nat) : Int) = 65536 from rfl,
    show ((4294967296 : Nat) : Int) = 4294967296 from rfl,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4294967296 : Int) ≠ 0))]
  split <;> omega

private theorem wrappingMul_sound {ps : Ctx} {base : Nat} {lv : List Value}
    {env : SEnv} {ls : Locals} {h : Heap} (he : EnvDen ps base lv env ls)
    (p : Program) (path : String) (e : Expr) (v : SVal) (hv : wrappingMul env e = some v) :
    ∃ w, SVal.Den ps base lv v w ∧ ∃ f, evalExpr f p path ls h e = .ok (w, h) := by
  unfold wrappingMul at hv
  split at hv
  · rename_i a b a' b'
    split at hv
    · rename_i same
      obtain ⟨rfl, rfl⟩ := same
      split at hv
      · rename_i s t hs ht
        simp only [Option.some.injEq] at hv; subst hv
        obtain ⟨w, hw, dw⟩ := lookupS_sound he hs
        obtain ⟨z, hz, dz⟩ := lookupS_sound he ht
        obtain ⟨x, rfl, hx, hx'⟩ := den_u32 dw
        obtain ⟨y, rfl, hy, hy'⟩ := den_u32 dz
        refine ⟨.num (toUint32 (x * y)), ⟨by simp [evalE, hx, hy], toUint32_le _⟩, 6, ?_⟩
        obtain ⟨lo, hi⟩ := halves hx'
        unfold u32Max at hx'
        obtain ⟨pl, pl'⟩ := halfProduct (x := x % 65536) (by omega) hy'
        obtain ⟨ph, -⟩ := halfProduct (x := x / 65536) (by omega) hy'
        let top := ofInt32Bits ((toUint32 (x / 65536 * y) <<< 16) % 4294967296)
        have shift : binary .shl (.num (x / 65536 * y)) (.num 16) = .ok (.num top) := rfl
        have add : binary .add (.num (x % 65536 * y)) (.num top) = .ok (.num (x % 65536 * y + top)) := by
          simp only [binary, exact]
          rw [if_pos]
          unfold top ofInt32Bits exactLimit
          split <;> omega
        have final : binary .ushr (.num (x % 65536 * y + top)) (.num 0) =
            .ok (.num (toUint32 (x * y))) := joinHalves x y
        simp only [evalExpr, hw, hz, Lit.value, lo, hi, pl, ph, shift, add, final,
          bind, Except.bind, pure, Except.pure]
      · cases hv
    · cases hv
  · split at hv
    · rename_i s t hs ht
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨w, hw, dw⟩ := lookupS_sound he hs
      obtain ⟨z, hz, dz⟩ := lookupS_sound he ht
      obtain ⟨x, rfl, hx, hx0, _⟩ := den_u64 dw
      obtain ⟨y, rfl, hy, hy0, _⟩ := den_u64 dz
      have hn := Int.mul_nonneg hx0 hy0
      refine ⟨.big ((x * y) % 18446744073709551616), ⟨by simp [evalE, hx, hy, hn], ?_⟩, 3, ?_⟩
      · simp only [hasTy, u64Max]; omega
      · simp [evalExpr, hw, hz, binary, Lit.value, hn, bind, Except.bind, pure, Except.pure]
    · cases hv
  · cases hv

theorem pureE_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (e : Expr) (v : SVal), pureE env sh e = some v →
      ∃ w, SVal.Den ps base lv v w ∧ ∃ f, evalExpr f p path ls h e = .ok (w, h)
  | .var x, v, hv => by
    simp only [pureE] at hv
    obtain ⟨w, h1, h2⟩ := lookupS_sound he hv
    exact ⟨w, h2, 1, by simp [evalExpr, h1, bind, Except.bind, pure, Except.pure]⟩
  | .lit (.num n), v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i hn
      simp only [Option.some.injEq] at hv; subst hv
      refine ⟨.num n, ⟨?_, ?_⟩, 1, by simp [evalExpr, Lit.value]⟩
      · simp [evalE, Int.toNat_of_nonneg hn.1, hn.2]
      · simpa [hasTy] using hn
    · cases hv
  | .lit (.big n), v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i hn
      simp only [Option.some.injEq] at hv; subst hv
      refine ⟨.big n, ⟨?_, ?_⟩, 1, by simp [evalExpr, Lit.value]⟩
      · simp [evalE, Int.toNat_of_nonneg hn.1]
      · simpa [hasTy] using hn
    · cases hv
  | .lit (.str t), v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.str t, rfl, 1, by simp [evalExpr, Lit.value]⟩
  | .bool b, v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.bool b, ⟨by simp [evalE], by simp [hasTy]⟩, 1, by simp [evalExpr]⟩
  | .undef, v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.undef, rfl, 1, by simp [evalExpr]⟩
  | .field o k, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i a ho
      split at hv
      · rename_i r hr
        obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path o _ ho
        simp only [SVal.Den] at hw0; subst hw0
        obtain ⟨w, h1, h2⟩ := getField_sound hh hr hv
        exact ⟨w, h2, f + 1, by simp [evalExpr, hf, h1, bind, Except.bind, pure, Except.pure]⟩
      · cases hv
    · rename_i i ho
      by_cases hk : k = "length" ∧ sh.cell = none
      · obtain ⟨rfl, hcell⟩ := hk
        simp only [hcell, and_self, ↓reduceIte, Option.some.injEq] at hv; subst hv
        obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path o _ ho
        obtain ⟨harg, a, cs, rfl, hab, hpa, hlen⟩ := hw0
        have hha := heapDen_caller hh hcell hab hpa (by intro _ h; cases h)
        refine ⟨.num cs.length, ⟨?_, ?_⟩, f + 1, ?_⟩
        · simp [evalE, bytesOf, harg, hpa, hlen]
        · simp only [hasTy]; exact ⟨by omega, hlen⟩
        · simp [evalExpr, hf, getField, hha, bind, Except.bind, pure, Except.pure]
      · simp [hk] at hv
    · rename_i i fs ho
      by_cases hcell : sh.cell = none
      rotate_left
      · simp [hcell] at hv
      simp only [hcell, ↓reduceIte] at hv
      cases ht : fs.lookup k with
      | none => simp [ht] at hv
      | some t =>
      simp only [ht, Option.map_some, Option.some.injEq] at hv; subst hv
      obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path o _ ho
      obtain ⟨harg, a, vs, rfl, hab, hpa, hfs⟩ := hw0
      have hha := heapDen_caller hh hcell hab hpa (by intro _ h; cases h)
      obtain ⟨w, hw, hty⟩ := hfs k t ht
      refine ⟨w, ⟨?_, hty⟩, f + 1, ?_⟩
      · simp [evalE, fieldOf, harg, hpa, hw]
      · simp [evalExpr, hf, getField, hha, hw, bind, Except.bind, pure, Except.pure]
    · rename_i i ho
      by_cases hk : k = "value"
      rotate_left
      · simp [hk] at hv
      subst hk
      cases hc : cellNow sh i with
      | none => simp [hc] at hv
      | some e =>
      simp only [↓reduceIte, hc, Option.map_some, Option.some.injEq] at hv; subst hv
      obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path o _ ho
      obtain ⟨t, hg, het⟩ := cell_read hh hw0 hc
      exact ⟨.str t, ⟨het, trivial⟩, f + 1, by simp [evalExpr, hf, hg, bind, Except.bind, pure, Except.pure]⟩
    · cases hv
  | .toBigInt a, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i s ha
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨w, hw, f, hf⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u32 hw
      have hbig : x ≤ u64Max := by unfold u32Max at hx1; unfold u64Max; omega
      have hexact : -exactLimit ≤ x ∧ x ≤ exactLimit := by
        unfold u32Max at hx1
        unfold exactLimit
        omega
      exact ⟨.big x, ⟨by simp [evalE, hx, hx0, hx1], by simp [hasTy, hx0, hbig]⟩, f + 1,
        by simp [evalExpr, hf, hexact, bind, Except.bind, pure, Except.pure]⟩
    · cases hv
  | .not a, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i s ha
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨b, rfl, hb⟩ := den_bool hw0
      exact ⟨.bool !b, ⟨by simp [evalE, hb], by simp [hasTy]⟩, f + 1,
        by simp [evalExpr, hf, bind, Except.bind, pure, Except.pure]⟩
    · cases hv
  | .bin op a b, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i sa ta sb tb ha hb
      obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound he hh p path b _ hb
      have run : ∀ r, binary op wa wb = .ok r →
          evalExpr (max fa fb + 1) p path ls h (.bin op a b) = .ok (r, h) := by
        intro r hr
        simp [evalExpr, eval_max hfa, eval_max' hfb, hr, bind, Except.bind, pure, Except.pure]
      cases op
      · -- add, exact on 32-bit operands
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_word_range hty.1 hwa
          obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_word_range hty.2 hwb
          refine ⟨.num (x + y), ⟨by simp [evalE, hx, hy], by simp only [hasTy]; omega⟩, _, run _ ?_⟩
          simp only [binary]; unfold exact; rw [if_pos (by unfold exactLimit; omega)]
        · split at hv
          · rename_i _ hc
            simp only [Option.some.injEq] at hv; subst hv
            obtain ⟨s, hbin, hev⟩ := concat_den hc hwa hwb
            exact ⟨.str s, ⟨hev, trivial⟩, _, run _ hbin⟩
          · cases hv
      · -- sub
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_word_range hty.1 hwa
          obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_word_range hty.2 hwb
          refine ⟨.num (x - y), ⟨by simp [evalE, hx, hy], by simp only [hasTy]; omega⟩, _, run _ ?_⟩
          simp only [binary]; unfold exact; rw [if_pos (by unfold exactLimit; omega)]
        · cases hv
      · -- lt
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- gt
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- le
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- ge
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- eq
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv; subst hty
          cases ta
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_bool hwa
            obtain ⟨y, rfl, hy⟩ := den_bool hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · obtain ⟨x, rfl, hx⟩ := den_u8 hwa
            obtain ⟨y, rfl, hy⟩ := den_u8 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_i32 hwa
            obtain ⟨y, rfl, hy⟩ := den_i32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_wide hwa
            obtain ⟨y, rfl, hy⟩ := den_wide hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl⟩ : ∃ x, wa = .str x := by cases wa <;> simp_all [SVal.Den, hasTy]
            obtain ⟨y, rfl⟩ : ∃ y, wb = .str y := by cases wb <;> simp_all [SVal.Den, hasTy]
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hwa.1, hwb.1, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
        · cases hv
      · -- ne
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv; subst hty
          cases ta
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_bool hwa
            obtain ⟨y, rfl, hy⟩ := den_bool hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · obtain ⟨x, rfl, hx⟩ := den_u8 hwa
            obtain ⟨y, rfl, hy⟩ := den_u8 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_i32 hwa
            obtain ⟨y, rfl, hy⟩ := den_i32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_wide hwa
            obtain ⟨y, rfl, hy⟩ := den_wide hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · obtain ⟨x, rfl, hx, -⟩ := den_u64 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u64 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl⟩ : ∃ x, wa = .str x := by cases wa <;> simp_all [SVal.Den, hasTy]
            obtain ⟨y, rfl⟩ : ∃ y, wb = .str y := by cases wb <;> simp_all [SVal.Den, hasTy]
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hwa.1, hwb.1, equalValues], by simp [hasTy]⟩
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
          · exact absurd hwa.2 (by cases wa <;> simp [hasTy])
        · cases hv
      · -- rem, by a positive literal
        dsimp only at hv
        split at hv
        · rename_i m
          split at hv
          · rename_i hty
            simp only [Option.some.injEq] at hv; subst hv
            obtain ⟨rfl, rfl, hm⟩ := hty
            obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u32 hwb
            have hym : y = (m : Int) ∧ (m : Int) ≤ u32Max := by
              simp only [evalE] at hy; split at hy
              · rename_i hmu; simp only [Option.some.injEq, Value.num.injEq] at hy; exact ⟨hy.symm, hmu⟩
              · cases hy
            obtain ⟨rfl, hmu⟩ := hym
            have hm' : (0 : Int) < (m : Int) := by exact_mod_cast hm
            have hle : x % (m : Int) ≤ x := by
              have := Int.mul_ediv_add_emod x (m : Int)
              have := Int.mul_nonneg (Int.le_of_lt hm') (Int.ediv_nonneg hx0 (Int.le_of_lt hm'))
              omega
            have hnn : 0 ≤ x % (m : Int) := Int.emod_nonneg _ (by omega)
            refine ⟨_, ?_, _, run _ (by simp [binary, hx0, hm, hm']; rfl)⟩
            exact ⟨by simp [evalE, hx, hx0, hm', hmu]; omega, by simp only [hasTy]; omega⟩
          · cases hv
        · cases hv
      · -- remI32, preserving an unsigned remainder by a positive literal
        dsimp only at hv
        split at hv
        · rename_i m
          split at hv
          · rename_i hty
            simp only [Option.some.injEq] at hv; subst hv
            obtain ⟨rfl, rfl, hm⟩ := hty
            obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u32 hwb
            have hym : y = (m : Int) ∧ (m : Int) ≤ u32Max := by
              simp only [evalE] at hy; split at hy
              · rename_i hmu; simp only [Option.some.injEq, Value.num.injEq] at hy; exact ⟨hy.symm, hmu⟩
              · cases hy
            obtain ⟨rfl, hmu⟩ := hym
            refine ⟨bitwise Nat.lor (x % (m : Int)) 0, ⟨?_, bitwise_i32 _ _ _⟩, _, run _ ?_⟩
            · simp [evalE, hx, hx0, hm, hmu, BitOp.bits, show 0 ≤ u32Max by decide]
            · simp only [binary, Int.tmod_eq_emod_of_nonneg hx0]
              unfold u32Max at hx1 hmu
              rw [ite_eq_left (by omega)]
          · cases hv
        · cases hv
      all_goals first
        | -- band, bor, bxor
          dsimp only at hv
          split at hv
          · rename_i hty
            simp only [Option.some.injEq] at hv; subst hv
            obtain ⟨x, rfl, hx⟩ := den_word hty.1 hwa
            obtain ⟨y, rfl, hy⟩ := den_word hty.2 hwb
            exact ⟨_, ⟨by simp [evalE, hx, hy, BitOp.bits], bitwise_i32 _ _ _⟩, _, run _ rfl⟩
          · first
            | (cases hv; done)
            | -- Nonnegative 64-bit BigInts stay in range under XOR.
              split at hv
              · rename_i hty64
                obtain ⟨rfl, rfl⟩ := hty64
                simp only [Option.some.injEq] at hv; subst hv
                obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u64 hwa
                obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u64 hwb
                have bound : Nat.xor x.toNat y.toNat < 2^64 := Nat.xor_lt_two_pow (n := 64)
                  (show x.toNat < 2^64 from by unfold u64Max at hx1; omega)
                  (show y.toNat < 2^64 from by unfold u64Max at hy1; omega)
                refine ⟨.big (Nat.xor x.toNat y.toNat), ⟨by simp [evalE, hx, hy, hx0, hy0], ?_⟩,
                  _, run _ (by simp [binary, hx0, hy0])⟩
                simp only [hasTy, u64Max]; omega
              · cases hv
        | -- ushr, by zero
          dsimp only at hv
          split at hv
          · split at hv
            · rename_i hty
              simp only [Option.some.injEq] at hv; subst hv
              obtain ⟨hta, rfl⟩ := hty
              obtain ⟨x, rfl, hx⟩ : ∃ x, wa = .num x ∧ evalE ps lv sa = some (.num x) := by
                rcases hta with hta | rfl
                · exact den_word hta hwa
                · exact den_wide hwa
              obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
              have hy0 : y = 0 := by simp [evalE, u32Max] at hy; omega
              subst hy0
              exact ⟨_, ⟨by simp [evalE, hx], by simpa only [hasTy] using toUint32_le x⟩, _, run _ (ushr_zero x)⟩
            · cases hv
          · split at hv
            · rename_i hty
              simp only [Option.some.injEq] at hv; subst hv
              obtain ⟨hta, rfl⟩ := hty
              obtain ⟨x, rfl, hx⟩ := den_word hta hwa
              obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
              exact ⟨_, ⟨by simp [evalE, hx, hy], by simpa only [hasTy] using shr_u32 x y⟩, _, run _ rfl⟩
            · cases hv
        | -- shl
          dsimp only at hv
          split at hv
          · rename_i hty
            simp only [Option.some.injEq] at hv; subst hv
            obtain ⟨hta, rfl⟩ := hty
            obtain ⟨x, rfl, hx⟩ := den_word hta hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            exact ⟨_, ⟨by simp [evalE, hx, hy], shl_i32 _ _⟩, _, run _ rfl⟩
          · cases hv
        | -- mul: not read here
          simp at hv
        | -- shr: only recognised inside a checked BigInt helper
          simp at hv
    · rename_i sa sb tb ha hb
      obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound he hh p path b _ hb
      split at hv
      · rename_i hc
        obtain ⟨rfl, hc⟩ := hc
        simp only [Option.some.injEq] at hv; subst hv
        simp only [SVal.Den] at hwa; subst hwa
        obtain ⟨s, hbin, hev⟩ := concat_den hc
          (show SVal.Den ps base lv (.scalar (.str sa) .text) (.str sa) from ⟨rfl, trivial⟩) hwb
        exact ⟨.str s, ⟨hev, trivial⟩, max fa fb + 1,
          by simp [evalExpr, eval_max hfa, eval_max' hfb, hbin, bind, Except.bind, pure, Except.pure]⟩
      · cases hv
    · rename_i sa ta sb ha hb
      obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound he hh p path b _ hb
      split at hv
      · rename_i hc
        obtain ⟨rfl, hc⟩ := hc
        simp only [Option.some.injEq] at hv; subst hv
        simp only [SVal.Den] at hwb; subst hwb
        obtain ⟨s, hbin, hev⟩ := concat_den hc hwa
          (show SVal.Den ps base lv (.scalar (.str sb) .text) (.str sb) from ⟨rfl, trivial⟩)
        exact ⟨.str s, ⟨hev, trivial⟩, max fa fb + 1,
          by simp [evalExpr, eval_max hfa, eval_max' hfb, hbin, bind, Except.bind, pure, Except.pure]⟩
      · cases hv
    · rename_i x ha hb
      obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound he hh p path b _ hb
      simp only [SVal.Den] at hwb; subst hwb
      have run : ∀ r, binary op wa .null = .ok r →
          evalExpr (max fa fb + 1) p path ls h (.bin op a b) = .ok (r, h) := by
        intro r hr
        simp [evalExpr, eval_max hfa, eval_max' hfb, hr, bind, Except.bind, pure, Except.pure]
      cases hx : nullTest x with
      | none => cases op <;> simp [hx] at hv
      | some c =>
        have hwc : wa = .null ↔ c = true := by
          cases x <;> simp only [nullTest, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
            simp only [SVal.Den] at hwa <;> subst hwa <;> simp
        cases op <;> simp only [hx, Option.some.injEq, reduceCtorEq] at hv <;> subst hv
        · refine ⟨.bool c, ⟨by simp [evalE], by simp [hasTy]⟩, _, run _ ?_⟩
          cases c <;> simp_all [binary]
        · refine ⟨.bool !c, ⟨by simp [evalE], by simp [hasTy]⟩, _, run _ ?_⟩
          cases c <;> simp_all [binary]
    · exact wrappingMul_sound he p path _ v hv
  | .null, v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.null, rfl, 1, by simp [evalExpr]⟩
  | .index _ _, v, hv | .object _ _, v, hv | .call _ _, v, hv | .isInteger _, v, hv | .toNumber _, v, hv
  | .isWellFormed _, v, hv | .isArray _, v, hv | .hasOwn _ _, v, hv | .ownKeys _, v, hv
  | .isBytes _, v, hv | .newError _ _, v, hv | .typeOf _, v, hv | .and _ _, v, hv | .or _ _, v, hv => by
    simp [pureE] at hv

theorem pureList_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (es : List Expr) (vs : List SVal), pureList env sh es = some vs →
      ∃ ws, L2 (SVal.Den ps base lv) vs ws ∧ ∃ f, evalList f p path ls h es = .ok (ws, h)
  | [], vs, hv => by
    simp only [pureList, Option.some.injEq] at hv; subst hv
    exact ⟨[], .nil, 1, by simp [evalList]⟩
  | e :: rest, vs, hv => by
    simp only [pureList, bind, Option.bind] at hv
    cases h1 : pureE env sh e with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : pureList env sh rest with
      | none => simp [h1, h2] at hv
      | some vs' =>
        simp only [h1, h2, pure, Option.some.injEq] at hv; subst hv
        obtain ⟨w, hw, f1, hf1⟩ := pureE_sound he hh p path e v h1
        obtain ⟨ws, hws, f2, hf2⟩ := pureList_sound he hh p path rest vs' h2
        refine ⟨w :: ws, .cons hw hws, max f1 f2 + 1, ?_⟩
        simp [evalList, eval_max hf1, evalList_lift hf2 ok_ne_fuel (Nat.le_max_right f1 f2),
          bind, Except.bind, pure, Except.pure]

theorem evalFields_list (p : Program) (path : String) (ls : Locals) :
    ∀ (f : Nat) (h : Heap) (fs : List (Name × Expr)),
    evalFields f p path ls h fs =
      (do let (vs, h') ← evalList f p path ls h (fs.map (·.2)); return ((fs.map (·.1)).zip vs, h'))
  | 0, _, _ => by simp [evalFields, evalList, bind, Except.bind]
  | f + 1, h, [] => by simp [evalFields, evalList, bind, Except.bind, pure, Except.pure]
  | f + 1, h, (k, e) :: rest => by
    simp only [evalFields, evalList, List.map_cons]
    cases evalExpr f p path ls h e with
    | error _ => rfl
    | ok r =>
      obtain ⟨v, h1⟩ := r
      simp only [bind, Except.bind]
      rw [evalFields_list p path ls f h1 rest]
      cases evalList f p path ls h1 (rest.map (·.2)) with
      | error _ => rfl
      | ok r2 => rfl

theorem fieldsDen_zip {lv : List Value} : ∀ (ks : List Name) {vs : List SVal} {ws : List Value},
    L2 (SVal.Den ps base lv) vs ws → FieldsDen ps base lv (ks.zip vs) (ks.zip ws)
  | [], _, _, _ => by simp; exact .nil
  | _ :: _, [], [], .nil => by simp; exact .nil
  | k :: ks, _ :: _, _ :: _, .cons d r => by
    simp only [List.zip_cons_cons]; exact .cons ⟨rfl, d⟩ (fieldsDen_zip ks r)

theorem pureFields_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (fs : List (Name × Expr)) (r : SRecord), pureFields env sh fs = some r →
      ∃ vs, FieldsDen ps base lv r vs ∧ ∃ f, evalFields f p path ls h fs = .ok (vs, h)
  | [], r, hv => by
    simp only [pureFields, Option.some.injEq] at hv; subst hv
    exact ⟨[], .nil, 1, by simp [evalFields]⟩
  | (k, e) :: rest, r, hv => by
    simp only [pureFields, bind, Option.bind] at hv
    cases h1 : pureE env sh e with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : pureFields env sh rest with
      | none => simp [h1, h2] at hv
      | some r' =>
        simp only [h1, h2, pure, Option.some.injEq] at hv; subst hv
        obtain ⟨w, hw, f1, hf1⟩ := pureE_sound he hh p path e v h1
        obtain ⟨ws, hws, f2, hf2⟩ := pureFields_sound he hh p path rest r' h2
        refine ⟨(k, w) :: ws, .cons ⟨rfl, hw⟩ hws, max f1 f2 + 1, ?_⟩
        simp [evalFields, eval_max hf1, evalFields_lift hf2 ok_ne_fuel (Nat.le_max_right f1 f2),
          bind, Except.bind, pure, Except.pure]

theorem params_den {lv : List Value} : ∀ (qs : List Name) {vs : List SVal} {ws : List Value},
    L2 (SVal.Den ps base lv) vs ws → qs.length = vs.length →
    EnvDen ps base lv (paramSlots qs vs) (bindParams qs ws)
  | [], _, _, _, _ => by simp [paramSlots, bindParams]; exact .nil
  | q :: qs, _, _, .cons hvw hrest, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    exact .cons ⟨rfl, id, hvw⟩ (params_den qs hrest hl)
  | _ :: _, _, _, .nil, hl => by simp at hl

/-! ## Loops -/

/-- At a loop head, the `i`-th state slot counted from `n` is the tree local `n + i`. -/
def HeadOK (pin : List Name) : Nat → SEnv → Prop
  | _, [] => True
  | n, b :: rest => (isState pin b = true → ∃ t, b.value = .scalar (.local n) t) ∧
      HeadOK pin (if isState pin b = true then n + 1 else n) rest

def stateCount (pin : List Name) : SEnv → Nat
  | [] => 0
  | b :: rest => (if isState pin b = true then 1 else 0) + stateCount pin rest

theorem den_fix {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {v : SVal} {w0 w1 : Value}
    (h0 : SVal.Den ps base lv v w0) (h1 : SVal.Den ps base lv' v w1) : SVal.Den ps base lv v w1 := by
  obtain ⟨more, rfl⟩ := ext
  cases v with
  | scalar s t =>
    have e := evalE_append ps lv more s w0 h0.1
    rw [h1.1] at e
    cases e
    exact h0
  | undef => exact h1
  | ref _ => exact h1
  | bytes _ => exact h1
  | havoc => trivial
  | null => exact h1
  | str _ => exact h1
  | pobj _ _ => exact h1
  | ppay _ _ => exact h1
  | ptoken _ _ _ => exact h1
  | pmap _ _ => exact h1
  | parsed sg t =>
    obtain ⟨x0, he0, hl0, hv0⟩ := h0
    obtain ⟨x1, he1, _, hv1⟩ := h1
    have e := evalE_append ps lv more t _ he0
    rw [he1] at e
    cases e
    exact ⟨x0, he0, hl0, hv1⟩
  | pcell _ => exact h1

theorem fieldsDen_fix {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) :
    ∀ {r : SRecord} {fs0 fs1 : List (Name × Value)},
    FieldsDen ps base lv r fs0 → FieldsDen ps base lv' r fs1 → FieldsDen ps base lv r fs1
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨n0, d0⟩ r0, .cons ⟨n1, d1⟩ r1 =>
    .cons ⟨n1, den_fix ext d0 d1⟩ (fieldsDen_fix ext r0 r1)

theorem cellAt_fix {lv : List Value} (more : List Value) {c : Option (Nat × SExpr)} {a : Nat} {o : Obj}
    {h0 h1 : Heap} (c0 : CellAt ps lv c a o h0) (c1 : CellAt ps (lv ++ more) c a o h1) : CellAt ps lv c a o h1 := by
  match c with
  | none => exact c1
  | some (i, e) =>
    by_cases hi : ps.args[i]? = some (.ref a)
    · simp only [CellAt, hi, ↓reduceIte] at c0 c1 ⊢
      obtain ⟨fs, t, ho, he, -⟩ := c0
      obtain ⟨fs', t', ho', he', hh'⟩ := c1
      subst ho; cases ho'
      rw [evalE_append ps lv more e _ he] at he'; cases he'
      exact ⟨fs, t, rfl, he, hh'⟩
    · simp only [CellAt, hi, ↓reduceIte] at c1 ⊢; exact c1

theorem heapDen_fix {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {sh : SHeap} {h0 h1 : Heap}
    (hh0 : HeapDen ps base lv sh h0) (hh1 : HeapDen ps base lv' sh h1) : HeapDen ps base lv sh h1 := by
  refine ⟨hh1.1, ?_, ?_⟩
  rotate_left
  · obtain ⟨H0, e0, c0⟩ := hh0.2.2
    obtain ⟨H1, e1, c1⟩ := hh1.2.2
    obtain ⟨more, rfl⟩ := ext
    rw [callerHeap_append more e0] at e1
    cases e1
    exact ⟨H0, e0, fun a o ha hH => cellAt_fix more (c0 a o ha hH) (c1 a o ha hH)⟩
  intro a r hr
  obtain ⟨fs0, -, d0⟩ := hh0.2.1 a r hr
  obtain ⟨fs1, e1, d1⟩ := hh1.2.1 a r hr
  exact ⟨fs1, e1, fieldsDen_fix ext d0 d1⟩

/-- `$maps.u32.get(t)` (or a local holding it) evaluates to the token's `Map`. -/
theorem mapRefOf_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String)
    {m : Expr} {s i : Nat} (hm : mapRefOf p path env sh m = some (s, i)) :
    ∃ a en0 f, evalExpr f p path ls h m = .ok (.ref a, h) ∧ mapRef ps s i = some a ∧ a < base ∧
      ps.heap[a]? = some (.map en0) ∧ sh.cell = none := by
  unfold mapRefOf at hm
  split at hm
  · rename_i tok
    cases ht : pureE env sh tok with
    | none => simp [ht] at hm
    | some v =>
    cases v <;> simp only [ht, reduceCtorEq] at hm
    rename_i r s' i'
    split at hm
    · rename_i hrec
      obtain ⟨hrec, hcell⟩ := hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨w, hw, f, hf⟩ := pureE_sound he hh p path tok _ ht
      obtain ⟨harg, t, rfl, hrb, hsb, ⟨fs, hfs, hu⟩, es, a, en0, hes, hta, hab, hpa⟩ := hw
      have hr' := heapDen_caller hh hcell hrb hfs (by intro _ h; cases h)
      have hs' := heapDen_caller hh hcell hsb hes (by intro _ h; cases h)
      have hg : ∃ md, p.lookup path = some md ∧ md.globals.lookup "$maps" = some (.ref r) := by
        unfold mapsRec? at hrec
        split at hrec
        · split at hrec
          · cases hrec; exact ⟨_, by assumption, by assumption⟩
          · cases hrec
        · cases hrec
      obtain ⟨md, hpl, hgl⟩ := hg
      refine ⟨a, en0, f + 3, ?_, by simp [mapRef, harg, hes, hta], hab, hpa, hcell⟩
      have hf' := evalExpr_lift hf ok_ne_fuel (show f ≤ f + 1 by omega)
      simp [evalExpr.eq_27, evalExpr.eq_7, evalExpr.eq_25, evalList.eq_3, evalList.eq_2, hpl, hgl, getField,
        hr', hu, hf', mapCall, hs', hta, bind, Except.bind, pure, Except.pure]
    · cases hm
  · rename_i x
    cases hl : lookupS env x with
    | none => simp [hl] at hm
    | some v =>
    cases v <;> simp only [hl, reduceCtorEq] at hm
    rename_i s' i'
    split at hm
    rotate_left
    · cases hm
    rename_i hcell
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨w, hw, hd⟩ := lookupS_sound he hl
    obtain ⟨a, en0, hma, rfl, hab, hpa⟩ := hd
    exact ⟨a, en0, 1, by simp [evalExpr.eq_6, hw, bind, Except.bind, pure, Except.pure], hma, hab, hpa, hcell⟩
  · cases hm

theorem evalAll_length {lv : List Value} : ∀ {es : List SExpr} {vs : List Value},
    evalAll ps lv es = some vs → vs.length = es.length
  | [], vs, h => by simp only [evalAll, Option.some.injEq] at h; subst h; rfl
  | e :: es, vs, h => by
    simp only [evalAll, bind, Option.bind] at h
    cases h1 : evalE ps lv e with
    | none => simp [h1] at h
    | some v =>
      cases h2 : evalAll ps lv es with
      | none => simp [h1, h2] at h
      | some vs' =>
        simp only [h1, h2, pure, Option.some.injEq] at h; subst h
        simp [evalAll_length h2]

theorem loopVars_eval' (L : List Value) (n : Nat) : ∀ (vs : List Value) (i : Nat),
    (∀ j (hj : j < vs.length), L[n + i + j]? = some vs[j]) →
    evalAll ps L ((List.range' i vs.length).map fun j => .local (n + j)) = some vs
  | [], _, _ => by simp [evalAll]
  | v :: vs, i, h => by
    have h0 := h 0 (by simp)
    have hr := loopVars_eval' L n vs (i + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j, Nat.add_left_comm] using this)
    simp only [List.length_cons, List.range'_succ, List.map_cons, evalAll, evalE, bind, Option.bind]
    simp only [Nat.add_zero] at h0
    rw [h0]
    simp only [List.getElem_cons_zero] at h0 ⊢
    rw [hr]; rfl

theorem loopVars_eval {lv vs : List Value} :
    evalAll ps (lv ++ vs) (loopVars lv.length vs.length) = some vs := by
  have := loopVars_eval' (ps := ps) (lv ++ vs) lv.length vs 0 (fun j hj => by
    simp [List.getElem?_append_right, hj])
  simpa [loopVars, List.range_eq_range'] using this

theorem loopVars_eval_more {lv vs more : List Value} :
    evalAll ps (lv ++ vs ++ more) (loopVars lv.length vs.length) = some vs := by
  have := loopVars_eval' (ps := ps) (lv ++ vs ++ more) lv.length vs 0 (fun j hj => by
    simp [List.getElem?_append_right, List.getElem?_append_left, hj])
  simpa [loopVars, List.range_eq_range'] using this

theorem gen_count (as pin : List Name) : ∀ (n : Nat) (env : SEnv),
    stateCount pin (generalizeEnv as pin n env).1 = (generalizeEnv as pin n env).2.length
  | _, [] => rfl
  | n, b :: rest => by
    unfold generalizeEnv
    by_cases hc : b.constant = true
    · simp only [hc, ↓reduceIte, stateCount, isState, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        Nat.zero_add]
      exact gen_count as pin n rest
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases hv : b.value with
      | scalar s t =>
        by_cases ha : as.contains b.name = true
        · by_cases hp : pin.contains b.name = true
          · simp only [ha, hp, ↓reduceIte, stateCount, isState, hc, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true, Nat.zero_add]
            exact gen_count as pin n rest
          · simp only [ha, hp, Bool.false_eq_true, ↓reduceIte, stateCount, isState, hc, Bool.not_false,
              Bool.true_and, List.length_cons]
            rw [gen_count as pin (n + 1) rest]; omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, stateCount, isState, Bool.not_true, Bool.false_and,
            Nat.zero_add]
          exact gen_count as pin n rest
      | undef =>
        simp only [stateCount, isState, hc, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        exact gen_count as pin n rest
      | ref _ | bytes _ | havoc | null | str _ | pobj _ _ | ppay _ _ | parsed _ _ | ptoken _ _ _ | pmap _ _ | pcell _ =>
        simp only [stateCount, isState, hc, hv, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        exact gen_count as pin n rest

theorem loopVals_count {pin : List Name} : ∀ {env env' : SEnv} {es : List SExpr}, loopVals pin env env' = some es →
    es.length = stateCount pin env
  | [], [], es, h => by simp only [loopVals, Option.some.injEq] at h; subst h; rfl
  | a :: as, b :: bs, es, h => by
    unfold loopVals at h
    split at h
    · split at h
      · rename_i hs
        split at h
        · rename_i t s t' _ _
          split at h
          · cases hr : loopVals pin as bs with
            | none => simp [hr] at h
            | some es' =>
              simp only [hr, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at h
              subst h
              simp [stateCount, hs, loopVals_count hr]; omega
          · cases h
        · cases h
      · rename_i hs
        have hs' : isState pin a = false := by simpa using hs
        split at h
        · simp [stateCount, hs', loopVals_count h]
        · split at h
          · simp [stateCount, hs', loopVals_count h]
          · cases h
    · cases h
  | [], _ :: _, _, h => by simp [loopVals] at h
  | _ :: _, [], _, h => by simp [loopVals] at h

/-- The loop state on entry. -/
theorem gen_sound (as pin : List Name) {lv : List Value} : ∀ (env : SEnv) (ls : Locals) (n : Nat),
    EnvDen ps base lv env ls →
    HeadOK pin n (generalizeEnv as pin n env).1 ∧
    ∃ vs, evalAll ps lv (generalizeEnv as pin n env).2 = some vs ∧
      ∀ X, (∃ more, X = lv ++ more) → (∀ i (hi : i < vs.length), X[n + i]? = some vs[i]) →
        EnvDen ps base X (generalizeEnv as pin n env).1 ls ∧ FixedDen ps base pin lv (generalizeEnv as pin n env).1 ls
  | [], [], n, .nil => ⟨trivial, [], rfl, fun _ _ _ => ⟨.nil, .nil⟩⟩
  | b :: rest, l :: ls, n, .cons ⟨hn, hc, hv⟩ hrest => by
    unfold generalizeEnv
    by_cases hk : b.constant = true
    · rw [if_pos hk]
      obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls n hrest
      have hst : isState pin b = false := by simp [isState, hk]
      refine ⟨?_, vs, hvs, fun X ext hx => ?_⟩
      · simpa [HeadOK, hst] using hok
      · obtain ⟨h1, h2⟩ := hX X ext hx
        exact ⟨.cons ⟨hn, hc, den_ext ext hv⟩ h1, .cons (fun _ => hv) h2⟩
    · rw [if_neg hk]
      have hk' : b.constant = false := by simpa using hk
      cases hb : b.value with
      | scalar s t =>
        rw [hb] at hv
        by_cases ha : as.contains b.name = true
        · by_cases hp : pin.contains b.name = true
          · simp only [ha, hp, ↓reduceIte]
            obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls n hrest
            have hst : isState pin b = false := by
              show (!b.constant && !pin.contains b.name && _) = false; rw [hp]; simp
            refine ⟨?_, vs, hvs, fun X ext hx => ?_⟩
            · simpa [HeadOK, hst] using hok
            · obtain ⟨h1, h2⟩ := hX X ext hx
              rw [← hb] at hv
              exact ⟨.cons ⟨hn, hc, den_ext ext hv⟩ h1, .cons (fun _ => hv) h2⟩
          have hp' : pin.contains b.name = false := by simpa using hp
          simp only [ha, hp', Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls (n + 1) hrest
          have hst : isState pin { b with value := .scalar (.local n) t } = true := by
            show (!b.constant && !pin.contains b.name && true) = true; rw [hk', hp']; rfl
          refine ⟨?_, l.value :: vs, ?_, fun X ext hx => ?_⟩
          · simpa [HeadOK, hst] using hok
          · simp [evalAll, hv.1, hvs, bind, Option.bind, pure]
          · have h0 := hx 0 (by simp)
            obtain ⟨h1, h2⟩ := hX X ext (fun i hi => by
              have := hx (i + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
            refine ⟨.cons ⟨hn, hc, ?_, hv.2⟩ h1, .cons (fun e => by rw [hst] at e; cases e) h2⟩
            simpa [evalE] using h0
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls n hrest
          have hst : isState pin ⟨b.name, true, .scalar s t⟩ = false := by simp [isState]
          refine ⟨?_, vs, hvs, fun X ext hx => ?_⟩
          · simp only [HeadOK, hst, Bool.false_eq_true, false_implies, true_and, ↓reduceIte]; exact hok
          · obtain ⟨h1, h2⟩ := hX X ext hx
            exact ⟨.cons ⟨hn, fun _ => rfl, den_ext ext hv⟩ h1, .cons (fun _ => hv) h2⟩
      | undef =>
        obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls n hrest
        have hst : isState pin { b with value := .havoc } = false := by simp [isState]
        refine ⟨?_, vs, hvs, fun X ext hx => ?_⟩
        · simpa [HeadOK, hst] using hok
        · obtain ⟨h1, h2⟩ := hX X ext hx
          exact ⟨.cons ⟨hn, hc, trivial⟩ h1, .cons (fun _ => trivial) h2⟩
      | ref _ | bytes _ | havoc | null | str _ | pobj _ _ | ppay _ _ | parsed _ _ | ptoken _ _ _ | pmap _ _ | pcell _ =>
        obtain ⟨hok, vs, hvs, hX⟩ := gen_sound as pin rest ls n hrest
        have hst : isState pin b = false := by simp [isState, hb]
        refine ⟨?_, vs, hvs, fun X ext hx => ?_⟩
        · simpa [HeadOK, hst] using hok
        · obtain ⟨h1, h2⟩ := hX X ext hx
          exact ⟨.cons ⟨hn, hc, den_ext ext hv⟩ h1, .cons (fun _ => hv) h2⟩

/-- The loop state at the end of an iteration. -/
theorem loopVals_sound {pin : List Name} {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) :
    ∀ (env env' : SEnv) (ls ls1 : Locals) (n : Nat) (es : List SExpr),
    loopVals pin env env' = some es → HeadOK pin n env → FixedDen ps base pin lv env ls → EnvDen ps base lv' env' ls1 →
    ∃ vs, evalAll ps lv' es = some vs ∧
      ∀ X, (∃ more, X = lv ++ more) → (∀ i (hi : i < vs.length), X[n + i]? = some vs[i]) →
        EnvDen ps base X env ls1 ∧ FixedDen ps base pin lv env ls1
  | [], [], [], [], n, es, h, _, _, _ => by
    simp only [loopVals, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, fun _ _ _ => ⟨.nil, .nil⟩⟩
  | a :: as, b :: bs, l0 :: ls, l1 :: ls1, n, es, h, hok, .cons hf0 hfr, .cons ⟨hn1, hc1, hv1⟩ hr1 => by
    unfold loopVals at h
    split at h
    · rename_i hnc
      obtain ⟨hn, hc⟩ := hnc
      split at h
      · rename_i hs
        obtain ⟨⟨t0, ha⟩, hok'⟩ : (∃ t, a.value = .scalar (.local n) t) ∧ HeadOK pin (n + 1) as := by
          simpa [HeadOK, hs] using hok
        split at h
        · rename_i t s t' hav hbv
          rw [ha] at hav; cases hav
          split at h
          · rename_i htt
            subst htt
            cases hr : loopVals pin as bs with
            | none => simp [hr] at h
            | some es' =>
              simp only [hr, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at h
              subst h
              rw [hbv] at hv1
              obtain ⟨vs, hvs, hX⟩ := loopVals_sound ext as bs ls ls1 (n + 1) es' hr hok' hfr hr1
              refine ⟨l1.value :: vs, by simp [evalAll, hv1.1, hvs, bind, Option.bind, pure], fun X e hx => ?_⟩
              have h0 := hx 0 (by simp)
              obtain ⟨h1, h2⟩ := hX X e (fun i hi => by
                have := hx (i + 1) (by simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
              refine ⟨.cons ⟨by rw [hn, hn1], (fun h => hc ▸ hc1 h), ?_⟩ h1, .cons (fun e => by rw [hs] at e; cases e) h2⟩
              rw [ha]
              exact ⟨by simpa [evalE] using h0, hv1.2⟩
          · cases h
        · cases h
      · rename_i hs
        have hs' : isState pin a = false := by simpa using hs
        have hok' : HeadOK pin n as := by simpa [HeadOK, hs'] using hok
        have hfix : ∀ w0, SVal.Den ps base lv a.value w0 → SVal.Den ps base lv a.value l1.value := by
          intro w0 hd
          split at h
          · rename_i hh
            rw [hh]; trivial
          · split at h
            · rename_i _ he
              rw [he] at hd ⊢
              exact den_fix ext hd hv1
            · cases h
        have hfa := hfix _ (hf0 hs')
        have hrest : loopVals pin as bs = some es := by
          split at h
          · exact h
          · split at h
            · exact h
            · cases h
        obtain ⟨vs, hvs, hX⟩ := loopVals_sound ext as bs ls ls1 n es hrest hok' hfr hr1
        refine ⟨vs, hvs, fun X e hx => ?_⟩
        obtain ⟨h1, h2⟩ := hX X e hx
        exact ⟨.cons ⟨by rw [hn, hn1], (fun h => hc ▸ hc1 h), den_ext e hfa⟩ h1, .cons (fun _ => hfa) h2⟩
    · cases h
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [loopVals] at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp [loopVals] at h
  | [], [], _ :: _, _, _, _, _, _, hf, _ => by cases hf
  | [], [], [], _ :: _, _, _, _, _, _, he => by cases he
  | _ :: _, _ :: _, [], _, _, _, _, _, hf, _ => by cases hf
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, he => by cases he


end

/-! ## The executor is sound -/

section
variable (ps : Ctx) (base : Nat)

def GV : VOut → List Value → Value × Heap → Prop
  | (v, sh, n), lv, (w, h) => SVal.Den ps base lv v w ∧ HeapDen ps base lv sh h ∧ lv.length = n

def GO : Out → List Value → Flow × Locals × Heap → Prop
  | .next st, lv, (fl, ls, h) => fl = .next ∧ Corr ps base lv st ls h
  | .ret v sh n, lv, (fl, _, h) =>
    ∃ w, fl = .ret w ∧ SVal.Den ps base lv v w ∧ HeapDen ps base lv sh h ∧ lv.length = n
  | .brk l st, lv, (fl, ls, h) => fl = .brk l ∧ Corr ps base lv st ls h
  | .cont l st, lv, (fl, ls, h) => fl = .cont l ∧ Corr ps base lv st ls h

def GD : Out → List Value → Locals × Heap → Prop
  | .next st, lv, (ls, h) => Corr ps base lv st ls h
  | _, _, _ => False

def GA : List SVal × SHeap × Nat → List Value → List Value × Heap → Prop
  | (vs, sh, n), lv, (ws, h) => L2 (SVal.Den ps base lv) vs ws ∧ HeapDen ps base lv sh h ∧ lv.length = n

/-- `$mapInsert($maps.u32.get(t), key, value)`: the key and value are bound as
locals, the write is logged, and the result is the old value wrapped as an option. -/
theorem insert_sim {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hi : mapInsert? p path' fn = true)
    {sh : SHeap} {n s i : Nat} {key val : SExpr} {w : List (Nat × Nat)} {lv ws : List Value} {h : Heap}
    (hw : logWrites sh s i = some w)
    (hvs : L2 (SVal.Den ps base lv) [.pmap s i, .scalar key .text, .scalar val .u32] ws)
    (hh : HeapDen ps base lv sh h) (hcell : sh.cell = none) (hn : lv.length = n) :
    Sim ps lv (.let_ key (.let_ val (.branch (.mapHas s i w (.local n))
            (.let_ (.mapGet s i w (.local n))
              (.leaf (.ref sh.objs.length,
                ⟨sh.objs ++ [⟨.record, [("value", .scalar (.local (n + 2)) .u32)]⟩],
                  some ⟨s, i, w ++ [(n, n + 1)]⟩, sh.cell⟩, n + 3)))
            (.leaf (.null, { sh with log := some ⟨s, i, w ++ [(n, n + 1)]⟩ }, n + 2)))))
      (GV ps base) (fun f => callFunction f p path g ws h) := by
  rcases hvs with _ | ⟨hm, hrest⟩
  rcases hrest with _ | ⟨hk, hrest⟩
  rcases hrest with _ | ⟨hv, hnil⟩
  rcases hnil with _ | _
  rename_i wm wk wv
  obtain ⟨m, en0, hmr, rfl, hmb, hpm⟩ := hm
  obtain ⟨hke, hkt⟩ := hk
  obtain ⟨hve, hvt⟩ := hv
  obtain ⟨en, ha, hcur, hold⟩ := cur_map hh hcell hw hmr hmb hpm
  have hc := insert_call hr hi hcur wk wv
  have hH := write_heapDen hh hcell hw hmr hmb hpm ha hold hn wk wv
  have hlen : (h.set m (.map (setEntry en wk wv))).length = base + sh.objs.length := by simp [hh.1]
  have ha' : mapAfter ps (lv ++ [wk, wv]) s i w = some en := mapAfter_append ps lv _ s i w en ha
  have hk' : (lv ++ [wk, wv])[n]? = some wk := by subst hn; simp
  have hve' : evalE ps (lv ++ [wk]) val = some wv := evalE_append ps lv [wk] val wv hve
  unfold Sim
  simp only [STree.run, hke, hve', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  simp only [evalE, ha', hk', bind, Option.bind]
  cases hl : en.lookup wk with
  | none =>
    simp only [hl, Option.isSome_none, Option.getD_none, ↓reduceIte] at hc ⊢
    exact ⟨20, _, hc, rfl, hH, by simp [hn]⟩
  | some old =>
    simp only [hl, Option.isSome_some, Option.getD_some] at hc ⊢
    cases old with
    | num x =>
      by_cases hx : 0 ≤ x ∧ x ≤ u32Max
      · simp only [hx, and_self, ↓reduceIte, reduceCtorEq] at hc ⊢
        have hH' := heapDen_append [Value.num x] hH
        have hf : FieldsDen ps base (lv ++ wk :: wv :: [Value.num x]) [("value", .scalar (.local (n + 2)) .u32)]
            [("value", .num x)] := by
          refine .cons ⟨rfl, ?_, ?_⟩ .nil
          · subst hn; simp [evalE]
          · exact hx
        obtain ⟨hA, -⟩ := alloc_sound hH' .record (by simpa using hf)
        refine ⟨20, _, hc, ?_, by simpa [ObjectKind.make] using hA, by simp [hn]⟩
        show Value.ref _ = Value.ref (base + sh.objs.length)
        rw [hlen]
      · simp only [hx, ↓reduceIte]
    | _ => simp

/-- Arguments read left to right by a sound reader are sound. -/
theorem args_sim {p : Program} {path : String} {rhs : St → Expr → Option (STree VOut)}
    (hr : ∀ st e T, rhs st e = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GV ps base) (fun f => evalExpr f p path ls h e)) (env : SEnv) :
    ∀ args sh n T, symArgs rhs env sh n args = some T → ∀ lv ls h, Corr ps base lv ⟨env, sh, n⟩ ls h →
      Sim ps lv T (GA ps base) (fun f => evalList f p path ls h args) := by
  intro args
  induction args with
  | nil =>
    intro sh n T hs lv ls h hc
    simp only [symArgs, Option.some.injEq] at hs; subst hs
    exact ⟨1, ([], h), by simp [evalList], .nil, hc.2.1, hc.2.2⟩
  | cons e rest ihr =>
    intro sh n T hs lv ls h hc
    simp only [symArgs, bind, Option.bind] at hs
    cases ht : rhs ⟨env, sh, n⟩ e with
    | none => simp [ht] at hs
    | some t =>
    simp only [ht] at hs
    have h1 := hr _ e t ht lv ls h hc
    refine graft_sim hs h1 (D := fun cv f => do
        let (ws, h2) ← evalList f p path ls cv.2 rest
        return (cv.1 :: ws, h2)) ?_ ?_ ?_
    · intro a lv' cv t' hG hrun hk
      obtain ⟨v, sh', n'⟩ := a
      obtain ⟨w, h'⟩ := cv
      obtain ⟨hw, hh', hn'⟩ := hG
      have ext := run_ext ps t lv lv' _ hrun
      cases hra : symArgs rhs env sh' n' rest with
      | none => simp [hra] at hk
      | some R =>
      simp only [hra] at hk
      have hR := ihr sh' n' R hra lv' ls h' ⟨envDen_ext ext hc.1, hh', hn'⟩
      refine graft_sim hk hR (D := fun cw _ => .ok (w :: cw.1, cw.2)) ?_ ?_ ?_
      · intro b lv'' cw t'' hG2 hrun2 hk2
        obtain ⟨vs, sh'', n''⟩ := b
        obtain ⟨ws, h''⟩ := cw
        obtain ⟨hws, hh'', hn''⟩ := hG2
        simp only [Option.some.injEq] at hk2; subst hk2
        exact ⟨0, _, rfl, .cons (den_ext (run_ext ps R lv' lv'' _ hrun2) hw) hws, hh'', hn''⟩
      · intro b lv'' cw t'' f f' r _ _ _ hcw hd hne
        refine ⟨f, ?_⟩
        rw [← hd]; simp [hcw, bind, Except.bind, pure, Except.pure]
      · intro f hcw
        exact ⟨f, by simp [hcw, bind, Except.bind]⟩
    · intro a lv' cv t' f f' r _ _ _ hcv hd hne
      subst hd
      refine ⟨max f f' + 1, ?_⟩
      cases hrest : evalList f' p path ls cv.2 rest with
      | error err =>
        simp only [hrest, bind, Except.bind] at hne ⊢
        simp [evalList, evalExpr_lift hcv ok_ne_fuel (Nat.le_max_left f f'),
          evalList_lift hrest hne (Nat.le_max_right f f'), bind, Except.bind]
      | ok res =>
        simp [evalList, evalExpr_lift hcv ok_ne_fuel (Nat.le_max_left f f'),
          evalList_lift hrest ok_ne_fuel (Nat.le_max_right f f'), bind, Except.bind, pure, Except.pure]
    · intro f hcv
      exact ⟨f + 1, by simp [evalList, hcv, bind, Except.bind]⟩

/-- What Rust's `parse` reads is in range of its type. -/
theorem parse_hasTy {sg : Bool} {us : List Nat} {m : Int} (h : TextParse.parse sg us = some m) :
    hasTy (.num m) (if sg then .i32 else .u32) := by
  cases us with
  | nil => simp [TextParse.parse] at h
  | cons x rest =>
    unfold TextParse.parse at h
    simp only at h
    by_cases he : (if (sg && x == 45 || x == 43) = true then rest else x :: rest).isEmpty = true
    · rw [ite_eq_left he] at h; cases h
    · rw [ite_eq_right he] at h
      obtain ⟨v, hd, hv⟩ := Option.map_eq_some_iff.mp h
      have hle := ParseHelper.digitsGo_le hd (Nat.zero_le _)
      subst hv
      cases sg <;> cases hx : (x == 45) <;> simp_all [hasTy, TextParse.limit, u32Max] <;> omega

def Good (p : Program) (k : Nat) : Prop :=
  (∀ path sh n g vs T, symCall k p path sh n g vs = some T → ∀ lv ws h, L2 (SVal.Den ps base lv) vs ws →
      HeapDen ps base lv sh h → lv.length = n →
      Sim ps lv T (GV ps base) (fun f => callFunction f p path g ws h)) ∧
  (∀ path st e T, symRhs k p path st e = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GV ps base) (fun f => evalExpr f p path ls h e)) ∧
  (∀ path c st bs T, symDecl k p path c st bs = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GD ps base) (fun f => execDecl f p path c ls h bs)) ∧
  (∀ path st s T, symStmt k p path st s = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h s)) ∧
  (∀ path st ss T, symList k p path st ss = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GO ps base) (fun f => execList f p path ls h ss))

theorem good_zero (p : Program) : Good ps base p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
    | (rename_i hs _ _ _ _ _ _; simp [symCall] at hs)
    | (rename_i hs _ _ _ _; simp [symRhs] at hs)
    | (rename_i hs _ _ _ _; simp [symDecl] at hs)
    | (rename_i hs _ _ _ _; simp [symStmt] at hs)
    | (rename_i hs _ _ _ _; simp [symList] at hs)

theorem branch_step {p : Program} {path : String} {ls : Locals} {h : Heap} {c : Expr} {yes : Stmt}
    {no : Option Stmt} {fc : Nat} {b : Bool} (hfc : evalExpr fc p path ls h c = .ok (.bool b, h)) (F : Nat) :
    execStmt (max fc F + 1) p path ls h (.branch c yes no) =
      if b then execStmt (max fc F) p path ls h yes else
      match no with
      | some no => execStmt (max fc F) p path ls h no
      | none => .ok (.next, ls, h) := by
  cases b <;> cases no <;> simp [execStmt.eq_7, eval_max hfc, bind, Except.bind, pure, Except.pure]

theorem tag_sim {k : Nat} {p : Program} {path : String} {st : St} {ls : Locals} {h : Heap} {lv : List Value}
    {q : Name} {name : String} {yes : Stmt} {no : Option Stmt} {i : Nat}
    {vars : List (Name × List (Name × FTy))} {Y N : STree Out}
    (hc : Corr ps base lv st ls h) (hv : lookupS st.env q = some (.ppay i vars)) (hcell : st.heap.cell = none)
    (IH : ∀ st' s T, symStmt k p path st' s = some T → ∀ lv ls h, Corr ps base lv st' ls h →
      Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h s))
    (hy : symStmt k p path ⟨refineS st.env q (tagYes i vars name), st.heap, st.n⟩ yes = some Y)
    (hN : (match no with
      | some no => symStmt k p path ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩ no
      | none => some (.leaf (.next ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩))) = some N) :
    Sim ps lv (.branch (.tagIs i name) Y N) (GO ps base)
      (fun f => execStmt f p path ls h (.branch (.bin .strictEq (.field (.var q) "$tag") (.lit (.str name))) yes no)) := by
  obtain ⟨he, hh, hn⟩ := hc
  obtain ⟨w, hw, hpa⟩ := lookupS_sound he hv
  obtain ⟨harg, a, vs, n, fs, rfl, hab, hpa', htag, hfs, hty⟩ := hpa
  have hha := heapDen_caller hh hcell hab hpa' (by intro _ h; cases h)
  have hfc : evalExpr 3 p path ls h (.bin .strictEq (.field (.var q) "$tag") (.lit (.str name))) =
      .ok (.bool (decide (n = name)), h) := by
    simp [evalExpr, hw, getField, hha, htag, binary, Lit.value, bind, Except.bind, pure, Except.pure]
  have hE : evalE ps lv (.tagIs i name) = some (.bool (decide (n = name))) := by
    simp [evalE, fieldOf, harg, hpa', htag]
  have step := branch_step (yes := yes) (no := no) hfc
  by_cases hnm : n = name
  · subst hnm
    have he' : EnvDen ps base lv (refineS st.env q (tagYes i vars n)) ls := by
      simp only [tagYes, hfs]
      exact refineS_sound he hw ⟨harg, a, vs, rfl, hab, hpa', hty⟩
    have hY := IH _ yes Y hy lv ls h ⟨he', hh, hn⟩
    refine sim_congr (by simp [STree.run, hE]) (sim_post hY ?_ ?_)
    · intro f a lv' b' _ hb' hG
      exact ⟨max 3 f + 1, b', by rw [step]; simp only [decide_true, ↓reduceIte]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
    · intro f hb'
      exact ⟨max 3 f + 1, by rw [step]; simp only [decide_true, ↓reduceIte]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
  · have he' : EnvDen ps base lv (refineS st.env q (tagNo i vars name)) ls :=
      refineS_sound he hw ⟨harg, a, vs, n, fs, rfl, hab, hpa', htag,
        by rw [lookup_filter_ne vars name n hnm]; exact hfs, hty⟩
    cases no with
    | none =>
      simp only [Option.some.injEq] at hN; subst hN
      refine sim_congr (T := .leaf (Out.next ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩))
        (by simp [STree.run, hE, hnm]) ?_
      exact ⟨max 3 0 + 1, (.next, ls, h), by show execStmt _ _ _ _ _ _ = _; rw [step]; simp [hnm], rfl, he', hh, hn⟩
    | some no' =>
      have hN' := IH _ no' N hN lv ls h ⟨he', hh, hn⟩
      refine sim_congr (by simp [STree.run, hE, hnm]) (sim_post hN' ?_ ?_)
      · intro f a lv' b' _ hb' hG
        exact ⟨max 3 f + 1, b', by rw [step]; simp only [hnm, decide_false, Bool.false_eq_true, ↓reduceIte]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
      · intro f hb'
        exact ⟨max 3 f + 1, by rw [step]; simp only [hnm, decide_false, Bool.false_eq_true, ↓reduceIte]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩

/-- The compact emitter's byte-index guard throws exactly when the index is at least `b`. -/
theorem index_guard_sim {p : Program} {path : String} {st : St} {ls : Locals} {h : Heap} {lv : List Value}
    {v : Name} {b : Int} {s : SExpr} {yes : Stmt} {no : Option Stmt}
    (hc : Corr ps base lv st ls h) (hv : lookupS st.env v = some (.scalar s .u32))
    (hy : isThrow yes = true) (hno : isEmptyElse no = true) (hb0 : 0 ≤ b) (hb1 : b ≤ u32Max) :
    Sim ps lv (.branch (.greaterEq s (.lit b.toNat)) .panic (.leaf (.next st))) (GO ps base)
      (fun f => execStmt f p path ls h (.branch (indexGuardE v b) yes no)) := by
  obtain ⟨w, hl, hd⟩ := lookupS_sound hc.1 hv
  obtain ⟨x, rfl, hx, hx0, _⟩ := den_u32 hd
  have hg := eval_index_guard (p := p) (path := path) (h := h) hl hx0 b 0
  have step := branch_step (yes := yes) (no := no) hg 10
  have hbn : ((b.toNat : Nat) : Int) = b := Int.toNat_of_nonneg hb0
  unfold Sim
  by_cases hge : x ≥ b
  · simp only [STree.run, evalE, hx, hbn, hb1, ↓reduceIte, compareNum, hge, decide_true]
    refine ⟨max 7 10 + 1, ?_⟩
    rw [step]; simp only [hge, decide_true, ↓reduceIte]
    exact throw_exec hy ls h
  · simp only [STree.run, evalE, hx, hbn, hb1, ↓reduceIte, compareNum, hge, decide_false]
    refine ⟨max 7 10 + 1, (.next, ls, h), ?_, rfl, hc⟩
    rw [step]; simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases isEmptyElse_cases hno with rfl | rfl
    · rfl
    · simp [execStmt.eq_6, execList, bind, Except.bind, pure, Except.pure]

/-- `if (typeof v === "bigint") ...` never runs its first branch. -/
theorem bigint_exec {p : Program} {path : String} {ls : Locals} {h : Heap} {v : Name} {x : Value}
    (hl : lookup ls v = .ok x) (hx : typeName x ≠ "bigint") (yes : Stmt) (no : Option Stmt) (F : Nat) :
    execStmt (max 3 F + 1) p path ls h (.branch (bigintE v) yes no) =
      match no with
      | some no => execStmt (max 3 F) p path ls h no
      | none => .ok (.next, ls, h) := by
  have hg := eval_bigint (p := p) (path := path) (h := h) hl hx 0
  rw [branch_step hg F]; rfl

/-- What `callFunction` does with the flow its body ended in. -/
def finish : Flow × Locals × Heap → Except Fault (Value × Heap)
  | (.next, _, h) => .ok (.undef, h)
  | (.ret v, _, h) => .ok (v, h)
  | _ => .error .stuck

/-! ## `switch` -/

/-- `switchFrom` as a walk over the clauses from clause `j` on. -/
def selectFrom (all : List (Option Lit × List Stmt)) (v : Value) : Nat → List (Option Lit × List Stmt) → List Stmt
  | _, [] => match all.findIdx? (·.1.isNone) with
    | some i => (all.drop i).flatMap (·.2)
    | none => []
  | j, c :: rest =>
    if (c.1.map Lit.value == some v) = true then (all.drop j).flatMap (·.2) else selectFrom all v (j + 1) rest

theorem selectFrom_eq (all : List (Option Lit × List Stmt)) (v : Value) :
    ∀ (l : List (Option Lit × List Stmt)) (j : Nat),
    selectFrom all v j l = match l.findIdx? (fun c => c.1.map Lit.value == some v) with
      | some i => (all.drop (j + i)).flatMap (·.2)
      | none => selectFrom all v 0 []
  | [], j => by simp [selectFrom, List.findIdx?_nil]
  | c :: rest, j => by
    rw [List.findIdx?_cons]
    simp only [selectFrom]
    split
    · simp
    · rw [selectFrom_eq all v rest (j + 1)]
      cases List.findIdx? (fun c => c.1.map Lit.value == some v) rest <;>
        simp [selectFrom, Nat.add_assoc, Nat.add_comm 1]

theorem switchFrom_eq (all : List (Option Lit × List Stmt)) (v : Value) :
    switchFrom all v = selectFrom all v 0 all := by
  rw [selectFrom_eq]
  unfold switchFrom
  cases List.findIdx? (fun c => c.1.map Lit.value == some v) all <;> simp [selectFrom] <;> rfl

theorem chain_sim {ps : Ctx} {base : Nat} {p : Program} {path : String} {lv : List Value} {ls : Locals}
    {h : Heap} (all : List (Option Lit × List Stmt)) {s : SExpr} {x : Int} (hx : evalE ps lv s = some (.num x))
    {run : Nat → Option (STree Out)} {dflt : Option (STree Out)}
    (hrun : ∀ i t, run i = some t →
      Sim ps lv t (GO ps base) (fun f => execList f p path ls h ((all.drop i).flatMap (·.2))))
    (hdflt : ∀ t, dflt = some t →
      Sim ps lv t (GO ps base) (fun f => execList f p path ls h (selectFrom all (.num x) 0 []))) :
    ∀ l j t, switchChain run s dflt j l = some t →
      Sim ps lv t (GO ps base) (fun f => execList f p path ls h (selectFrom all (.num x) j l))
  | [], j, t, ht => by
    simp only [switchChain] at ht
    exact hdflt t ht
  | (some (.num n), _) :: rest, j, t, ht => by
    simp only [switchChain] at ht
    split at ht
    · rename_i hn
      simp only [bind, Option.bind] at ht
      cases hr : run j with
      | none => simp [hr] at ht
      | some y =>
        cases hn' : switchChain run s dflt (j + 1) rest with
        | none => simp [hr, hn'] at ht
        | some z =>
          simp only [hr, hn', pure, Option.some.injEq] at ht; subst ht
          have hcond : evalE ps lv (.equal s (.lit n.toNat)) = some (.bool (decide (x = n))) := by
            have : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn.1
            simp [evalE, hx, this, hn.2, equalValues]
          by_cases hxn : x = n
          · subst hxn
            refine sim_congr (T := y) (by simp [STree.run, hcond]) ?_
            simpa [selectFrom, Lit.value] using hrun j y hr
          · refine sim_congr (T := z) (by simp [STree.run, hcond, hxn]) ?_
            have := chain_sim all hx hrun hdflt rest (j + 1) z hn'
            have hne : (some (Value.num n) == some (Value.num x)) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq, Value.num.injEq]; omega
            simpa [selectFrom, Lit.value, hne] using this
    · cases ht
  | (some (.str _), _) :: rest, j, t, ht => by simp [switchChain] at ht
  | (none, _) :: rest, j, t, ht => by
    simp only [switchChain] at ht
    simpa [selectFrom] using chain_sim all hx hrun hdflt rest (j + 1) t ht

theorem callFunction_body {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (f : Nat) (ws : List Value) (h : Heap) :
    callFunction (f + 1) p path g ws h = execList f p path' (bindParams fn.params ws) h fn.body >>= finish := by
  simp only [callFunction.eq_2, hr]
  congr 1
  funext c
  obtain ⟨fl, ls, h'⟩ := c
  cases fl <;> rfl

theorem iterate_after (step : List Value → Outcome) (after : List Value → Outcome) :
    ∀ k vs, iterate step after k vs = match iterate step .exit k vs with
      | .exit vs' => after vs'
      | .panic => .panic
      | _ => .stuck
  | 0, _ => rfl
  | k + 1, vs => by
    simp only [iterate]
    cases step vs with
    | next vs' => exact iterate_after step after k vs'
    | _ => rfl

theorem finishWith_run (ps : Ctx) (L : Out → Option Tree) : ∀ (T : STree Out) (tree : Tree),
    finishWith L T = some tree → ∀ lv,
    match T.run ps lv with
    | .ok o lv' => ∃ t, L o = some t ∧ evalT ps lv tree = evalT ps lv' t
    | .panic => evalT ps lv tree = .panic
    | .stuck => evalT ps lv tree = .stuck := by
  intro T
  induction T with
  | leaf a => intro tree ht lv; exact ⟨tree, ht, rfl⟩
  | panic => intro tree ht lv; simp only [finishWith, Option.some.injEq] at ht; subst ht; rfl
  | branch c y n ihy ihn =>
    intro tree ht lv
    simp only [finishWith, bind, Option.bind] at ht
    cases hy : finishWith L y with
    | none => simp [hy] at ht
    | some Y =>
      cases hn : finishWith L n with
      | none => simp [hy, hn] at ht
      | some N =>
        simp only [hy, hn, pure, Option.some.injEq] at ht; subst ht
        have hY := ihy Y hy lv
        have hN := ihn N hn lv
        simp only [STree.run, evalT, Cond.expr]
        generalize evalE ps lv c = e
        rcases e with _ | (_ | (_ | _) | _ | _ | _ | _) <;> first | exact hY | exact hN | rfl
  | bind op a b t ih =>
    intro tree ht lv
    simp only [finishWith, bind, Option.bind] at ht
    cases h1 : finishWith L t with
    | none => simp [h1] at ht
    | some T' =>
      simp only [h1, pure, Option.some.injEq] at ht; subst ht
      simp only [STree.run, evalT]
      generalize checked op (evalE ps lv a) (evalE ps lv b) = o
      rcases o with v | _ | _ | _ | _ | _ | _ | _ | _
      · exact ih T' h1 _
      all_goals rfl
  | let_ e t ih =>
    intro tree ht lv
    simp only [finishWith, bind, Option.bind] at ht
    cases h1 : finishWith L t with
    | none => simp [h1] at ht
    | some T' =>
      simp only [h1, pure, Option.some.injEq] at ht; subst ht
      simp only [STree.run, evalT]
      cases evalE ps lv e with
      | some v => exact ih T' h1 _
      | none => rfl
  | loop i b t ih =>
    intro tree ht lv
    simp only [finishWith, bind, Option.bind] at ht
    cases h1 : finishWith L t with
    | none => simp [h1] at ht
    | some T' =>
      simp only [h1, pure, Option.some.injEq] at ht; subst ht
      simp only [STree.run, evalT]
      cases evalAll ps lv i with
      | none => rfl
      | some vs =>
        simp only
        rw [iterate_after _ (fun vs => evalT ps (lv ++ vs) T')]
        generalize iterate _ Outcome.exit _ vs = o
        rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
        all_goals first | rfl | exact ih T' h1 _

/-! ### One step of a JS loop -/

section
variable {p : Program} {path : String} {label : Option Name} {c : Expr} {body : Stmt}

/-- What a block labelled `l` hands on. -/
def labelFlow (l : Name) : Flow × Locals × Heap → Flow × Locals × Heap
  | (.brk (some l'), ls, h) => if l' = l then (.next, ls, h) else (.brk (some l'), ls, h)
  | r => r

theorem exec_labeled {ls : Locals} {h : Heap} {f : Nat} {l : Name} :
    execStmt (f + 1) p path ls h (.labeled l body) =
      (execStmt f p path ls h body) >>= fun r => .ok (labelFlow l r) := by
  rw [execStmt.eq_15]
  cases execStmt f p path ls h body with
  | error e => rfl
  | ok r =>
    obtain ⟨fl, ls', h'⟩ := r
    cases fl with
    | brk lo =>
      cases lo with
      | none => rfl
      | some l' => by_cases e : l' = l <;> simp [labelFlow, e, bind, Except.bind, pure, Except.pure]
    | _ => rfl

theorem loop_false {ls : Locals} {h : Heap} {fc : Nat}
    (hc : evalExpr fc p path ls h c = .ok (.bool false, h)) :
    execStmt (fc + 1) p path ls h (.loop label c body) = .ok (.next, ls, h) := by
  simp [execStmt.eq_8, hc, bind, Except.bind, pure, Except.pure]

theorem loop_throw {ls : Locals} {h : Heap} {fc fb : Nat}
    (hc : evalExpr fc p path ls h c = .ok (.bool true, h))
    (hb : execStmt fb p path ls h body = .error .thrown) :
    ∃ F, execStmt F p path ls h (.loop label c body) = .error .thrown :=
  ⟨max fc fb + 1, by
    simp [execStmt.eq_8, eval_max hc, execStmt_lift hb thrown_ne_fuel (Nat.le_max_right fc fb), bind,
      Except.bind]⟩

/-- An iteration that goes round again. -/
theorem loop_again {ls ls' : Locals} {h h' : Heap} {fc fb f2 : Nat} {fl : Flow}
    {r : Except Fault (Flow × Locals × Heap)}
    (hc : evalExpr fc p path ls h c = .ok (.bool true, h))
    (hb : execStmt fb p path ls h body = .ok (fl, ls', h'))
    (hfl : fl = .next ∨ fl = .cont none ∨ ∃ x, fl = .cont (some x) ∧ label = some x)
    (hr : execStmt f2 p path ls' h' (.loop label c body) = r) (ne : r ≠ .error .fuel) :
    ∃ F, execStmt F p path ls h (.loop label c body) = r := by
  refine ⟨max (max fc fb) f2 + 1, ?_⟩
  have e1 := evalExpr_lift hc ok_ne_fuel (Nat.le_trans (Nat.le_max_left fc fb) (Nat.le_max_left _ f2))
  have e2 := execStmt_lift hb ok_ne_fuel (Nat.le_trans (Nat.le_max_right fc fb) (Nat.le_max_left _ f2))
  have e3 := execStmt_lift hr ne (Nat.le_max_right (max fc fb) f2)
  generalize max (max fc fb) f2 = F at e1 e2 e3
  rcases hfl with rfl | rfl | ⟨x, rfl, rfl⟩ <;> simp [execStmt.eq_8, e1, e2, e3, bind, Except.bind]

/-- An iteration that returns from the function. -/
theorem loop_ret {ls ls' : Locals} {h h' : Heap} {fc fb : Nat} {w : Value}
    (hc : evalExpr fc p path ls h c = .ok (.bool true, h))
    (hb : execStmt fb p path ls h body = .ok (.ret w, ls', h')) :
    ∃ F, execStmt F p path ls h (.loop label c body) = .ok (.ret w, ls', h') := by
  refine ⟨max fc fb + 1, ?_⟩
  have e1 := evalExpr_lift hc ok_ne_fuel (Nat.le_max_left fc fb)
  have e2 := execStmt_lift hb ok_ne_fuel (Nat.le_max_right fc fb)
  generalize max fc fb = F at e1 e2
  simp [execStmt.eq_8, e1, e2, bind, Except.bind, pure, Except.pure]

/-- An iteration that leaves the loop. -/
theorem loop_brk {ls ls' : Locals} {h h' : Heap} {fc fb : Nat} {fl : Flow}
    (hc : evalExpr fc p path ls h c = .ok (.bool true, h))
    (hb : execStmt fb p path ls h body = .ok (fl, ls', h'))
    (hfl : fl = .brk none ∨ ∃ x, fl = .brk (some x) ∧ label = some x) :
    ∃ F, execStmt F p path ls h (.loop label c body) = .ok (.next, ls', h') := by
  refine ⟨max fc fb + 1, ?_⟩
  have e1 := evalExpr_lift hc ok_ne_fuel (Nat.le_max_left fc fb)
  have e2 := execStmt_lift hb ok_ne_fuel (Nat.le_max_right fc fb)
  generalize max fc fb = F at e1 e2
  rcases hfl with rfl | ⟨x, rfl, rfl⟩ <;> simp [execStmt.eq_8, e1, e2, bind, Except.bind, pure, Except.pure]

end

def textBody (v : Name) : Stmt :=
  .ret (some (.and (.bin .strictEq (.typeOf (.var v)) (.lit (.str "string"))) (.isWellFormed (.var v))))

theorem textGuard?_spec {fn : Function} (h : textGuard? fn = true) : ∃ v, fn.params = [v] ∧ fn.body = [textBody v] := by
  unfold textGuard? at h
  split at h
  · rename_i v v1 v2 hp hb
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, hp, hb⟩
  · cases h

theorem text_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : textGuard? fn = true) (w : Value) (h : Heap) :
    callFunction 30 p path g [w] h = .ok (.bool (okTy h w .text), h) := by
  obtain ⟨v, hp, hb⟩ := textGuard?_spec hg
  simp only [callFunction.eq_2, hr, hp, bindParams, hb, textBody]
  cases w <;> simp [okTy, execList.eq_3, execList.eq_2, execStmt, evalExpr, lookup, List.find?,
    binary, typeName, Lit.value, bind, Except.bind, pure, Except.pure, finish]

theorem text_guard_stmt {p : Program} {path path' : String} {ls : Locals} {h : Heap} {q g : Name} {fn : Function}
    {yes : Stmt} {w : Value} (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : textGuard? fn = true)
    (hy : isThrow yes = true) (hq : lookup ls q = .ok w) :
    execStmt 40 p path ls h (.branch (.not (.call g [.var q])) yes none) =
      if okTy h w .text then .ok (.next, ls, h) else .error .thrown := by
  have hc := text_call hr hg w h
  have hc' : callFunction 37 p path g [w] h = .ok (.bool (okTy h w .text), h) :=
    callFunction_lift hc (by simp) (by omega)
  have ht := execStmt_lift (p := p) (path := path) (throw_exec hy ls h) thrown_ne_fuel (show 10 ≤ 39 by omega)
  cases hok : okTy h w .text <;> rw [hok] at hc' <;>
    simp [execStmt.eq_7, evalExpr.eq_15, evalExpr.eq_10, evalExpr.eq_6, evalList.eq_3, evalList.eq_2, hq, hc', ht,
      bind, Except.bind, pure, Except.pure]

theorem cell_guard_stmt {p : Program} {path path' : String} {ls : Locals} {h : Heap} {q g : Name} {fn : Function}
    {yes : Stmt} {w : Value} (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : textGuard? fn = true)
    (hq : lookup ls q = .ok w) (hok : okTy h w .cell = true) :
    execStmt 40 p path ls h
      (.branch (.or (.or (.bin .strictEq (.var q) .null) (.bin .strictNe (.typeOf (.var q)) (.lit (.str "object"))))
        (.not (.call g [.field (.var q) "value"]))) yes none) = .ok (.next, ls, h) := by
  cases w with
  | ref a =>
    cases ha : h[a]? with
    | none => simp [okTy, ha] at hok
    | some o =>
      cases o with
      | record vs =>
        cases hv : vs.lookup "value" with
        | none => simp [okTy, ha, hv] at hok
        | some v =>
          cases v with
          | str t =>
            have hc := text_call hr hg (.str t) h
            have hc' : callFunction 36 p path g [.str t] h = .ok (.bool true, h) := by
              have := callFunction_lift hc (by simp) (show 30 ≤ 36 by omega); simpa [okTy] using this
            simp [execStmt.eq_7, evalExpr, evalList.eq_3, evalList.eq_2, hq, hc', getField, ha, hv,
              binary, typeName, Lit.value, bind, Except.bind, pure, Except.pure]
          | _ => simp [okTy, ha, hv] at hok
      | _ => simp [okTy, ha] at hok
  | _ => simp [okTy] at hok

/-- A text value the executor holds denotes a JavaScript string. -/
theorem isText_str {lv : List Value} {v : SVal} {w : Value} (hv : isText (some v) = true)
    (hd : SVal.Den ps base lv v w) : ∃ t, w = .str t := by
  rcases v with ⟨s, t⟩ | _ | _ | _ | _ | _ | s | _ | _ | _ | _ | _ <;> simp [isText] at hv
  · cases t <;> simp [isText] at hv
    obtain ⟨_, hty⟩ := hd
    cases w <;> simp [hasTy] at hty
    exact ⟨_, rfl⟩
  · exact ⟨s, hd⟩

/-- A guard of an inlined callee that `guardPasses` reads goes on to the next statement. -/
theorem guard_pass_sim {p : Program} {path : String} {st : St} {ls : Locals} {h : Heap} {lv : List Value}
    {c : Expr} {yes : Stmt} {no : Option Stmt} (hc : Corr ps base lv st ls h)
    (hg : (isThrow yes && no.isNone && guardPasses p path st c) = true) :
    Sim ps lv (.leaf (Out.next st)) (GO ps base) (fun f => execStmt f p path ls h (.branch c yes no)) := by
  obtain ⟨he, hh, hn⟩ := hc
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨hy, hno⟩, hgp⟩ := hg
  cases no with
  | some _ => simp at hno
  | none =>
  show ∃ f b, _ = _ ∧ _
  refine ⟨40, (.next, ls, h), ?_, rfl, he, hh, hn⟩
  unfold guardPasses at hgp
  split at hgp
  · rename_i g q
    split at hgp
    · rename_i path' fn hr
      simp only [Bool.and_eq_true] at hgp
      obtain ⟨htg, hit⟩ := hgp
      cases hl : lookupS st.env q with
      | none => simp [isText, hl] at hit
      | some sv =>
        rw [hl] at hit
        obtain ⟨w, hw, hd⟩ := lookupS_sound he hl
        obtain ⟨t, rfl⟩ := isText_str ps base hit hd
        show execStmt 40 p path ls h _ = _
        rw [text_guard_stmt hr htg hy hw]
        simp [okTy]
    · cases hgp
  · rename_i q1 q2 q3 g
    split at hgp
    · rename_i path' fn a hr hl
      cases hr' : st.heap.objs[a]? with
      | none => simp [hr'] at hgp
      | some r =>
        simp only [hr', Bool.and_eq_true, beq_iff_eq] at hgp
        obtain ⟨⟨⟨⟨htg, rfl⟩, rfl⟩, hk⟩, hit⟩ := hgp
        obtain ⟨w, hw, hd⟩ := lookupS_sound he hl
        simp only [SVal.Den] at hd; subst hd
        obtain ⟨fs, hfs, hfd⟩ := hh.2.1 a r hr'
        cases hv : r.fields.lookup "value" with
        | none => simp [isText, hv] at hit
        | some v =>
          rw [hv] at hit
          obtain ⟨w', hw', hd'⟩ := fields_lookup hfd hv
          obtain ⟨t, rfl⟩ := isText_str ps base hit hd'
          rw [hk] at hfs
          show execStmt 40 p path ls h _ = _
          exact cell_guard_stmt hr htg hw (by simp [okTy, hfs, ObjectKind.make, hw'])
    · cases hgp
  · cases hgp

section
variable {ps base} {p : Program} {k : Nat} (ih : Good ps base p k)
include ih

theorem call_good : ∀ path sh n g vs T, symCall (k + 1) p path sh n g vs = some T → ∀ lv ws h,
    L2 (SVal.Den ps base lv) vs ws → HeapDen ps base lv sh h → lv.length = n →
    Sim ps lv T (GV ps base) (fun f => callFunction f p path g ws h) := by
  intro path sh n g vs T hs lv ws h hvs hh hn
  simp only [symCall] at hs
  split at hs
  · cases hs
  · rename_i path' fn hr
    split at hs
    · -- a checked helper
      rename_i op a b hop
      simp only [Option.some.injEq] at hs; subst hs
      rcases hvs with _ | ⟨hwa, hrest⟩
      rcases hrest with _ | ⟨hwb, hnil⟩
      rcases hnil with _ | _
      obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u32 hwa
      obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u32 hwb
      have hc := helper_call hr hop ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h
      unfold Sim
      simp only [STree.run, hx, hy, checked]
      rw [if_pos ⟨hx0, hx1, hy0, hy1⟩]
      by_cases hok : 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max
      · simp only [hok, and_self, ↓reduceIte] at hc ⊢
        refine ⟨30, _, hc, ?_, heapDen_append _ hh, by simp [hn]⟩
        refine ⟨by simp [evalE, ← hn], by simpa [hasTy] using hok⟩
      · simp only [hok, ↓reduceIte] at hc ⊢
        exact ⟨30, hc⟩
    · -- a checked `u64` helper
      rename_i op a b hop
      simp only [Option.some.injEq] at hs; subst hs
      rcases hvs with _ | ⟨hwa, hrest⟩
      rcases hrest with _ | ⟨hwb, hnil⟩
      rcases hnil with _ | _
      obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u64 hwa
      obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u64 hwb
      have hc := helper64_call hr hop ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h
      unfold Sim
      simp only [STree.run, hx, hy, checked]
      rw [if_pos ⟨hx0, hx1, hy0, hy1⟩]
      by_cases hok : 0 ≤ op.apply x y ∧ op.apply x y ≤ u64Max
      · simp only [hok, and_self, ↓reduceIte] at hc ⊢
        refine ⟨30, _, hc, ?_, heapDen_append _ hh, by simp [hn]⟩
        refine ⟨by simp [evalE, ← hn], by simpa [hasTy] using hok⟩
      · simp only [hok, ↓reduceIte] at hc ⊢
        exact ⟨30, hc⟩
    · -- A checked `u64` shift.
      rename_i shl a b hop _
      simp only [Option.some.injEq] at hs; subst hs
      rcases hvs with _ | ⟨hwa, hrest⟩
      rcases hrest with _ | ⟨hwb, hnil⟩
      rcases hnil with _ | _
      obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u64 hwa
      obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u64 hwb
      have hc := shift64_call hr hop hx0 hy0 h
      unfold Sim
      by_cases hbad : 64 ≤ y
      · simp [STree.run, evalE, hy, compareNum, hbad]
        exact ⟨30, by simpa [hbad] using hc⟩
      · have hgood : y < 64 := by omega
        have bound : (shift64Val shl x.toNat y.toNat : Int) ≤ u64Max := by
          unfold shift64Val; unfold u64Max at hx1 ⊢
          split
          · have hm := Nat.mod_lt (x.toNat <<< y.toNat) (by decide : 0 < 18446744073709551616)
            omega
          · rw [Nat.shiftRight_eq_div_pow]
            have hd := Nat.div_le_self x.toNat (2 ^ y.toNat)
            omega
        simp only [ite_eq_right hbad] at hc
        simp [STree.run, evalE, hy, compareNum, hbad, hgood]
        refine ⟨30, _, _, hc, ⟨?_, ?_⟩, hh, hn⟩
        · cases shl <;> simp [evalE, hx, hy, hx0, hy0, hgood, shift64Val]
        · exact ⟨by simp, bound⟩
    · -- the map insert helper
      rename_i _ _ s i key val
      split at hs
      · rename_i hins
        obtain ⟨hins, hcell⟩ := hins
        simp only [bind, Option.bind] at hs
        cases hw : logWrites sh s i with
        | none => simp [hw] at hs
        | some w =>
          simp only [hw, pure, Option.some.injEq] at hs; subst hs
          exact insert_sim ps base hr hins hw hvs hh hcell hn
      · cases hs
    · split at hs
      · -- `$parse_decimal`: its local is defined exactly when the text is short enough
        rename_i t sg hg _ _ _ _
        simp only [Option.some.injEq] at hs; subst hs
        rcases hvs with _ | ⟨hw1, hrest⟩
        rcases hrest with _ | ⟨hw2, hnil⟩
        rcases hnil with _ | _
        rename_i w1 w2
        obtain ⟨ht1, ht2⟩ := hw1
        obtain ⟨hb1, -⟩ := hw2
        simp only [evalE, Option.some.injEq] at hb1; subst hb1
        cases w1 <;> simp only [hasTy] at ht2
        rename_i str
        unfold Sim
        by_cases hL : (utf16 str).length < 9007199254740992
        · have hc := ParseHelper.parse_call hr hg sg hL h
          have ev : ∃ v0, evalE ps lv (.parseOr sg t (.lit 0)) = some v0 := by
            simp only [evalE, ht1, ite_eq_left hL]
            split
            · exact ⟨_, rfl⟩
            · exact ⟨.num 0, by simp [evalE, u32Max]⟩
          obtain ⟨v0, hv0⟩ := ev
          simp only [STree.run, hv0]
          exact ⟨_, _, hc, ⟨str, evalE_append ps lv [v0] t _ ht1, hL, rfl⟩, heapDen_append _ hh, by simp [hn]⟩
        · simp [STree.run, evalE, ht1, hL]
      · -- `$parsed_or`
        rename_i sg t f ty hg _ _ _ _
        by_cases hty : ty = (if sg then .i32 else .u32)
        · rw [if_pos hty] at hs
          simp only [Option.some.injEq] at hs; subst hs
          rcases hvs with _ | ⟨hw1, hrest⟩
          rcases hrest with _ | ⟨hw2, hnil⟩
          rcases hnil with _ | _
          rename_i r w
          obtain ⟨str, ht1, hL, hr1⟩ := hw1
          obtain ⟨hf1, hf2⟩ := hw2
          have hc := ParseHelper.parsedOr_call hr hg r w h
          unfold Sim
          cases hp : TextParse.parse sg (utf16 str) with
          | some m =>
            have hv : evalE ps lv (.parseOr sg t f) = some (.num m) := by simp [evalE, ht1, hL, hp]
            have hr' : r = .num m := by rw [hr1]; simp [ParseHelper.jsParse, hp]
            subst hr'
            simp only [STree.run, hv]
            refine ⟨10, _, hc, ⟨by simp [evalE, ← hn], ?_⟩, heapDen_append _ hh, by simp [hn]⟩
            simp only [reduceCtorEq, ↓reduceIte]
            rw [hty]; exact parse_hasTy hp
          | none =>
            have hv : evalE ps lv (.parseOr sg t f) = some w := by simp [evalE, ht1, hL, hp, hf1]
            have hr' : r = .undef := by rw [hr1]; simp [ParseHelper.jsParse, hp]
            subst hr'
            simp only [STree.run, hv]
            exact ⟨10, _, hc, ⟨by simp [evalE, ← hn], by simpa using hf2⟩, heapDen_append _ hh, by simp [hn]⟩
        · rw [if_neg hty] at hs; cases hs
      · split at hs
        · -- an entry guard
          have hgd := ‹guardTy? fn = some _›
          split at hs
          · rename_i htt
            subst htt
            simp only [Option.some.injEq] at hs; subst hs
            rcases hvs with _ | ⟨hw, hnil⟩
            rcases hnil with _ | _
            rename_i w
            have hc := guard_call hr hgd w h
            have hok' : ∀ {t' : Ty}, hasTy w t' → okTy h w t' = true := by
              intro t' ht'
              cases t' with
              | bytes => exact absurd ht' (by cases w <;> simp [hasTy])
              | u32 => exact (okTy_iff _ _ (by decide)).2 ht'
              | u8 => exact (okTy_iff _ _ (by decide)).2 ht'
              | bool => exact (okTy_iff _ _ (by decide)).2 ht'
              | i32 => exact (okTy_iff _ _ (by decide)).2 ht'
              | wide => exact (okTy_iff _ _ (by decide)).2 ht'
              | obj _ => exact absurd ht' (by cases w <;> simp [hasTy])
              | pay _ => exact absurd ht' (by cases w <;> simp [hasTy])
              | u64 => exact (okTy_iff _ _ (by decide)).2 ht'
              | mapToken _ _ => exact absurd ht' (by cases w <;> simp [hasTy])
              | text => exact (okTy_iff _ _ (by decide)).2 ht'
              | cell => exact absurd ht' (by cases w <;> simp [hasTy])
            have hok := hok' hw.2
            simp only [hok, ↓reduceIte] at hc
            exact ⟨30, _, hc, rfl, hh, hn⟩
          · cases hs
        · -- Narrow a checked BigInt only after taking the remainder.
          have hcast := ‹narrow64? fn = some _›
          simp only [Option.some.injEq] at hs; subst hs
          rcases hvs with _ | ⟨hw, hnil⟩
          rcases hnil with _ | _
          obtain ⟨x, rfl, hx, hx0, _⟩ := den_u64 hw
          obtain ⟨_, _, _, _, hm, _⟩ := narrow64?_spec hcast
          refine ⟨30, _, narrow64_call hr hcast hx0 h, ?_, hh, hn⟩
          exact ⟨by simp [evalE, hx, hx0, hm], (show 0 ≤ _ ∧ _ ≤ u32Max from narrow64_bounds hm x)⟩
        · -- any other function is inlined
          rename_i vs _ _ _ _ _ _ _ _ _ _ _
          split at hs
          · rename_i hlen
            simp only [bind, Option.bind] at hs
            cases hb : symList k p path' ⟨paramSlots fn.params vs, sh, n⟩ fn.body with
            | none => simp [hb] at hs
            | some body =>
              simp only [hb] at hs
              have hbody := ih.2.2.2.2 path' _ _ body hb lv (bindParams fn.params ws) h
                ⟨params_den fn.params hvs hlen, hh, hn⟩
              refine graft_sim hs hbody (D := fun c _ => finish c) ?_ ?_ ?_
              · intro a lv' c t' hG hrun hk
                obtain ⟨fl, ls', h'⟩ := c
                cases a with
                | next st' =>
                  simp only [endCall, Option.some.injEq] at hk; subst hk
                  obtain ⟨rfl, -, hh', hn'⟩ := hG
                  exact ⟨0, _, rfl, rfl, hh', hn'⟩
                | ret v sh' n' =>
                  simp only [endCall, Option.some.injEq] at hk; subst hk
                  obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
                  exact ⟨0, _, rfl, hw, hh', hn'⟩
                | brk _ _ => simp [endCall] at hk
                | cont _ _ => simp [endCall] at hk
              · intro a lv' c t' f f' r _ _ _ hc hd _
                exact ⟨f + 1, by rw [callFunction_body hr, hc]; exact hd⟩
              · intro f hc
                exact ⟨f + 1, by rw [callFunction_body hr, hc]; rfl⟩
          · cases hs

theorem rhs_good : ∀ path st e T, symRhs (k + 1) p path st e = some T → ∀ lv ls h, Corr ps base lv st ls h →
    Sim ps lv T (GV ps base) (fun f => evalExpr f p path ls h e) := by
  intro path st e T hs lv ls h hc
  obtain ⟨he, hh, hn⟩ := hc
  simp only [symRhs] at hs
  split at hs
  · rename_i g args
    simp only [bind, Option.bind] at hs
    cases hl : pureList st.env st.heap args with
    | none =>
      simp only [hl] at hs
      cases ha : symArgs (symRhs k p path) st.env st.heap st.n args with
      | none => simp [ha] at hs
      | some A =>
      simp only [ha] at hs
      have hA := args_sim ps base (ih.2.1 path) st.env args st.heap st.n A ha lv ls h ⟨he, hh, hn⟩
      refine graft_sim hs hA (D := fun cw f => callFunction f p path g cw.1 cw.2) ?_ ?_ ?_
      · intro a lv' cw t' hG hrun hk
        obtain ⟨vs, sh', n'⟩ := a
        obtain ⟨ws, h'⟩ := cw
        obtain ⟨hws, hh', hn'⟩ := hG
        exact ih.1 path sh' n' g vs t' hk lv' ws h' hws hh' hn'
      · intro a lv' cw t' f f' r _ _ _ hcw hd hne
        subst hd
        exact ⟨max f f' + 1, by simp [evalExpr.eq_10, evalList_lift hcw ok_ne_fuel (Nat.le_max_left f f'),
          callFunction_lift rfl hne (Nat.le_max_right f f'), bind, Except.bind]⟩
      · intro f hcw
        exact ⟨f + 1, by simp [evalExpr.eq_10, hcw, bind, Except.bind]⟩
    | some vs =>
      simp only [hl] at hs
      obtain ⟨ws, hws, f1, hf1⟩ := pureList_sound he hh p path args vs hl
      have hcall := ih.1 path st.heap st.n g vs T hs lv ws h hws hh hn
      refine sim_post hcall ?_ ?_
      · intro f a lv' b _ hb hG
        refine ⟨max f1 f + 1, b, ?_, hG⟩
        simp [evalExpr.eq_10, evalList_lift hf1 ok_ne_fuel (Nat.le_max_left f1 f),
          callFunction_lift hb ok_ne_fuel (Nat.le_max_right f1 f), bind, Except.bind]
      · intro f hb
        refine ⟨max f1 f + 1, ?_⟩
        simp [evalExpr.eq_10, evalList_lift hf1 ok_ne_fuel (Nat.le_max_left f1 f),
          callFunction_lift hb thrown_ne_fuel (Nat.le_max_right f1 f), bind, Except.bind]
  · rename_i kind fields
    cases hr : pureFields st.env st.heap fields with
    | none =>
      simp only [hr, bind, Option.bind] at hs
      cases ha : symArgs (symRhs k p path) st.env st.heap st.n (fields.map (·.2)) with
      | none => simp [ha] at hs
      | some A =>
      simp only [ha] at hs
      have hA := args_sim ps base (ih.2.1 path) st.env (fields.map (·.2)) st.heap st.n A ha lv ls h ⟨he, hh, hn⟩
      refine graft_sim hs hA
        (D := fun cw _ => .ok (.ref cw.2.length, cw.2 ++ [kind.make ((fields.map (·.1)).zip cw.1)])) ?_ ?_ ?_
      · intro a lv' cw t' hG hrun hk
        obtain ⟨vs, sh', n'⟩ := a
        obtain ⟨ws, h'⟩ := cw
        obtain ⟨hws, hh', hn'⟩ := hG
        simp only [Option.some.injEq] at hk; subst hk
        obtain ⟨hh'', hlen⟩ := alloc_sound hh' kind (fieldsDen_zip (fields.map (·.1)) hws)
        refine ⟨0, _, rfl, ?_, hh'', hn'⟩
        show Value.ref h'.length = Value.ref (base + sh'.objs.length)
        rw [hlen]
      · intro a lv' cw t' f f' r _ _ _ hcw hd hne
        subst hd
        exact ⟨f + 1, by simp [evalExpr.eq_9, evalFields_list, hcw, bind, Except.bind, pure, Except.pure]⟩
      · intro f hcw
        exact ⟨f + 1, by simp [evalExpr.eq_9, evalFields_list, hcw, bind, Except.bind]⟩
    | some r =>
      simp only [hr, Option.some.injEq] at hs; subst hs
      obtain ⟨fs, hfs, f1, hf1⟩ := pureFields_sound he hh p path fields r hr
      obtain ⟨hh', hlen⟩ := alloc_sound hh kind hfs
      refine ⟨f1 + 1, (.ref h.length, h ++ [kind.make fs]), ?_, ?_, hh', hn⟩
      · simp [evalExpr.eq_9, hf1, bind, Except.bind, pure, Except.pure]
      · show Value.ref h.length = Value.ref (base + st.heap.objs.length)
        rw [hlen]
  · rename_i o i
    simp only [bind, Option.bind] at hs
    cases ho : pureE st.env st.heap o with
    | none => simp [ho] at hs
    | some vo =>
      cases vo with
      | bytes j =>
        cases hi : pureE st.env st.heap i with
        | none => simp [ho, hi] at hs
        | some vi =>
          cases hcl : st.heap.cell with
          | some _ => simp only [ho, hi, hcl, Option.isSome_some, ↓reduceIte] at hs; split at hs <;> cases hs
          | none =>
          rcases vi with ⟨s, _ | _ | _⟩ | _ | _ | _ | _ <;> simp [ho, hi, hcl] at hs
          subst hs
          obtain ⟨w0, hw0, f1, hf1⟩ := pureE_sound he hh p path o _ ho
          obtain ⟨harg, a, cs, rfl, hab, hpa, hlen⟩ := hw0
          obtain ⟨wi, hwi, f2, hf2⟩ := pureE_sound he hh p path i _ hi
          obtain ⟨x, rfl, hx, hx0, -⟩ := den_u32 hwi
          have hbo : bytesOf ps j = some cs := by simp [bytesOf, harg, hpa]
          have hha := heapDen_caller hh hcl hab hpa (by intro _ h; cases h)
          unfold Sim
          simp only [STree.run, evalE, hbo, hx]
          cases hc : cs[x.toNat]? with
          | none => trivial
          | some b =>
            by_cases hb : 0 ≤ x ∧ b ≤ 255
            · simp only [if_pos hb, STree.run]
              refine ⟨max f1 f2 + 1, (.num b, h), ?_, ⟨?_, ?_⟩, heapDen_append _ hh, by simp [hn]⟩
              · simp [evalExpr, eval_max hf1, eval_max' hf2, getIndex, hha, hb.1, hc, bind, Except.bind,
                  pure, Except.pure]
              · simp [evalE, ← hn]
              · simp only [hasTy, u32Max]; omega
            · simp only [if_neg hb] <;> trivial
      | _ => simp [ho] at hs
  · rename_i c y n
    simp only [bind, Option.bind] at hs
    cases hcs : pureE st.env st.heap c with
    | none => simp [hcs] at hs
    | some v0 =>
    rcases v0 with ⟨s, _ | _⟩ | _ | _ <;> simp only [hcs] at hs <;> try cases hs
    cases hy : symRhs k p path st y with
    | none => simp [hy] at hs
    | some Y =>
    cases hn' : symRhs k p path st n with
    | none => simp [hy, hn'] at hs
    | some N =>
    simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
    obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he hh p path c _ hcs
    obtain ⟨b, rfl, hb⟩ := den_bool hw
    have step : ∀ F, evalExpr (max fc F + 1) p path ls h (.cond c y n) =
        if b then evalExpr (max fc F) p path ls h y else evalExpr (max fc F) p path ls h n := by
      intro F; cases b <;> simp [evalExpr, eval_max hfc, bind, Except.bind]
    cases b with
    | true =>
      have hY := ih.2.1 path st y Y hy lv ls h ⟨he, hh, hn⟩
      refine sim_congr (by simp [STree.run, hb]) (sim_post hY ?_ ?_)
      · intro f a lv' b' _ hb' hG
        exact ⟨max fc f + 1, b', (by rw [step]; simp only [↓reduceIte]; exact evalExpr_lift hb' ok_ne_fuel (Nat.le_max_right _ _)), hG⟩
      · intro f hb'
        exact ⟨max fc f + 1, (by rw [step]; simp only [↓reduceIte]; exact evalExpr_lift hb' thrown_ne_fuel (Nat.le_max_right _ _))⟩
    | false =>
      have hN := ih.2.1 path st n N hn' lv ls h ⟨he, hh, hn⟩
      refine sim_congr (by simp [STree.run, hb]) (sim_post hN ?_ ?_)
      · intro f a lv' b' _ hb' hG
        exact ⟨max fc f + 1, b', (by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact evalExpr_lift hb' ok_ne_fuel (Nat.le_max_right _ _)), hG⟩
      · intro f hb'
        exact ⟨max fc f + 1, (by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact evalExpr_lift hb' thrown_ne_fuel (Nat.le_max_right _ _))⟩
  · -- `$maps.u32.get(t)`
    rename_i tok
    simp only [bind, Option.bind] at hs
    cases hm : mapRefOf p path st.env st.heap (.mapCall .get (.field (.global "$maps") "u32") [tok]) with
    | none => simp [hm] at hs
    | some si =>
      obtain ⟨s, i⟩ := si
      simp only [hm, pure, Option.some.injEq] at hs; subst hs
      obtain ⟨a, en0, f, hf, hma, hab, hpa, hcell⟩ := mapRefOf_sound he hh p path hm
      exact ⟨f, _, hf, ⟨a, en0, hma, rfl, hab, hpa⟩, hh, hn⟩
  · -- `m.has(key)`
    rename_i m key
    simp only [bind, Option.bind] at hs
    cases hm : mapRefOf p path st.env st.heap m with
    | none => simp [hm] at hs
    | some si =>
    obtain ⟨s, i⟩ := si
    cases hw : logWrites st.heap s i with
    | none => simp [hm, hw] at hs
    | some w =>
    cases hk : pureE st.env st.heap key with
    | none => simp [hm, hw, hk] at hs
    | some kv =>
    cases kv with
    | scalar kx t =>
      cases t <;> simp only [hm, hw, hk, reduceCtorEq] at hs
      simp only [pure, Option.some.injEq] at hs; subst hs
      obtain ⟨a, en0, f1, hf1, hma, hab, hpa, hcell⟩ := mapRefOf_sound he hh p path hm
      obtain ⟨en, ha, hcur, -⟩ := cur_map hh hcell hw hma hab hpa
      obtain ⟨wk, ⟨hke, -⟩, f2, hf2⟩ := pureE_sound he hh p path key _ hk
      have e1 := evalExpr_lift hf1 ok_ne_fuel (show f1 ≤ max f1 f2 + 2 by omega)
      have e2 := evalExpr_lift hf2 ok_ne_fuel (show f2 ≤ max f1 f2 + 1 by omega)
      refine ⟨max f1 f2 + 3, (.bool (en.lookup wk).isSome, h), ?_, ⟨by simp [evalE, ha, hke], by simp [hasTy]⟩,
        hh, hn⟩
      simp [evalExpr.eq_27, evalList.eq_3, evalList.eq_2, e1, e2, mapCall, hcur, bind, Except.bind, pure,
        Except.pure]
    | _ => simp [hm, hw, hk] at hs
  · -- `m.size`
    rename_i m
    split at hs
    · rename_i s i hm
      simp only [bind, Option.bind] at hs
      cases hw : logWrites st.heap s i with
      | none => simp [hw] at hs
      | some w =>
      simp only [hw, pure, Option.some.injEq] at hs; subst hs
      obtain ⟨a, en0, f1, hf1, hma, hab, hpa, hcell⟩ := mapRefOf_sound he hh p path hm
      obtain ⟨en, ha, hcur, -⟩ := cur_map hh hcell hw hma hab hpa
      unfold Sim
      simp only [STree.run, evalE, ha, bind, Option.bind]
      by_cases hle : (en.length : Int) ≤ u32Max
      · simp only [hle, ↓reduceIte]
        refine ⟨f1 + 1, (.num en.length, h), ?_, ⟨by simp [evalE, ← hn], by simp [hasTy]; exact hle⟩,
          heapDen_append _ hh, by simp [hn]⟩
        simp [evalExpr.eq_7, hf1, getField, hcur, bind, Except.bind, pure, Except.pure]
      · simp only [hle, ↓reduceIte]
    · simp only [bind, Option.bind] at hs
      cases hv : pureE st.env st.heap (.field m "size") with
      | none => simp [hv] at hs
      | some v =>
        simp only [hv, pure, Option.some.injEq] at hs; subst hs
        obtain ⟨w, hw, f, hf⟩ := pureE_sound he hh p path _ v hv
        exact ⟨f, _, hf, hw, hh, hn⟩
  · simp only [bind, Option.bind] at hs
    split at hs
    · cases hs
    · rename_i v hv
      simp only [pure, Option.some.injEq] at hs; subst hs
      obtain ⟨w, hw, f, hf⟩ := pureE_sound he hh p path _ v hv
      exact ⟨f, _, hf, hw, hh, hn⟩

theorem decl_good : ∀ path c st bs T, symDecl (k + 1) p path c st bs = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GD ps base) (fun f => execDecl f p path c ls h bs) := by
  intro path c st bs T hs lv ls h hc
  cases bs with
  | nil =>
    simp only [symDecl, Option.some.injEq] at hs; subst hs
    exact ⟨1, (ls, h), by simp [execDecl], hc⟩
  | cons b rest =>
    obtain ⟨x, init⟩ := b
    simp only [symDecl] at hs
    split at hs
    · cases hs
    rename_i hany
    have hany' : ls.any (·.name == x) = false := by rw [← any_den hc.1 x]; simpa using hany
    cases init with
    | none =>
      have := ih.2.2.1 path c _ rest T hs lv (ls ++ [⟨x, c, .undef⟩]) h
        ⟨envDen_snoc hc.1 x c (v := .undef) rfl, hc.2.1, hc.2.2⟩
      refine sim_post this ?_ ?_
      · intro f a lv' b _ hb hG
        exact ⟨f + 1, b, by simp [execDecl.eq_3, hany', hb, bind, Except.bind, pure, Except.pure], hG⟩
      · intro f hb
        exact ⟨f + 1, by simp [execDecl.eq_3, hany', hb, bind, Except.bind, pure, Except.pure]⟩
    | some e =>
      simp only [bind, Option.bind] at hs
      cases ht : symRhs k p path st e with
      | none => simp [ht] at hs
      | some t =>
        simp only [ht] at hs
        have h1 := ih.2.1 path st e t ht lv ls h hc
        refine graft_sim hs h1 (D := fun cv f => execDecl f p path c (ls ++ [⟨x, c, cv.1⟩]) cv.2 rest) ?_ ?_ ?_
        · intro a lv' cv t' hG hrun hk
          obtain ⟨v, sh', n'⟩ := a
          obtain ⟨w, h'⟩ := cv
          obtain ⟨hw, hh', hn'⟩ := hG
          exact ih.2.2.1 path c _ rest t' hk lv' _ h'
            ⟨envDen_snoc (envDen_ext (run_ext ps t lv lv' _ hrun) hc.1) x c hw, hh', hn'⟩
        · intro a lv' cv t' f f' r _ _ _ hcv hd hr
          refine ⟨max f f' + 1, ?_⟩
          simp [execDecl.eq_3, hany', evalExpr_lift hcv ok_ne_fuel (Nat.le_max_left f f'),
            execDecl_lift hd hr (Nat.le_max_right f f'), bind, Except.bind]
        · intro f hcv
          exact ⟨f + 1, by simp [execDecl.eq_3, hany', hcv, bind, Except.bind]⟩

theorem stmt_good : ∀ path st s T, symStmt (k + 1) p path st s = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h s) := by
  intro path st s T hs lv ls h hc
  obtain ⟨he, hh, hn⟩ := hc
  cases s with
  | decl c bs =>
    simp only [symStmt] at hs
    refine sim_post (ih.2.2.1 path c st bs T hs lv ls h ⟨he, hh, hn⟩) ?_ ?_
    · intro f a lv' b _ hb hG
      cases a with
      | next st' => exact ⟨f + 1, (.next, b), by simp [execStmt.eq_2, hb, bind, Except.bind, pure, Except.pure], rfl, hG⟩
      | ret _ _ _ | brk _ _ | cont _ _ => exact hG.elim
    · intro f hb
      exact ⟨f + 1, by simp [execStmt.eq_2, hb, bind, Except.bind]⟩
  | assign target op e =>
    cases target with
    | var x =>
      cases op with
      | sub => simp [symStmt] at hs
      | set =>
        simp only [symStmt] at hs
        simp only [bind, Option.bind] at hs
        cases hx : lookupS st.env x with
        | none => simp [hx] at hs
        | some v0 =>
          obtain ⟨old, hold, -⟩ := lookupS_sound he hx
          simp only [hx] at hs
          cases ht : symRhs k p path st e with
          | none => simp [ht] at hs
          | some t =>
            simp only [ht] at hs
            refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
              (D := fun cv _ => do let ls' ← store ls x cv.1; pure (.next, ls', cv.2)) ?_ ?_ ?_
            · intro a lv' cv t' hG hrun hk
              obtain ⟨v, sh', n'⟩ := a
              obtain ⟨w, h'⟩ := cv
              obtain ⟨hw, hh', hn'⟩ := hG
              cases hst : storeS st.env x v with
              | none => simp [hst] at hk
              | some env' =>
                simp only [hst, pure, Option.some.injEq] at hk; subst hk
                simp only
                obtain ⟨ls', h1, h2⟩ := storeS_sound (envDen_ext (run_ext ps t lv lv' _ hrun) he) hw hst
                exact ⟨0, (.next, ls', h'), by simp [h1, bind, Except.bind, pure, Except.pure], rfl, h2, hh', hn'⟩
            · intro a lv' cv t' f f' r _ _ _ hcv hd hr
              refine ⟨f + 1, ?_⟩
              rw [← hd]
              simp [execStmt.eq_3, hold, hcv, combine, bind, Except.bind, pure, Except.pure]
            · intro f hcv
              exact ⟨f + 1, by simp [execStmt.eq_3, hold, hcv, bind, Except.bind]⟩
      | add =>
        simp only [symStmt, bind, Option.bind] at hs
        cases hx : lookupS st.env x with
        | none => simp [hx] at hs
        | some v0 =>
          rcases v0 with ⟨a, _ | _ | _⟩ | _ | _ | _ | _ <;> simp only [hx] at hs <;> try cases hs
          cases hv : pureE st.env st.heap e with
          | none => simp [hv] at hs
          | some v1 =>
            rcases v1 with ⟨b, _ | _ | _⟩ | _ | _ | _ | _ <;> simp only [hv] at hs <;> try cases hs
            cases hst : storeS st.env x (.scalar (.local st.n) .u32) with
            | none => simp [hst] at hs
            | some env' =>
              simp only [hst, pure, Option.some.injEq] at hs; subst hs
              obtain ⟨old, hold, hwo⟩ := lookupS_sound he hx
              obtain ⟨xv, rfl, hxe, hx0, hx1⟩ := den_u32 hwo
              obtain ⟨wb, hwb, f1, hf1⟩ := pureE_sound he hh p path e _ hv
              obtain ⟨yv, rfl, hye, hy0, hy1⟩ := den_u32 hwb
              unfold Sim
              simp only [STree.run, evalE, hxe, hye]
              by_cases hr : 0 ≤ xv ∧ 0 ≤ yv ∧ xv + yv ≤ u32Max
              · simp only [if_pos hr, STree.run]
                have hden : SVal.Den ps base (lv ++ [.num (xv + yv)]) (.scalar (.local st.n) .u32)
                    (.num (xv + yv)) := ⟨by simp [evalE, ← hn], by simp only [hasTy]; omega⟩
                obtain ⟨ls', h1, h2⟩ := storeS_sound (envDen_append _ he) hden hst
                refine ⟨f1 + 1, (.next, ls', h), ?_, rfl, h2, heapDen_append _ hh, by simp [hn]⟩
                have hex : exact (xv + yv) = .ok (.num (xv + yv)) := by
                  unfold exact; rw [if_pos]; unfold exactLimit; unfold u32Max at hr; omega
                simp [execStmt.eq_3, hold, hf1, combine, binary, hex, h1, bind, Except.bind, pure, Except.pure]
              · simp only [if_neg hr] <;> trivial
    | field o key =>
      cases op <;> simp only [symStmt] at hs <;> try cases hs
      unfold fieldAssign at hs
      cases ho : pureE st.env st.heap o with
      | none => simp [ho] at hs
      | some v0 =>
        cases v0 with
        | scalar _ _ | undef | bytes _ | havoc | null | str _ | pobj _ _ | ppay _ _ | parsed _ _ | ptoken _ _ _ | pmap _ _ => simp [ho] at hs
        | pcell i =>
          simp only [ho] at hs
          obtain ⟨w0, hw0, f1, hf1⟩ := pureE_sound he hh p path o _ ho
          unfold cellWrite at hs
          cases htS : textOf (pureE st.env st.heap e) with
          | none => simp [htS] at hs
          | some tS =>
          simp only [htS, bind, Option.bind] at hs
          split at hs
          · rename_i hk
            obtain ⟨rfl, hci⟩ := hk
            simp only [pure, Option.some.injEq] at hs; subst hs
            have hte : ∃ t f2, evalExpr f2 p path ls h e = .ok (.str t, h) ∧ evalE ps lv tS = some (.str t) := by
              unfold textOf at htS
              split at htS
              · rename_i t' hv
                cases htS
                obtain ⟨w, ⟨hwe, hwt⟩, f2, hf2⟩ := pureE_sound he hh p path e _ hv
                cases w <;> simp only [hasTy] at hwt
                exact ⟨_, f2, hf2, hwe⟩
              · rename_i s' hv
                cases htS
                obtain ⟨w, hw, f2, hf2⟩ := pureE_sound he hh p path e _ hv
                simp only [SVal.Den] at hw; subst hw
                exact ⟨s', f2, hf2, by simp [evalE]⟩
              · cases htS
            obtain ⟨t, f2, hf2, het⟩ := hte
            obtain ⟨h', h1, h2⟩ := cell_write hh hw0 hci het
            refine ⟨max f1 f2 + 1, (.next, ls, h'), ?_, rfl, he, h2, hn⟩
            simp [execStmt.eq_4, eval_max hf1, eval_max' hf2, combine, h1, bind, Except.bind, pure, Except.pure]
          · cases hs
        | ref a =>
        cases hr : st.heap.objs[a]? with
        | none => simp [ho, hr] at hs
        | some r =>
          cases hv : pureE st.env st.heap e with
          | none => simp [ho, hr, hv] at hs
          | some v =>
            simp only [ho, hr, hv, pure, Option.some.injEq, bind, Option.bind] at hs
            split at hs
            · rename_i writable
              simp only [Option.some.injEq] at hs; subst hs
              obtain ⟨w0, hw0, f1, hf1⟩ := pureE_sound he hh p path o _ ho
              obtain ⟨w, hw, f2, hf2⟩ := pureE_sound he hh p path e v hv
              simp only [SVal.Den] at hw0; subst hw0
              obtain ⟨h', h1, h2⟩ := setField_sound hh hr key hw writable
              refine ⟨max f1 f2 + 1, (.next, ls, h'), ?_, rfl, he, h2, hn⟩
              simp [execStmt.eq_4, eval_max hf1, eval_max' hf2, combine, h1, bind, Except.bind, pure, Except.pure]
            · cases hs
  | eval e =>
    simp only [symStmt, bind, Option.bind] at hs
    cases ht : symRhs k p path st e with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
        (D := fun cv _ => .ok (.next, ls, cv.2)) ?_ ?_ ?_
      · intro a lv' cv t' hG hrun hk
        obtain ⟨v, sh', n'⟩ := a
        simp only [Option.some.injEq] at hk; subst hk
        obtain ⟨hw, hh', hn'⟩ := hG
        exact ⟨0, _, rfl, rfl, envDen_ext (run_ext ps t lv lv' _ hrun) he, hh', hn'⟩
      · intro a lv' cv t' f f' r _ _ _ hcv hd hr
        exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_5, hcv, bind, Except.bind, pure, Except.pure]⟩
      · intro f hcv
        exact ⟨f + 1, by simp [execStmt.eq_5, hcv, bind, Except.bind]⟩
  | block body =>
    simp only [symStmt, bind, Option.bind] at hs
    cases ht : symList k p path st body with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.2.2.2 path st body t ht lv ls h ⟨he, hh, hn⟩)
        (D := fun c _ => .ok (c.1, c.2.1.take ls.length, c.2.2)) ?_ ?_ ?_
      · intro a lv' c t' hG hrun hk
        obtain ⟨fl, inner, h'⟩ := c
        cases a with
        | next st' =>
          simp only [closeScope, Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, he', hh', hn'⟩ := hG
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
        | ret v sh' n' =>
          simp only [closeScope, Option.some.injEq] at hk; subst hk
          obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, w, rfl, hw, hh', hn'⟩
        | brk l st' =>
          simp only [closeScope, Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, he', hh', hn'⟩ := hG
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
        | cont l st' =>
          simp only [closeScope, Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, he', hh', hn'⟩ := hG
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
      · intro a lv' c t' f f' r _ _ _ hcv hd hr
        exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_6, hcv, bind, Except.bind, pure, Except.pure]⟩
      · intro f hcv
        exact ⟨f + 1, by simp [execStmt.eq_6, hcv, bind, Except.bind]⟩
  | branch c yes no =>
    simp only [symStmt] at hs
    cases hig : indexGuard? c with
    | some vb =>
      obtain ⟨v, b⟩ := vb
      have hc := indexGuard?_spec hig; subst hc
      simp only [hig, bind, Option.bind] at hs
      cases hv : lookupS st.env v with
      | none => simp [hv] at hs
      | some sv =>
      rcases sv with ⟨s, _ | _ | _⟩ | _ | _ | _ | _ <;> simp only [hv] at hs <;> try cases hs
      split at hs
      · rename_i hcond
        obtain ⟨hy, hno, hb0, hb1⟩ := hcond
        simp only [pure, Option.some.injEq] at hs; subst hs
        exact index_guard_sim ps base ⟨he, hh, hn⟩ hv hy hno hb0 hb1
      · cases hs
    | none =>
    cases hbt : bigintTest? c with
    | some v =>
      have hc := bigintTest?_spec hbt; subst hc
      simp only [hig, hbt, bind, Option.bind] at hs
      cases hv : lookupS st.env v with
      | none => simp [hv] at hs
      | some sv =>
      obtain ⟨w, hl, hden⟩ := lookupS_sound he hv
      rcases sv with ⟨s, t⟩ | _ | _ | _ | _ <;> simp only [hv] at hs <;> try cases hs
      by_cases htu : t = .u64
      · simp [htu] at hs
      simp only [htu, ↓reduceIte] at hs
      have hx : typeName w ≠ "bigint" := hasTy_not_bigint hden.2 htu
      cases no with
      | none =>
        simp only [Option.some.injEq] at hs; subst hs
        refine ⟨max 3 0 + 1, (.next, ls, h), ?_, rfl, he, hh, hn⟩
        show execStmt _ _ _ _ _ _ = _
        rw [bigint_exec hl hx yes none 0]
      | some no' =>
        have hN := ih.2.2.2.1 path st no' T hs lv ls h ⟨he, hh, hn⟩
        refine sim_post hN ?_ ?_
        · intro f a lv' b' _ hb' hG
          exact ⟨max 3 f + 1, b', by rw [bigint_exec hl hx yes (some no') f]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
        · intro f hb'
          exact ⟨max 3 f + 1, by rw [bigint_exec hl hx yes (some no') f]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
    | none =>
    simp only [hig, hbt] at hs
    cases htt : tagTest? c with
    | some qn =>
      obtain ⟨q, name⟩ := qn
      have hc := tagTest?_spec htt; subst hc
      simp only [htt, bind, Option.bind] at hs
      cases hv : lookupS st.env q with
      | none => simp [hv] at hs
      | some sv =>
      cases sv <;> simp only [hv] at hs <;> try cases hs
      rename_i i vars
      cases hcl : st.heap.cell with
      | some _ => simp [hcl] at hs
      | none =>
      simp only [hcl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs
      cases hy : symStmt k p path ⟨refineS st.env q (tagYes i vars name), st.heap, st.n⟩ yes with
      | none => simp [hy] at hs
      | some Y =>
      have IH := fun st' s T (hT : symStmt k p path st' s = some T) => ih.2.2.2.1 path st' s T hT
      cases no with
      | none =>
        simp only [hy, pure, Option.some.injEq] at hs; subst hs
        exact tag_sim ps base ⟨he, hh, hn⟩ hv hcl IH hy rfl
      | some no' =>
        cases hn' : symStmt k p path ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩ no' with
        | none => simp [hy, hn'] at hs
        | some N =>
          simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
          exact tag_sim ps base ⟨he, hh, hn⟩ hv hcl IH hy hn'
    | none =>
    simp only [htt, bind, Option.bind] at hs
    split at hs
    · rename_i hgp
      simp only [Option.some.injEq] at hs; subst hs
      exact guard_pass_sim ps base ⟨he, hh, hn⟩ hgp
    cases hcs : pureE st.env st.heap c with
    | none => simp [hcs] at hs
    | some v0 =>
    rcases v0 with ⟨s, _ | _⟩ | _ | _ <;> simp only [hcs] at hs <;> try cases hs
    · cases hl : litBool s with
      | some lb =>
        obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he hh p path c _ hcs
        obtain ⟨b, rfl, hb⟩ := den_bool hw
        have hb2 := litBool_eval hl hb
        simp only [Value.bool.injEq] at hb2; replace hb2 := hb2.symm; subst hb2
        have step := branch_step (yes := yes) (no := no) hfc
        simp only [hl] at hs
        cases lb with
        | true =>
          have hY := ih.2.2.2.1 path st yes T hs lv ls h ⟨he, hh, hn⟩
          refine sim_post hY ?_ ?_
          · intro f a lv' b' _ hb' hG
            exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
          · intro f hb'
            exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
        | false =>
          cases no with
          | none =>
            simp only [Option.some.injEq] at hs; subst hs
            exact ⟨max fc 0 + 1, (.next, ls, h), by show execStmt _ _ _ _ _ _ = _; rw [step]; rfl, rfl, he, hh, hn⟩
          | some no' =>
            have hN := ih.2.2.2.1 path st no' T hs lv ls h ⟨he, hh, hn⟩
            refine sim_post hN ?_ ?_
            · intro f a lv' b' _ hb' hG
              exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
            · intro f hb'
              exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
      | none =>
      simp only [hl] at hs
      cases hy : symStmt k p path st yes with
      | none => simp [hy] at hs
      | some Y =>
        obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he hh p path c _ hcs
        obtain ⟨b, rfl, hb⟩ := den_bool hw
        have step := branch_step (yes := yes) (no := no) hfc
        cases b with
        | true =>
          have hY := ih.2.2.2.1 path st yes Y hy lv ls h ⟨he, hh, hn⟩
          cases no with
          | none =>
            simp only [hy, pure, Option.some.injEq] at hs; subst hs
            refine sim_congr (by simp [STree.run, hb]) (sim_post hY ?_ ?_)
            · intro f a lv' b' _ hb' hG
              exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
            · intro f hb'
              exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
          | some no' =>
            cases hn' : symStmt k p path st no' with
            | none => simp [hy, hn'] at hs
            | some N =>
              simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
              refine sim_congr (by simp [STree.run, hb]) (sim_post hY ?_ ?_)
              · intro f a lv' b' _ hb' hG
                exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
              · intro f hb'
                exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
        | false =>
          cases no with
          | none =>
            simp only [hy, pure, Option.some.injEq] at hs; subst hs
            refine sim_congr (T := .leaf (Out.next st)) (by simp [STree.run, hb]) ?_
            exact ⟨max fc 0 + 1, (.next, ls, h), by show execStmt _ _ _ _ _ _ = _; rw [step]; rfl, rfl, he, hh, hn⟩
          | some no' =>
            cases hn' : symStmt k p path st no' with
            | none => simp [hy, hn'] at hs
            | some N =>
              simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
              have hN := ih.2.2.2.1 path st no' N hn' lv ls h ⟨he, hh, hn⟩
              refine sim_congr (by simp [STree.run, hb]) (sim_post hN ?_ ?_)
              · intro f a lv' b' _ hb' hG
                exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
              · intro f hb'
                exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
  | ret value =>
    cases value with
    | none =>
      simp only [symStmt, Option.some.injEq] at hs; subst hs
      exact ⟨1, (.ret .undef, ls, h), by simp [execStmt.eq_12, pure, Except.pure], .undef, rfl, rfl, hh, hn⟩
    | some e =>
      simp only [symStmt, bind, Option.bind] at hs
      cases ht : symRhs k p path st e with
      | none => simp [ht] at hs
      | some t =>
        simp only [ht] at hs
        refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
          (D := fun cv _ => .ok (.ret cv.1, ls, cv.2)) ?_ ?_ ?_
        · intro a lv' cv t' hG hrun hk
          obtain ⟨v, sh', n'⟩ := a
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, _, rfl, hw, hh', hn'⟩
        · intro a lv' cv t' f f' r _ _ _ hcv hd hr
          exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_13, hcv, bind, Except.bind, pure, Except.pure]⟩
        · intro f hcv
          exact ⟨f + 1, by simp [execStmt.eq_13, hcv, bind, Except.bind]⟩
  | throw e =>
    simp only [symStmt] at hs
    split at hs
    · rename_i hthrow
      simp only [Option.some.injEq] at hs; subst hs
      exact ⟨10, throw_exec hthrow ls h⟩
    · cases hs
  | brk l =>
    simp only [symStmt, Option.some.injEq] at hs; subst hs
    exact ⟨1, (.brk l, ls, h), by simp [execStmt.eq_10, pure, Except.pure], rfl, he, hh, hn⟩
  | cont l =>
    simp only [symStmt, Option.some.injEq] at hs; subst hs
    exact ⟨1, (.cont l, ls, h), by simp [execStmt.eq_11, pure, Except.pure], rfl, he, hh, hn⟩
  | labeled l body =>
    simp only [symStmt, bind, Option.bind] at hs
    cases ht : symStmt k p path st body with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.2.2.1 path st body t ht lv ls h ⟨he, hh, hn⟩)
        (D := fun c _ => .ok (labelFlow l c)) ?_ ?_ ?_
      · intro a lv' c t' hG hrun hk
        obtain ⟨fl, inner, h'⟩ := c
        simp only [Option.some.injEq] at hk; subst hk
        refine ⟨0, _, rfl, ?_⟩
        cases a with
        | brk lo st' =>
          obtain ⟨rfl, hc'⟩ := hG
          cases lo with
          | none => exact ⟨rfl, hc'⟩
          | some l' =>
            by_cases e : l' = l
            · subst e; simp only [endLabel, labelFlow, if_true, GO]; exact ⟨trivial, hc'⟩
            · simp only [endLabel, labelFlow, e, if_false, GO]; exact ⟨trivial, hc'⟩
        | next st' => obtain ⟨rfl, hc'⟩ := hG; exact ⟨rfl, hc'⟩
        | cont lo st' => obtain ⟨rfl, hc'⟩ := hG; exact ⟨rfl, hc'⟩
        | ret v sh' n' => obtain ⟨w, rfl, hw⟩ := hG; exact ⟨w, rfl, hw⟩
      · intro a lv' c t' f f' r _ _ _ hcv hd hr
        exact ⟨f + 1, by rw [← hd, exec_labeled, hcv]; rfl⟩
      · intro f hcv
        exact ⟨f + 1, by rw [exec_labeled, hcv]; rfl⟩
  | switch subject clauses =>
    simp only [symStmt, bind, Option.bind] at hs
    cases hsub : pureE st.env st.heap subject with
    | none => simp [hsub] at hs
    | some v0 =>
    rcases v0 with ⟨s, _ | _ | _⟩ | _ | _ | _ | _ <;> simp only [hsub] at hs <;> try cases hs
    revert hs
    cases ht : switchChain (fun j => symList k p path st (List.flatMap (fun x => x.snd) (List.drop j clauses))) s
        (match List.findIdx? (fun x => x.fst.isNone) clauses with
        | some j => symList k p path st (List.flatMap (fun x => x.snd) (List.drop j clauses))
        | none => some (STree.leaf (Out.next st))) 0 clauses with
    | none => intro hs; simp at hs
    | some t =>
    intro hs
    simp only at hs
    obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he hh p path subject _ hsub
    obtain ⟨x, rfl, hx, -, -⟩ := den_u32 hw
    have hdflt : ∀ t, (match List.findIdx? (fun x => x.fst.isNone) clauses with
        | some j => symList k p path st (List.flatMap (fun x => x.snd) (List.drop j clauses))
        | none => some (STree.leaf (Out.next st))) = some t →
        Sim ps lv t (GO ps base) (fun f => execList f p path ls h (selectFrom clauses (.num x) 0 [])) := by
      intro t hd
      simp only [selectFrom]
      split at hd
      · exact ih.2.2.2.2 path st _ t hd lv ls h ⟨he, hh, hn⟩
      · simp only [Option.some.injEq] at hd; subst hd
        exact ⟨1, (.next, ls, h), by simp [execList], rfl, he, hh, hn⟩
    have hchain := chain_sim (ps := ps) (base := base) (p := p) (path := path) (ls := ls) (h := h) clauses hx
      (fun i t hr => ih.2.2.2.2 path st _ t hr lv ls h ⟨he, hh, hn⟩) hdflt clauses 0 t ht
    rw [← switchFrom_eq] at hchain
    refine graft_sim hs hchain
      (D := fun c _ => match c.1 with
        | .brk none => .ok (.next, c.2.1.take ls.length, c.2.2)
        | _ => .ok (c.1, c.2.1.take ls.length, c.2.2)) ?_ ?_ ?_
    · intro a lv' c t' hG hrun hk
      obtain ⟨fl, inner, h'⟩ := c
      cases a with
      | next st' =>
        simp only [closeScope, endSwitch, Option.some.injEq] at hk; subst hk
        obtain ⟨rfl, he', hh', hn'⟩ := hG
        refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
        show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
        rw [L2.length he]; exact L2.take he' _
      | ret v sh' n' =>
        simp only [closeScope, endSwitch, Option.some.injEq] at hk; subst hk
        obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
        exact ⟨0, _, rfl, w, rfl, hw, hh', hn'⟩
      | brk l st' =>
        obtain ⟨rfl, he', hh', hn'⟩ := hG
        cases l with
        | none =>
          simp only [closeScope, endSwitch, Option.some.injEq] at hk; subst hk
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
        | some l =>
          simp only [closeScope, endSwitch, Option.some.injEq] at hk; subst hk
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
      | cont l st' =>
        obtain ⟨rfl, he', hh', hn'⟩ := hG
        simp only [closeScope, endSwitch, Option.some.injEq] at hk; subst hk
        refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
        show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
        rw [L2.length he]; exact L2.take he' _
    · intro a lv' c t' f f' r _ _ _ hcv hd hr
      refine ⟨max fc f + 1, ?_⟩
      rw [← hd]
      obtain ⟨fl, inner, h'⟩ := c
      simp only [execStmt.eq_9, eval_max hfc, execList_lift hcv ok_ne_fuel (Nat.le_max_right fc f), bind,
        Except.bind, pure, Except.pure]
      rfl
    · intro f hcv
      exact ⟨max fc f + 1, by simp [execStmt.eq_9, eval_max hfc,
        execList_lift hcv thrown_ne_fuel (Nat.le_max_right fc f), bind, Except.bind]⟩
  | loop label c body =>
    simp only [symStmt] at hs
    suffices key : ∀ as pin T, symLoop (fun st' => symStmt k p path st' body) st label c as pin = some T →
        Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h (.loop label c body)) by
      rcases Option.or_eq_some_iff.mp hs with h1 | ⟨_, h1⟩
      · exact key _ _ _ h1
      · exact key _ _ _ h1
    intro as pin T hs
    simp only [symLoop] at hs
    generalize hg : generalizeEnv as pin st.n st.env = g at hs
    obtain ⟨genv, init⟩ := g
    simp only [bind, Option.bind] at hs
    cases hcs : pureE genv st.heap c with
    | none => simp [hcs] at hs
    | some v0 =>
    have hv0 : ∃ cs, v0 = .scalar cs .bool := by
      rcases v0 with ⟨cs, t⟩ | _ | _ | _ | _ <;> (try cases t) <;> simp_all
    obtain ⟨cs, rfl⟩ := hv0
    simp only [hcs] at hs
    cases hb : symStmt k p path ⟨genv, st.heap, st.n + init.length⟩ body with
    | none => simp [hb] at hs
    | some B =>
    have hgen := gen_sound (ps := ps) (base := base) as pin st.env ls st.n he
    rw [hg] at hgen
    obtain ⟨hok, vs0, hvs0, hX0⟩ := hgen
    have hcount : stateCount pin genv = init.length := by
      have := gen_count as pin st.n st.env; rw [hg] at this; exact this
    have idx : ∀ vs : List Value, ∀ i (hi : i < vs.length), (lv ++ vs)[st.n + i]? = some vs[i] := by
      intro vs i hi; rw [← hn]; simp [List.getElem?_append_right, hi]
    cases hfr : firstRet B with
    | none =>
      cases hbt : finishLoop pin label ⟨genv, st.heap, st.n + init.length⟩ B with
      | none => simp [hb, hfr, hbt] at hs
      | some BT =>
      simp only [hb, hfr, hbt, pure, Option.some.injEq] at hs; subst hs
      have main : ∀ K vs ls1 h1, vs.length = init.length → EnvDen ps base (lv ++ vs) genv ls1 →
          FixedDen ps base pin lv genv ls1 → HeapDen ps base lv st.heap h1 →
          match iterate (fun vs => evalT ps (lv ++ vs)
              (.branch (.atom cs) BT (.exit (loopVars st.n init.length)))) .exit K vs with
          | .exit vs' => ∃ f ls' h', execStmt f p path ls1 h1 (.loop label c body) = .ok (.next, ls', h') ∧
              Corr ps base (lv ++ vs') ⟨genv, st.heap, st.n + init.length⟩ ls' h'
          | .panic => ∃ f, execStmt f p path ls1 h1 (.loop label c body) = .error .thrown
          | _ => True := by
        intro K
        induction K with
        | zero => intros; simp only [iterate]
        | succ K ihK =>
          intro vs ls1 h1 hlen he1 hf1 hh1
          have hh1' : HeapDen ps base (lv ++ vs) st.heap h1 := heapDen_ext ⟨vs, rfl⟩ hh1
          obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he1 hh1' p path c _ hcs
          obtain ⟨bv, rfl, hbv⟩ := den_bool hw
          have hcorr : Corr ps base (lv ++ vs) ⟨genv, st.heap, st.n + init.length⟩ ls1 h1 :=
            ⟨he1, hh1', by simp [hn, hlen]⟩
          cases bv with
          | false =>
            have hx : evalAll ps (lv ++ vs) (loopVars st.n init.length) = some vs := by
              rw [← hn, ← hlen]; exact loopVars_eval
            simp only [iterate]
            rw [show evalT ps (lv ++ vs) (.branch (.atom cs) BT (.exit (loopVars st.n init.length))) = .exit vs by
              simp [evalT, Cond.expr, hbv, hx]]
            exact ⟨fc + 1, ls1, h1, loop_false hfc, hcorr⟩
          | true =>
            have hB := ih.2.2.2.1 path _ body B hb (lv ++ vs) ls1 h1 hcorr
            have hF := finishWith_run ps (loopLeaf pin label ⟨genv, st.heap, st.n + init.length⟩) B BT hbt (lv ++ vs)
            simp only [iterate]
            rw [show evalT ps (lv ++ vs) (.branch (.atom cs) BT (.exit (loopVars st.n init.length))) =
              evalT ps (lv ++ vs) BT by simp [evalT, Cond.expr, hbv]]
            unfold Sim at hB
            revert hB hF
            cases hrun : B.run ps (lv ++ vs) with
            | stuck => intro _ hF; rw [hF]; trivial
            | panic => intro ⟨f, hf⟩ hF; rw [hF]; exact loop_throw hfc hf
            | ok o lv' =>
              intro ⟨fb, res, hres, hG⟩ ⟨t, hL, hE⟩
              rw [hE]
              have ext : ∃ more, lv' = lv ++ more := by
                obtain ⟨more, rfl⟩ := run_ext ps B _ _ _ hrun; exact ⟨vs ++ more, by simp⟩
              obtain ⟨fl, ls', h'⟩ := res
              have again : ∀ (st' : St) es, loopVals pin genv st'.env = some es → st'.heap = st.heap →
                  Corr ps base lv' st' ls' h' →
                  ∃ vs2, evalAll ps lv' es = some vs2 ∧ vs2.length = init.length ∧
                    EnvDen ps base (lv ++ vs2) genv ls' ∧ FixedDen ps base pin lv genv ls' ∧
                    HeapDen ps base lv st.heap h' := by
                intro st' es hl hheap ⟨he', hh', _⟩
                obtain ⟨vs2, hvs2, hX⟩ := loopVals_sound ext genv st'.env ls1 ls' st.n es hl hok hf1 he'
                have hl2 : vs2.length = init.length := by
                  rw [evalAll_length hvs2, loopVals_count hl, hcount]
                obtain ⟨e1, e2⟩ := hX (lv ++ vs2) ⟨vs2, rfl⟩ (idx vs2)
                exact ⟨vs2, hvs2, hl2, e1, e2, heapDen_fix ext hh (hheap ▸ hh')⟩
              have round : ∀ es, (∃ st', loopVals pin genv st'.env = some es ∧ st'.heap = st.heap ∧
                  Corr ps base lv' st' ls' h') →
                  (fl = .next ∨ fl = .cont none ∨ ∃ x, fl = .cont (some x) ∧ label = some x) →
                  match (match evalT ps lv' (.next es) with
                    | .next vs' => iterate (fun vs => evalT ps (lv ++ vs)
                        (.branch (.atom cs) BT (.exit (loopVars st.n init.length)))) .exit K vs'
                    | .exit vs' => Outcome.exit vs'
                    | .panic => .panic
                    | _ => .stuck) with
                  | .exit vs' => ∃ f ls' h', execStmt f p path ls1 h1 (.loop label c body) = .ok (.next, ls', h') ∧
                      Corr ps base (lv ++ vs') ⟨genv, st.heap, st.n + init.length⟩ ls' h'
                  | .panic => ∃ f, execStmt f p path ls1 h1 (.loop label c body) = .error .thrown
                  | _ => True := by
                intro es ⟨st', hl, hheap, hc'⟩ hfl
                obtain ⟨vs2, hvs2, hl2, e1, e2, e3⟩ := again st' es hl hheap hc'
                rw [show evalT ps lv' (.next es) = .next vs2 by simp [evalT, hvs2]]
                dsimp only
                have hK := ihK vs2 ls' h' hl2 e1 e2 e3
                revert hK
                generalize iterate _ _ K vs2 = o
                rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
                · intro _; trivial
                · intro ⟨f2, hx⟩; exact loop_again hfc hres hfl hx thrown_ne_fuel
                · intro _; trivial
                · intro _; trivial
                · intro ⟨f2, ls'', h'', hx, hcr⟩
                  obtain ⟨F, hF⟩ := loop_again hfc hres hfl hx ok_ne_fuel
                  exact ⟨F, ls'', h'', hF, hcr⟩
                · intro _; trivial
                · intro _; trivial
                · intro _; trivial
                · intro _; trivial
                · intro _; trivial
              cases o with
              | ret v sh n' => simp [loopLeaf] at hL
              | next st' =>
                obtain ⟨rfl, hc'⟩ := hG
                simp only [loopLeaf] at hL
                split at hL
                · rename_i hheap
                  cases hl : loopVals pin genv st'.env with
                  | none => simp [hl] at hL
                  | some es =>
                    simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hL
                    subst hL
                    exact round es ⟨st', hl, hheap, hc'⟩ (.inl rfl)
                · cases hL
              | cont l st' =>
                obtain ⟨rfl, hc'⟩ := hG
                simp only [loopLeaf] at hL
                split at hL
                · rename_i hcond
                  obtain ⟨hlab, hheap⟩ := hcond
                  cases hl : loopVals pin genv st'.env with
                  | none => simp [hl] at hL
                  | some es =>
                    simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hL
                    subst hL
                    refine round es ⟨st', hl, hheap, hc'⟩ ?_
                    cases l with
                    | none => exact .inr (.inl rfl)
                    | some x => exact .inr (.inr ⟨x, rfl, (hlab.resolve_left (by simp)).symm⟩)
                · cases hL
              | brk l st' =>
                obtain ⟨rfl, hc'⟩ := hG
                simp only [loopLeaf] at hL
                split at hL
                · rename_i hcond
                  obtain ⟨hlab, hheap⟩ := hcond
                  cases hl : loopVals pin genv st'.env with
                  | none => simp [hl] at hL
                  | some es =>
                    simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hL
                    subst hL
                    obtain ⟨vs2, hvs2, hl2, e1, e2, e3⟩ := again st' es hl hheap hc'
                    rw [show evalT ps lv' (.exit es) = .exit vs2 by simp [evalT, hvs2]]
                    dsimp only
                    have hfl : Flow.brk l = .brk none ∨ ∃ x, Flow.brk l = .brk (some x) ∧ label = some x := by
                      cases l with
                      | none => exact .inl rfl
                      | some x => exact .inr ⟨x, rfl, (hlab.resolve_left (by simp)).symm⟩
                    obtain ⟨F, hF⟩ := loop_brk hfc hres hfl
                    exact ⟨F, ls', h', hF, e1, heapDen_ext ⟨vs2, rfl⟩ e3, by simp [hn, hl2]⟩
                · cases hL
      have hlen0 : vs0.length = init.length := evalAll_length hvs0
      obtain ⟨e1, e2⟩ := hX0 (lv ++ vs0) ⟨vs0, rfl⟩ (idx vs0)
      have hm := main ps.fuel vs0 ls h hlen0 e1 e2 hh
      unfold Sim
      simp only [STree.run, hvs0]
      revert hm
      generalize iterate _ _ ps.fuel vs0 = o
      rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
      · intro _; trivial
      · intro hm; exact hm
      · intro _; trivial
      · intro _; trivial
      · intro ⟨f, ls', h', hx, hcr⟩; exact ⟨f, _, hx, rfl, hcr⟩
      · intro _; trivial
      · intro _; trivial
      · intro _; trivial
      · intro _; trivial
      · intro _; trivial
    | some vsh =>
      obtain ⟨v, sh⟩ := vsh
      simp only [hb, hfr] at hs
      split at hs
      rotate_left
      · cases hs
      rename_i hcond
      obtain ⟨htrue, hvb, hshb⟩ := hcond
      have hc0 : c = .bool true := by
        unfold isTrue at htrue; split at htrue <;> simp_all
      subst hc0
      have hcs0 : cs = .boolean true := by
        simp only [pureE, Option.some.injEq, SVal.scalar.injEq] at hcs; exact hcs.1.symm
      subst hcs0
      cases hbt : finishWith (retLeaf pin label ⟨genv, st.heap, st.n + init.length⟩ v sh st.n init.length) B with
      | none => simp [hbt] at hs
      | some BT =>
      simp only [hbt, pure, Option.some.injEq] at hs; subst hs
      have hb_len : ∀ vs : List Value, vs.length = init.length → (lv ++ vs).length = st.n + init.length := by
        intro vs hl; simp [hn, hl]
      have main : ∀ K vs ls1 h1, vs.length = init.length → EnvDen ps base (lv ++ vs) genv ls1 →
          FixedDen ps base pin lv genv ls1 → HeapDen ps base lv st.heap h1 →
          match iterate (fun vs => evalT ps (lv ++ vs)
              (.branch (.atom (.boolean true)) BT (.exit (loopVars st.n init.length)))) .exit K vs with
          | .exit vs' => ∃ f ls' h' w, execStmt f p path ls1 h1 (.loop label (.bool true) body) = .ok (.ret w, ls', h') ∧
              SVal.Den ps base (lv ++ vs') v w ∧ HeapDen ps base (lv ++ vs') sh h' ∧ vs'.length = init.length
          | .panic => ∃ f, execStmt f p path ls1 h1 (.loop label (.bool true) body) = .error .thrown
          | _ => True := by
        intro K
        induction K with
        | zero => intros; simp only [iterate]
        | succ K ihK =>
          intro vs ls1 h1 hlen he1 hf1 hh1
          have hh1' : HeapDen ps base (lv ++ vs) st.heap h1 := heapDen_ext ⟨vs, rfl⟩ hh1
          have hfc : evalExpr 1 p path ls1 h1 (.bool true) = .ok (.bool true, h1) := by simp [evalExpr]
          have hcorr : Corr ps base (lv ++ vs) ⟨genv, st.heap, st.n + init.length⟩ ls1 h1 :=
            ⟨he1, hh1', by simp [hn, hlen]⟩
          have hB := ih.2.2.2.1 path _ body B hb (lv ++ vs) ls1 h1 hcorr
          have hF := finishWith_run ps (retLeaf pin label ⟨genv, st.heap, st.n + init.length⟩ v sh st.n init.length)
            B BT hbt (lv ++ vs)
          simp only [iterate]
          rw [show evalT ps (lv ++ vs) (.branch (.atom (.boolean true)) BT (.exit (loopVars st.n init.length))) =
            evalT ps (lv ++ vs) BT by simp [evalT, Cond.expr, evalE]]
          unfold Sim at hB
          revert hB hF
          cases hrun : B.run ps (lv ++ vs) with
          | stuck => intro _ hF; rw [hF]; trivial
          | panic => intro ⟨f, hf⟩ hF; rw [hF]; exact loop_throw hfc hf
          | ok o lv' =>
            intro ⟨fb, res, hres, hG⟩ ⟨t, hL, hE⟩
            rw [hE]
            have ext : ∃ more, lv' = lv ++ more := by
              obtain ⟨more, rfl⟩ := run_ext ps B _ _ _ hrun; exact ⟨vs ++ more, by simp⟩
            obtain ⟨fl, ls', h'⟩ := res
            have again : ∀ (st' : St) es, loopVals pin genv st'.env = some es → st'.heap = st.heap →
                Corr ps base lv' st' ls' h' →
                ∃ vs2, evalAll ps lv' es = some vs2 ∧ vs2.length = init.length ∧
                  EnvDen ps base (lv ++ vs2) genv ls' ∧ FixedDen ps base pin lv genv ls' ∧
                  HeapDen ps base lv st.heap h' := by
              intro st' es hl hheap ⟨he', hh', _⟩
              obtain ⟨vs2, hvs2, hX⟩ := loopVals_sound ext genv st'.env ls1 ls' st.n es hl hok hf1 he'
              have hl2 : vs2.length = init.length := by
                rw [evalAll_length hvs2, loopVals_count hl, hcount]
              obtain ⟨e1, e2⟩ := hX (lv ++ vs2) ⟨vs2, rfl⟩ (idx vs2)
              exact ⟨vs2, hvs2, hl2, e1, e2, heapDen_fix ext hh (hheap ▸ hh')⟩
            have round : ∀ es, (∃ st', loopVals pin genv st'.env = some es ∧ st'.heap = st.heap ∧
                Corr ps base lv' st' ls' h') →
                (fl = .next ∨ fl = .cont none ∨ ∃ x, fl = .cont (some x) ∧ label = some x) →
                match (match evalT ps lv' (.next es) with
                  | .next vs' => iterate (fun vs => evalT ps (lv ++ vs)
                      (.branch (.atom (.boolean true)) BT (.exit (loopVars st.n init.length)))) .exit K vs'
                  | .exit vs' => Outcome.exit vs'
                  | .panic => .panic
                  | _ => .stuck) with
                | .exit vs' => ∃ f ls' h' w, execStmt f p path ls1 h1 (.loop label (.bool true) body) =
                    .ok (.ret w, ls', h') ∧
                    SVal.Den ps base (lv ++ vs') v w ∧ HeapDen ps base (lv ++ vs') sh h' ∧ vs'.length = init.length
                | .panic => ∃ f, execStmt f p path ls1 h1 (.loop label (.bool true) body) = .error .thrown
                | _ => True := by
              intro es ⟨st', hl, hheap, hc'⟩ hfl
              obtain ⟨vs2, hvs2, hl2, e1, e2, e3⟩ := again st' es hl hheap hc'
              rw [show evalT ps lv' (.next es) = .next vs2 by simp [evalT, hvs2]]
              dsimp only
              have hK := ihK vs2 ls' h' hl2 e1 e2 e3
              revert hK
              generalize iterate _ _ K vs2 = o
              rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
              · intro _; trivial
              · intro ⟨f2, hx⟩; exact loop_again hfc hres hfl hx thrown_ne_fuel
              · intro _; trivial
              · intro _; trivial
              · intro ⟨f2, ls'', h'', w, hx, hcr⟩
                obtain ⟨F, hF⟩ := loop_again hfc hres hfl hx ok_ne_fuel
                exact ⟨F, ls'', h'', w, hF, hcr⟩
              · intro _; trivial
              · intro _; trivial
              · intro _; trivial
              · intro _; trivial
              · intro _; trivial
            cases o with
            | ret v' sh' n' =>
              simp only [retLeaf] at hL
              split at hL
              · rename_i hvv
                obtain ⟨rfl, rfl⟩ := hvv
                simp only [Option.some.injEq] at hL; subst hL
                obtain ⟨w, rfl, hw, hhw, _⟩ := hG
                obtain ⟨more, hmore⟩ := run_ext ps B _ _ _ hrun
                have hx : evalAll ps lv' (loopVars st.n init.length) = some vs := by
                  rw [hmore, ← hn, ← hlen]; exact loopVars_eval_more
                rw [show evalT ps lv' (.exit (loopVars st.n init.length)) = .exit vs by simp [evalT, hx]]
                dsimp only
                obtain ⟨F, hF⟩ := loop_ret hfc hres
                rw [hmore] at hw hhw
                refine ⟨F, ls', h', w, hF, den_below ?_ hw, heapDen_below ?_ hhw, hlen⟩
                · rw [hb_len vs hlen]; exact hvb
                · rw [hb_len vs hlen]; exact hshb
              · cases hL
            | next st' =>
              obtain ⟨rfl, hc'⟩ := hG
              simp only [retLeaf, loopLeaf] at hL
              split at hL
              · rename_i hheap
                cases hl : loopVals pin genv st'.env with
                | none => simp [hl] at hL
                | some es =>
                  simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hL
                  subst hL
                  exact round es ⟨st', hl, hheap, hc'⟩ (.inl rfl)
              · cases hL
            | cont l st' =>
              obtain ⟨rfl, hc'⟩ := hG
              simp only [retLeaf, loopLeaf] at hL
              split at hL
              · rename_i hcond
                obtain ⟨hlab, hheap⟩ := hcond
                cases hl : loopVals pin genv st'.env with
                | none => simp [hl] at hL
                | some es =>
                  simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hL
                  subst hL
                  refine round es ⟨st', hl, hheap, hc'⟩ ?_
                  cases l with
                  | none => exact .inr (.inl rfl)
                  | some x => exact .inr (.inr ⟨x, rfl, (hlab.resolve_left (by simp)).symm⟩)
              · cases hL
            | brk l st' => simp [retLeaf] at hL
      have hlen0 : vs0.length = init.length := evalAll_length hvs0
      obtain ⟨e1, e2⟩ := hX0 (lv ++ vs0) ⟨vs0, rfl⟩ (idx vs0)
      have hm := main ps.fuel vs0 ls h hlen0 e1 e2 hh
      unfold Sim
      simp only [STree.run, hvs0]
      revert hm
      generalize iterate _ _ ps.fuel vs0 = o
      rcases o with _ | _ | _ | _ | vs' | _ | _ | _ | _ | _
      · intro _; trivial
      · intro hm; exact hm
      · intro _; trivial
      · intro _; trivial
      · intro ⟨f, ls', h', w, hx, hw, hhw, hl'⟩
        exact ⟨f, _, hx, w, rfl, hw, hhw, by simp [hn, hl']⟩
      · intro _; trivial
      · intro _; trivial
      · intro _; trivial

      · intro _; trivial
      · intro _; trivial

theorem list_good : ∀ path st ss T, symList (k + 1) p path st ss = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GO ps base) (fun f => execList f p path ls h ss) := by
  intro path st ss T hs lv ls h hc
  cases ss with
  | nil =>
    simp only [symList, Option.some.injEq] at hs; subst hs
    exact ⟨1, (.next, ls, h), by simp [execList], rfl, hc⟩
  | cons s rest =>
    simp only [symList, bind, Option.bind] at hs
    cases ht : symStmt k p path st s with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.2.2.1 path st s t ht lv ls h hc)
        (D := fun c f => match c.1 with
          | .next => execList f p path c.2.1 c.2.2 rest
          | _ => .ok c) ?_ ?_ ?_
      · intro a lv' c t' hG hrun hk
        obtain ⟨fl, ls', h'⟩ := c
        cases a with
        | next st' =>
          obtain ⟨rfl, hc'⟩ := hG
          exact ih.2.2.2.2 path st' rest t' hk lv' ls' h' hc'
        | ret v sh' n' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, w, rfl, hw, hh', hn'⟩
        | brk l st' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, hc'⟩ := hG
          exact ⟨0, _, rfl, rfl, hc'⟩
        | cont l st' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, hc'⟩ := hG
          exact ⟨0, _, rfl, rfl, hc'⟩
      · intro a lv' c t' f f' r _ _ _ hcv hd hr
        obtain ⟨fl, ls', h'⟩ := c
        refine ⟨max f f' + 1, ?_⟩
        simp only [execList.eq_3, execStmt_lift hcv ok_ne_fuel (Nat.le_max_left f f'), bind, Except.bind]
        cases fl <;> simp only at hd ⊢ <;> first | exact hd | exact execList_lift hd hr (Nat.le_max_right f f')
      · intro f hcv
        exact ⟨f + 1, by simp [execList.eq_3, hcv, bind, Except.bind]⟩

end

theorem good (p : Program) : ∀ k, Good ps base p k
  | 0 => good_zero ps base p
  | k + 1 => let ih := good p k
    ⟨call_good ih, rhs_good ih, decl_good ih, stmt_good ih, list_good ih⟩

end

/-! ## Finished trees -/

theorem canon_eval (ps : Ctx) (lv : List Value) : ∀ s : SExpr, evalE ps lv s.canon = evalE ps lv s := by
  intro s
  induction s with
  | greater a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
    cases evalE ps lv a <;> cases evalE ps lv b <;> simp [compareNum]
    rename_i x y; cases x <;> cases y <;> simp [compareNum]
  | greaterEq a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
    cases evalE ps lv a <;> cases evalE ps lv b <;> simp [compareNum]
    rename_i x y; cases x <;> cases y <;> simp [compareNum]
  | equal a b iha ihb =>
    cases b with
    | boolean c =>
      cases c
      · simp only [SExpr.canon, evalE, iha]
        cases evalE ps lv a with
        | none => rfl
        | some x => cases x <;> simp [equalValues]
      · simp only [SExpr.canon, evalE, iha]
    | _ =>
      show _ = equalValues true (evalE ps lv a) (evalE ps lv _)
      rw [← iha, ← ihb]; rfl
  | less a b iha ihb | lessEq a b iha ihb | different a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
  | «not» a iha => simp only [SExpr.canon, evalE, iha]
  | plus a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | rem a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | bit op a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | toU32 a iha | toBig a iha | narrowBig _ a iha => simp only [SExpr.canon, evalE, iha]
  | sum op a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | shl a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | shr a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | concat a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | parseOr sg a b iha ihb => simp only [SExpr.canon, evalE, iha, ihb]
  | byteAt i a iha => simp only [SExpr.canon, evalE, iha]
  | param _ | «local» _ | lit _ | boolean _ | byteLen _ | null | undef | str _ | pfield _ _ | tagIs _ _ | big _
  | mapHas _ _ _ _ | mapGet _ _ _ _ | mapSize _ _ _ => rfl

theorem checked_cases (op : Op) (x y : Option Value) :
    (∃ v, checked op x y = .ok v) ∨ checked op x y = .panic ∨ checked op x y = .stuck := by
  unfold checked
  split
  · split
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · split
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)

theorem canonAt_eval (ps : Ctx) : ∀ (t : Tree) (lv : List Value),
    evalT ps lv (t.canonAt lv.length) = evalT ps lv t := by
  intro t
  induction t with
  | ret e => intro lv; simp [Tree.canonAt, evalT, canon_eval]
  | arith op a b => intro lv; simp [Tree.canonAt, evalT, canon_eval]
  | branch c y f ihy ihf =>
    intro lv
    simp only [Tree.canonAt, evalT, Cond.expr, canon_eval, ihy, ihf]
  | bind op a b body ih =>
    intro lv
    by_cases hb : ∃ i, body = .ret (.local i) ∧ i = lv.length
    · obtain ⟨i, rfl, rfl⟩ := hb
      unfold Tree.canonAt
      simp only [↓reduceIte, evalT, canon_eval]
      rcases checked_cases op (evalE ps lv a) (evalE ps lv b) with ⟨v, hv⟩ | hv | hv <;> rw [hv] <;> simp [evalE]
    · have : Tree.canonAt lv.length (.bind op a b body) = .bind op a.canon b.canon (body.canonAt (lv.length + 1)) := by
        cases body with
        | ret e =>
          cases e with
          | «local» i =>
            have hi : ¬ i = lv.length := fun hi => hb ⟨i, rfl, hi⟩
            simp only [Tree.canonAt, hi, ↓reduceIte, SExpr.canon]
          | _ => rfl
        | _ => rfl
      rw [this]
      simp only [evalT, canon_eval]
      generalize checked op (evalE ps lv a) (evalE ps lv b) = o
      rcases o with v | _ | _ | _ | _ | _ | _ | _ | _
      · have := ih (lv ++ [v]); simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
      all_goals rfl
  | panic => intro lv; rfl
  | let_ e body ih =>
    intro lv
    simp only [Tree.canonAt, evalT, canon_eval]
    cases evalE ps lv e with
    | some v => have := ih (lv ++ [v]); simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
    | none => rfl
  | loop _ _ _ | next _ | exit _ | record _ | obj _ | wrote _ _ _ _ | dense _ | fill _ _ | cell _ _ _ => intro lv; rfl

theorem unbind_eval (ps : Ctx) (L R : List Value) (x : Value) (n i : Nat) (hn : L.length = n)
    (hx : L[i]? = some x) : ∀ s : SExpr, evalE ps (L ++ x :: R) s = evalE ps (L ++ R) (s.unbind n i) := by
  have hi : i < L.length := (List.getElem?_eq_some_iff.mp hx).1
  have unbind_idx : ∀ k, (L ++ x :: R)[k]? = (L ++ R)[SExpr.unbindIdx n i k]? := by
    intro k
    simp only [SExpr.unbindIdx]
    by_cases hk : k = n
    · subst hk; subst hn
      simp only [↓reduceIte, List.getElem?_append_left hi, hx]
      simp
    · by_cases hlt : n < k
      · simp only [hk, hlt, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, k - L.length = m + 1 := ⟨k - L.length - 1, by omega⟩
        rw [hm, List.getElem?_cons_succ]
        congr 1; omega
      · simp only [hk, hlt, ↓reduceIte]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  have unbind_writes : ∀ (w : List (Nat × Nat)) en, applyWrites (L ++ x :: R) en w =
      applyWrites (L ++ R) en (SExpr.unbindWrites n i w) := by
    intro w
    induction w with
    | nil => intro en; rfl
    | cons kv rest ih =>
      intro en; obtain ⟨k, v⟩ := kv
      simp only [applyWrites, SExpr.unbindWrites, List.map, unbind_idx, ih]
  have unbind_mapAfter : ∀ s j w, mapAfter ps (L ++ x :: R) s j w =
      mapAfter ps (L ++ R) s j (SExpr.unbindWrites n i w) := by
    intro s j w; simp only [mapAfter, unbind_writes]
  intro s
  induction s with
  | «local» k =>
    simp only [SExpr.unbind]
    by_cases hk : k = n
    · subst hk; subst hn
      simp only [↓reduceIte, evalE, List.getElem?_append_left hi, hx]
      simp
    · by_cases hlt : n < k
      · simp only [hk, hlt, ↓reduceIte, evalE]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, k - L.length = m + 1 := ⟨k - L.length - 1, by omega⟩
        rw [hm, List.getElem?_cons_succ]
        congr 1; omega
      · simp only [hk, hlt, ↓reduceIte, evalE]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb
  | equal a b iha ihb | different a b iha ihb | plus a b iha ihb | rem a b iha ihb
  | bit _ a b iha ihb | sum _ a b iha ihb | shl a b iha ihb | shr a b iha ihb | concat a b iha ihb
  | parseOr _ a b iha ihb =>
    simp only [SExpr.unbind, evalE, iha, ihb]
  | «not» a iha => simp only [SExpr.unbind, evalE, iha]
  | toU32 a iha | toBig a iha | narrowBig _ a iha => simp only [SExpr.unbind, evalE, iha]
  | byteAt p a iha => simp only [SExpr.unbind, evalE, iha]
  | mapHas _ _ w a iha | mapGet _ _ w a iha =>
    simp only [SExpr.unbind, evalE, iha, unbind_mapAfter]
  | mapSize _ _ w => simp only [SExpr.unbind, evalE, unbind_mapAfter]
  | param _ | lit _ | boolean _ | byteLen _ | null | undef | str _ | pfield _ _ | tagIs _ _ | big _ => rfl

theorem unbind_evalT (ps : Ctx) (L : List Value) (x : Value) (n i : Nat) (hn : L.length = n)
    (hx : L[i]? = some x) : ∀ (t t' : Tree) (R : List Value), t.unbind n i = some t' →
      evalT ps (L ++ x :: R) t = evalT ps (L ++ R) t' := by
  intro t
  induction t with
  | ret e => intro t' R h; simp only [Tree.unbind, Option.some.injEq] at h; subst h; simp only [evalT, unbind_eval ps L R x n i hn hx]
  | arith op a b => intro t' R h; simp only [Tree.unbind, Option.some.injEq] at h; subst h; simp only [evalT, unbind_eval ps L R x n i hn hx]
  | branch c y f ihy ihf =>
    intro t' R h
    simp only [Tree.unbind] at h
    split at h
    · rename_i y' f' hy hf
      simp only [Option.some.injEq] at h; subst h
      simp only [evalT, Cond.expr, unbind_eval ps L R x n i hn hx, ihy y' R hy, ihf f' R hf]
    · cases h
  | bind op a b body ih =>
    intro t' R h
    simp only [Tree.unbind, Option.map_eq_some_iff] at h
    obtain ⟨body', hb, rfl⟩ := h
    simp only [evalT, unbind_eval ps L R x n i hn hx]
    generalize checked op _ _ = o
    rcases o with v | _ | _ | _ | _ | _ | _ | _ | _
    · have := ih body' (R ++ [v]) hb; simpa using this
    all_goals rfl
  | let_ e body ih =>
    intro t' R h
    simp only [Tree.unbind, Option.map_eq_some_iff] at h
    obtain ⟨body', hb, rfl⟩ := h
    simp only [evalT, unbind_eval ps L R x n i hn hx]
    cases evalE ps (L ++ R) (e.unbind n i) with
    | some v => have := ih body' (R ++ [v]) hb; simpa using this
    | none => rfl
  | panic => intro t' R h; simp only [Tree.unbind, Option.some.injEq] at h; subst h; rfl
  | loop _ _ _ | next _ | exit _ | record _ | obj _ | wrote _ _ _ _ | dense _ | fill _ _ | cell _ _ _ => intro t' R h; simp [Tree.unbind] at h

/-- The operations in `av` ran to these locals. -/
def AvOk (ps : Ctx) (lv : List Value) (av : List (Op × SExpr × SExpr × Nat)) : Prop :=
  ∀ op a b i, (op, a, b, i) ∈ av → ∃ v, lv[i]? = some v ∧ checked op (evalE ps lv a) (evalE ps lv b) = .ok v

theorem checked_append {ps : Ctx} {lv : List Value} {op : Op} {a b : SExpr} {v : Value} (m : List Value)
    (h : checked op (evalE ps lv a) (evalE ps lv b) = .ok v) :
    checked op (evalE ps (lv ++ m) a) (evalE ps (lv ++ m) b) = .ok v := by
  cases ha : evalE ps lv a with
  | none => rw [ha] at h; simp [checked] at h
  | some x =>
    cases hb : evalE ps lv b with
    | none => rw [hb] at h; cases x <;> simp [checked] at h
    | some y =>
      rw [evalE_append ps lv m a x ha, evalE_append ps lv m b y hb]
      rw [ha, hb] at h; exact h

theorem avOk_append {ps : Ctx} {lv : List Value} {av : List (Op × SExpr × SExpr × Nat)} (m : List Value)
    (h : AvOk ps lv av) : AvOk ps (lv ++ m) av := by
  intro op a b i hm
  obtain ⟨v, hv, hc⟩ := h op a b i hm
  exact ⟨v, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv, checked_append m hc⟩

theorem cseFind_mem {op : Op} {a b : SExpr} : ∀ {av : List (Op × SExpr × SExpr × Nat)} {i : Nat},
    Tree.cseFind op a b av = some i → (op, a, b, i) ∈ av
  | [], _, h => by simp [Tree.cseFind] at h
  | (o, x, y, j) :: rest, i, h => by
    simp only [Tree.cseFind] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc; simp only [Option.some.injEq] at h; subst h; simp
    · exact List.mem_cons_of_mem _ (cseFind_mem h)

theorem cseAt_eval (ps : Ctx) : ∀ (f : Nat) (t : Tree) (lv : List Value) (av : List (Op × SExpr × SExpr × Nat)),
    AvOk ps lv av → evalT ps lv (t.cseAt f lv.length av) = evalT ps lv t := by
  intro f
  induction f with
  | zero => intro t lv av _; rfl
  | succ f ih =>
    intro t lv av hav
    have fresh : ∀ op a b body, evalT ps lv (.bind op a b (body.cseAt f (lv.length + 1) ((op, a, b, lv.length) :: av))) =
        evalT ps lv (.bind op a b body) := by
      intro op a b body
      simp only [evalT]
      cases hc : checked op (evalE ps lv a) (evalE ps lv b) with
      | ok v =>
        have hav' : AvOk ps (lv ++ [v]) ((op, a, b, lv.length) :: av) := by
          intro op' a' b' i hm
          rcases List.mem_cons.mp hm with he | hm
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
            exact ⟨v, by simp, checked_append [v] hc⟩
          · exact avOk_append [v] hav op' a' b' i hm
        have := ih body (lv ++ [v]) _ hav'
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        exact this
      | _ => rfl
    cases t with
    | bind op a b body =>
      simp only [Tree.cseAt]
      split
      · rename_i i hi
        split
        · rename_i body' hb
          obtain ⟨v, hv, hc⟩ := hav op a b i (cseFind_mem hi)
          rw [ih body' lv av hav]
          have e := unbind_evalT ps lv v lv.length i rfl hv body body' [] hb
          simp only [List.append_nil] at e
          simp only [evalT, hc, ← e]
        · exact fresh op a b body
      · exact fresh op a b body
    | branch c y no =>
      simp only [Tree.cseAt, evalT, ih y lv av hav, ih no lv av hav]
    | let_ e body =>
      simp only [Tree.cseAt, evalT]
      cases hv : evalE ps lv e with
      | some v =>
        have := ih body (lv ++ [v]) av (avOk_append [v] hav)
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        exact this
      | none => rfl
    | ret _ | arith _ _ _ | panic | loop _ _ _ | next _ | exit _ | record _ | obj _ | wrote _ _ _ _ | dense _ | fill _ _ | cell _ _ _ => rfl

theorem canon_evalT (ps : Ctx) (t : Tree) : evalT ps [] t.canon = evalT ps [] t :=
  canonAt_eval ps t []

theorem reuse_evalT (ps : Ctx) (t : Tree) : evalT ps [] t.reuse = evalT ps [] t := by
  have := cseAt_eval ps 100000 t [] [] (fun _ _ _ _ h => by cases h)
  simpa only [Tree.reuse, List.length_nil] using this



/-! ## Entry guards -/

theorem eval_guard {p : Program} {path path' : String} {ls : Locals} {h : Heap} {q g : Name} {fn : Function}
    {t : Ty} {w : Value} (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : guardTy? fn = some t)
    (hq : lookup ls q = .ok w) :
    execStmt 40 p path ls h (.eval (.call g [.var q])) = if okTy h w t then .ok (.next, ls, h) else .error .thrown := by
  have hc := guard_call hr hg w h
  have hc' : callFunction 38 p path g [w] h = if okTy h w t then .ok (.undef, h) else .error .thrown := by
    apply callFunction_lift hc _ (by omega)
    split <;> simp
  by_cases hok : okTy h w t = true <;> simp only [hok, ↓reduceIte, Bool.false_eq_true] at hc' ⊢ <;>
    simp [execStmt.eq_5, evalExpr.eq_10, evalList, evalExpr.eq_6, hq, hc', bind, Except.bind, pure, Except.pure]

theorem token_guard_stmt {p : Program} {path : String} {ls : Locals} {h : Heap} {q : Name} {r s : Nat}
    {yes : Stmt} {w : Value} (hm : mapsRec? p path = some r) (hq : lookup ls q = .ok w)
    (hok : okTy h w (.mapToken r s) = true) :
    execStmt 40 p path ls h
      (.branch (.not (.mapCall .has (.field (.global "$maps") "u32") [.var q])) yes none) = .ok (.next, ls, h) := by
  have hg' : ∃ m, p.lookup path = some m ∧ m.globals.lookup "$maps" = some (.ref r) := by
    unfold mapsRec? at hm
    split at hm
    · split at hm
      · cases hm; exact ⟨_, by assumption, by assumption⟩
      · cases hm
    · cases hm
  obtain ⟨m, hpl, hg⟩ := hg'
  cases w with
  | ref t =>
    simp only [okTy, tokenOk, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    cases hr : h[r]? with
    | none => simp [hr] at h1
    | some o =>
    cases o <;> simp only [hr, Bool.false_eq_true] at h1
    rename_i fs
    simp only [beq_iff_eq] at h1
    cases hs : h[s]? with
    | none => simp [hs] at h2
    | some o =>
    cases o <;> simp only [hs, Bool.false_eq_true] at h2
    rename_i es
    cases he : es.lookup t with
    | none => simp [he] at h2
    | some x =>
    simp [execStmt.eq_7, evalExpr.eq_15, evalExpr.eq_27, evalExpr.eq_7, evalExpr.eq_25, evalExpr.eq_6,
      evalList.eq_3, evalList.eq_2, hpl, hg, hq, getField, hr, h1, mapCall, hs, he, bind, Except.bind,
      pure, Except.pure]
  | _ => simp [okTy] at hok

theorem eval_field_guard {p : Program} {path path' : String} {ls : Locals} {h : Heap} {q g k : Name} {fn : Function}
    {t : Ty} {a : Nat} {vs : List (Name × Value)} {w : Value}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : guardTy? fn = some t)
    (hq : lookup ls q = .ok (.ref a)) (ha : h[a]? = some (.record vs)) (hk : vs.lookup k = some w) :
    execStmt 40 p path ls h (.eval (.call g [.field (.var q) k])) =
      if okTy h w t then .ok (.next, ls, h) else .error .thrown := by
  have hc := guard_call hr hg w h
  have hc' : callFunction 38 p path g [w] h = if okTy h w t then .ok (.undef, h) else .error .thrown := by
    apply callFunction_lift hc _ (by omega)
    split <;> simp
  by_cases hok : okTy h w t = true <;> simp only [hok, ↓reduceIte, Bool.false_eq_true] at hc' ⊢ <;>
    simp [execStmt.eq_5, evalExpr.eq_10, evalList, evalExpr.eq_7, evalExpr.eq_6, hq, getField, ha, hk, hc',
      bind, Except.bind, pure, Except.pure]

/-- The field guards of an object argument pass when its fields are of their types. -/
theorem fieldGuards_run {p : Program} {path : String} {q : Name} {ls : Locals} {h : Heap} {a : Nat}
    {vs : List (Name × Value)} (hq : lookup ls q = .ok (.ref a)) (ha : h[a]? = some (.record vs)) :
    ∀ (fs : List (Name × FTy)) (body mid : List Stmt), fieldGuards p path q fs body = some mid →
      okFields vs fs = true → ∀ F r, execList F p path ls h mid = r → r ≠ .error .fuel →
      ∃ F', execList F' p path ls h body = r
  | [], body, mid, hf, _, F, r, hrun, _ => by
    simp only [fieldGuards, Option.some.injEq] at hf; subst hf; exact ⟨F, hrun⟩
  | (k, t) :: fs, body, mid, hf, hok, F, r, hrun, hne => by
    unfold fieldGuards at hf
    split at hf
    · simp_all
    · rename_i _ _ k0 t0 fs0 g q' k' more heq
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨hk0, ht0⟩, hfs0⟩ := heq
      subst k0 t0 fs0
      split at hf
      · rename_i path' fn hr
        split at hf
        · rename_i hc
          obtain ⟨hq', hk', hu, hg⟩ := hc
          subst q' k'
          simp only [okFields, List.all_cons, Bool.and_eq_true] at hok
          obtain ⟨hk0, hrest⟩ := hok
          cases hw : vs.lookup k with
          | none => simp [hw] at hk0
          | some w =>
          simp only [hw] at hk0
          have hs := eval_field_guard (ls := ls) hr hg hq ha hw
          rw [okScalar_okTy hu hk0, if_pos rfl] at hs
          obtain ⟨F0, hF0⟩ := fieldGuards_run hq ha fs more mid hf hrest F r hrun hne
          refine ⟨max 40 F0 + 1, ?_⟩
          simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F0),
            execList_lift hF0 hne (Nat.le_max_right 40 F0), bind, Except.bind]
        · cases hf
      · cases hf
    · cases hf

theorem u8Guard?_spec {fn : Function} (h : u8Guard? fn = true) :
    ∃ v t1 t2 t3, fn.params = [v] ∧ isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true ∧
      fn.body = [.branch (.isInteger (.var v))
        (.block [.branch (.bin .lt (.var v) (.lit (.num 0))) t1 none,
                 .branch (.bin .gt (.var v) (.lit (.num 255))) t2 none]) (some t3), .ret (some (.var v))] := by
  obtain ⟨nm, ps, body⟩ := fn
  simp only [u8Guard?] at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, h1, h2, h3⟩ := h
    exact ⟨_, _, _, _, rfl, h1, h2, h3, rfl⟩
  · cases h

theorem u8_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : u8Guard? fn = true)
    (w : Value) (h : Heap) :
    callFunction 30 p path g [w] h = if okTy h w .u8 then .ok (w, h) else .error .thrown := by
  obtain ⟨v, t1, t2, t3, hp, h1, h2, h3, hb⟩ := u8Guard?_spec hg
  have ht : ∀ t1 : Stmt, isThrow t1 = true → ∀ ls f, 10 ≤ f → execStmt f p path' ls h t1 = .error .thrown :=
    fun t1 h1 ls f hf => execStmt_lift (throw_exec h1 ls h) thrown_ne_fuel hf
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  cases w with
  | num n =>
    by_cases n1 : n < 0
    · have : okTy h (.num n) .u8 = false := by simp [okTy]; omega
      simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
    · by_cases n2 : n > 255
      · have : okTy h (.num n) .u8 = false := by simp [okTy]; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, n2, ht t2 h2, bind, Except.bind, pure, Except.pure]
      · have : okTy h (.num n) .u8 = true := by simp [okTy]; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13, evalExpr, lookup,
          List.find?, binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
  | _ =>
    simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
      ht t3 h3, bind, Except.bind, pure, Except.pure]

theorem u8_decl {p : Program} {path path' : String} {g : Name} {fn : Function} {ls : Locals} {h : Heap}
    {q x : Name} {w : Value}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : u8Guard? fn = true)
    (hq : lookup ls q = .ok w) (hx : ls.any (·.name == x) = false) :
    execStmt 40 p path ls h (.decl true [(x, some (.call g [.var q]))]) =
      if okTy h w .u8 then .ok (.next, ls ++ [⟨x, true, w⟩], h) else .error .thrown := by
  have hc := u8_call hr hg w h
  have hc' : callFunction 37 p path g [w] h = if okTy h w .u8 then .ok (w, h) else .error .thrown := by
    apply callFunction_lift hc _ (by omega)
    split <;> simp
  by_cases hok : okTy h w .u8 = true <;> simp only [hok, ↓reduceIte, Bool.false_eq_true] at hc' ⊢ <;>
    simp [execStmt.eq_2, execDecl, hx, evalExpr.eq_10, evalList, evalExpr.eq_6, hq, hc', bind, Except.bind,
      pure, Except.pure]

theorem var_decl {p : Program} {path : String} {ls : Locals} {h : Heap} {q x : Name} {w : Value}
    (hq : lookup ls q = .ok w) (hx : ls.any (·.name == x) = false) :
    execStmt 3 p path ls h (.decl true [(x, some (.var q))]) = .ok (.next, ls ++ [⟨x, true, w⟩], h) := by
  simp [execStmt.eq_2, execDecl, hx, evalExpr.eq_6, hq, bind, Except.bind, pure, Except.pure]

theorem lookups_append {ls : Locals} {b : Binding} :
    ∀ {ps : List Name} {ws : List Value}, Lookups ls ps ws → Lookups (ls ++ [b]) ps ws
  | [], [], _ => trivial
  | q :: qs, w :: ws, ⟨hq, hr⟩ => by
    have : ∃ b0, ls.find? (·.name == q) = some b0 ∧ b0.value = w := by
      unfold lookup at hq; split at hq <;> simp_all
    obtain ⟨b0, hf, rfl⟩ := this
    exact ⟨by simp [lookup, List.find?_append, hf], lookups_append hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem execStmt_det {p : Program} {path : String} {ls : Locals} {h : Heap} {s : Stmt} {f g : Nat}
    {r r' : Except Fault (Flow × Locals × Heap)} (h1 : execStmt f p path ls h s = r)
    (h2 : execStmt g p path ls h s = r') (n1 : r ≠ .error .fuel) (n2 : r' ≠ .error .fuel) : r = r' := by
  rw [← execStmt_lift h1 n1 (Nat.le_max_left f g), ← execStmt_lift h2 n2 (Nat.le_max_right f g)]

theorem bindParams_names : ∀ (ps : List Name) (vs : List Value), ∀ b ∈ bindParams ps vs, ps.contains b.name = true
  | [], _, b, hb => by simp [bindParams] at hb
  | p :: ps, [], b, hb => by
    simp only [bindParams, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp
    · have := bindParams_names ps [] b hb; simp only [List.contains_cons, this, Bool.or_true]
  | p :: ps, v :: vs, b, hb => by
    simp only [bindParams, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp
    · have := bindParams_names ps vs b hb; simp only [List.contains_cons, this, Bool.or_true]

theorem guards_run {p : Program} {path : String} : ∀ (qs seen : List Name) (ts : List Ty) (body rest : List Stmt),
    checkGuards p path seen qs ts body = some rest → ∀ (ls : Locals) (ws : List Value) (h : Heap), Lookups ls qs ws →
    (∀ b ∈ ls, seen.contains b.name = true) →
    (allOk h ws ts = true → ∀ f r, execList f p path ls h rest = r → r ≠ .error .fuel →
      ∃ F, execList F p path ls h body = r) ∧
    (allOk h ws ts = false → plainTys ts = true → ∃ F, execList F p path ls h body = .error .thrown) := by
  intro qs
  induction qs with
  | nil =>
    intro seen ts body rest hc ls ws h hl hseen
    cases ts with
    | nil =>
      simp only [checkGuards, Option.some.injEq] at hc; subst hc
      cases ws with
      | nil => exact ⟨fun _ f r hr _ => ⟨f, hr⟩, fun hb _ => by simp [allOk] at hb⟩
      | cons _ _ => exact hl.elim
    | cons _ _ => simp [checkGuards] at hc
  | cons q qs ih =>
    intro seen ts body rest hc ls ws h hl hseen
    by_cases hpay : ∃ vs ts0, ts = .pay vs :: ts0
    · obtain ⟨vs, ts0, rfl⟩ := hpay
      simp only [checkGuards] at hc
      cases ws with
      | nil => exact hl.elim
      | cons w ws =>
      obtain ⟨-, hl⟩ := hl
      obtain ⟨ih1, -⟩ := ih seen ts0 body rest hc ls ws h hl hseen
      refine ⟨fun hall f r hrun hr' => ?_, fun _ hp => by simp [plainTys] at hp⟩
      simp only [allOk, Bool.and_eq_true] at hall
      exact ih1 hall.2 f r hrun hr'
    by_cases hobj : ∃ fs ts0, ts = .obj fs :: ts0
    · obtain ⟨fs, ts0, rfl⟩ := hobj
      simp only [checkGuards, bind, Option.bind] at hc
      cases hf : fieldGuards p path q fs body with
      | none => simp [hf] at hc
      | some mid =>
      simp only [hf] at hc
      cases ws with
      | nil => exact hl.elim
      | cons w ws =>
      obtain ⟨hw, hl⟩ := hl
      obtain ⟨ih1, -⟩ := ih seen ts0 mid rest hc ls ws h hl hseen
      refine ⟨fun hall f r hrun hr' => ?_, fun _ hp => by simp [plainTys] at hp⟩
      simp only [allOk, Bool.and_eq_true] at hall
      obtain ⟨hok, hrest⟩ := hall
      obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
      cases w with
      | ref a =>
        cases ha : h[a]? with
        | none => simp [okTy, ha] at hok
        | some o =>
          cases o with
          | record vs =>
            simp only [okTy, ha] at hok
            exact fieldGuards_run hw ha fs body mid hf hok F r hF hr'
          | _ => simp [okTy, ha] at hok
      | _ => simp [okTy] at hok
    unfold checkGuards at hc
    split at hc
    · simp_all
    · exact absurd ⟨_, _, rfl⟩ hobj
    · exact absurd ⟨_, _, rfl⟩ hpay
    · rename_i q0 qs0 t ts0 g q' more _ _ hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i path' fn hr
        split at hc
        · rename_i hc'
          obtain ⟨rfl, ht⟩ := hc'
          cases ws with
          | nil => exact hl.elim
          | cons w ws =>
            obtain ⟨hw, hl⟩ := hl
            have hs := eval_guard (ls := ls) (h := h) hr ht hw
            obtain ⟨ih1, ih2⟩ := ih seen ts0 more rest hc ls ws h hl hseen
            simp only [allOk, Bool.and_eq_true, Bool.and_eq_false_iff]
            constructor
            · intro ⟨hok, hrest⟩ f r hrun hr'
              obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
              simp only [hok, ↓reduceIte] at hs
              refine ⟨max 40 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
                execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
            · intro hbad hp
              by_cases hok : okTy h w t = true
              · have hrest : allOk h ws ts0 = false := by
                  rcases hbad with h1 | h1
                  · rw [hok] at h1; cases h1
                  · exact h1
                obtain ⟨F, hF⟩ := ih2 hrest (plain_tail hp)
                simp only [hok, ↓reduceIte] at hs
                refine ⟨max 40 F + 1, ?_⟩
                simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
                  execList_lift hF thrown_ne_fuel (Nat.le_max_right 40 F), bind, Except.bind]
              · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hs
                exact ⟨41, by simp [execList.eq_3, hs, bind, Except.bind]⟩
        · cases hc
      · cases hc
    · rename_i q0 qs0 ts0 x g q' more hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨hq0, hqs0⟩ := hqs
      subst hq0 hqs0
      split at hc
      · rename_i path' fn hr
        split at hc
        · rename_i hc'
          obtain ⟨rfl, hu, hxs⟩ := hc'
          cases hrest : checkGuards p path (x :: seen) qs ts0 more with
          | none => simp [hrest] at hc
          | some rest0 =>
          simp only [hrest, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at hc
          subst hc
          cases ws with
          | nil => exact hl.elim
          | cons w ws =>
          obtain ⟨hw, hl⟩ := hl
          have hx : ls.any (·.name == x) = false := by
            rw [List.any_eq_false]; intro b hb e
            have hb' := hseen b hb
            simp only [beq_iff_eq] at e; rw [e] at hb'; rw [hb'] at hxs; cases hxs
          have hl' : Lookups (ls ++ [⟨x, true, w⟩]) qs ws := lookups_append hl
          have hseen' : ∀ b ∈ ls ++ [⟨x, true, w⟩], (x :: seen).contains b.name = true := by
            intro b hb
            simp only [List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · have := hseen b hb; simp only [List.contains_cons, this, Bool.or_true]
            · simp
          obtain ⟨ih1, ih2⟩ := ih (x :: seen) ts0 more rest0 hrest (ls ++ [⟨x, true, w⟩]) ws h hl' hseen'
          have hd := u8_decl (h := h) hr hu hw hx
          have hv := var_decl (p := p) (path := path) (h := h) hw hx
          simp only [allOk, Bool.and_eq_true, Bool.and_eq_false_iff]
          constructor
          · intro ⟨hok, hall⟩ f r hrun hr'
            simp only [hok, ↓reduceIte] at hd
            cases f with
            | zero => simp only [execList.eq_1] at hrun; exact absurd hrun.symm hr'
            | succ f =>
            rw [execList.eq_3] at hrun
            cases he : execStmt f p path ls h (.decl true [(x, some (.var q'))]) with
            | error e =>
              simp only [he, bind, Except.bind] at hrun
              subst hrun
              have := execStmt_det he hv hr' (by simp)
              cases this
            | ok o =>
              have e1 := execStmt_det he hv (by simp) (by simp)
              simp only [Except.ok.injEq] at e1; subst e1
              simp only [he, bind, Except.bind] at hrun
              obtain ⟨F, hF⟩ := ih1 hall f r hrun hr'
              refine ⟨max 40 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hd ok_ne_fuel (Nat.le_max_left 40 F),
                execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
          · intro hbad hp
            by_cases hok : okTy h w .u8 = true
            · have hall : allOk h ws ts0 = false := by
                rcases hbad with h1 | h1
                · rw [hok] at h1; cases h1
                · exact h1
              obtain ⟨F, hF⟩ := ih2 hall (plain_tail hp)
              simp only [hok, ↓reduceIte] at hd
              refine ⟨max 40 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hd ok_ne_fuel (Nat.le_max_left 40 F),
                execList_lift hF thrown_ne_fuel (Nat.le_max_right 40 F), bind, Except.bind]
            · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hd
              exact ⟨41, by simp [execList.eq_3, hd, bind, Except.bind]⟩
        · cases hc
      · cases hc
    · rename_i q0 qs0 ts0 g q' yes more hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i path' fn hr
        split at hc
        · rename_i hc'
          obtain ⟨rfl, htg, hy⟩ := hc'
          cases ws with
          | nil => exact hl.elim
          | cons w ws =>
          obtain ⟨hw, hl⟩ := hl
          have hs := text_guard_stmt (h := h) hr htg hy hw
          obtain ⟨ih1, ih2⟩ := ih seen ts0 more rest hc ls ws h hl hseen
          simp only [allOk, Bool.and_eq_true, Bool.and_eq_false_iff]
          constructor
          · intro ⟨hok, hrest⟩ f r hrun hr'
            obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
            simp only [hok, ↓reduceIte] at hs
            refine ⟨max 40 F + 1, ?_⟩
            simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
              execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
          · intro hbad hp
            by_cases hok : okTy h w .text = true
            · have hrest : allOk h ws ts0 = false := by
                rcases hbad with h1 | h1
                · rw [hok] at h1; cases h1
                · exact h1
              obtain ⟨F, hF⟩ := ih2 hrest (plain_tail hp)
              simp only [hok, ↓reduceIte] at hs
              refine ⟨max 40 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
                execList_lift hF thrown_ne_fuel (Nat.le_max_right 40 F), bind, Except.bind]
            · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hs
              exact ⟨41, by simp [execList.eq_3, hs, bind, Except.bind]⟩
        · cases hc
      · cases hc
    · rename_i q0 qs0 ts0 q1 q2 g q3 yes more hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i path' fn hr
        split at hc
        · rename_i hc'
          obtain ⟨rfl, rfl, rfl, htg, -⟩ := hc'
          cases ws with
          | nil => exact hl.elim
          | cons w ws =>
          obtain ⟨hw, hl⟩ := hl
          obtain ⟨ih1, -⟩ := ih seen ts0 more rest hc ls ws h hl hseen
          simp only [allOk, Bool.and_eq_true]
          constructor
          · intro ⟨hok, hrest⟩ f r hrun hr'
            obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
            have hs := cell_guard_stmt (h := h) (yes := yes) hr htg hw hok
            refine ⟨max 40 F + 1, ?_⟩
            simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
              execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
          · intro _ hp; simp [plainTys] at hp
        · cases hc
      · cases hc
    · rename_i q0 qs0 r0 s0 ts0 q' yes more hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i hc'
        obtain ⟨rfl, hmr, hy⟩ := hc'
        cases ws with
        | nil => exact hl.elim
        | cons w ws =>
        obtain ⟨hw, hl⟩ := hl
        obtain ⟨ih1, -⟩ := ih seen ts0 more rest hc ls ws h hl hseen
        simp only [allOk, Bool.and_eq_true]
        constructor
        · intro ⟨hok, hrest⟩ f r hrun hr'
          obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
          have hs := token_guard_stmt (h := h) (yes := yes) hmr hw hok
          refine ⟨max 40 F + 1, ?_⟩
          simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
            execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
        · intro _ hp; simp [plainTys] at hp
      · cases hc
    · rename_i q0 qs0 t ts0 st0 more _ _ _ _ _ _ _ hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i ht
        cases ws with
        | nil => exact hl.elim
        | cons w ws =>
          obtain ⟨hw, hl⟩ := hl
          have hs := guard_stmt (p := p) (path := path) ht hw h
          obtain ⟨ih1, ih2⟩ := ih seen ts0 more rest hc ls ws h hl hseen
          simp only [allOk, Bool.and_eq_true, Bool.and_eq_false_iff]
          constructor
          · intro ⟨hok, hrest⟩ f r hrun hr'
            obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
            simp only [hok, ↓reduceIte] at hs
            refine ⟨max 28 F + 1, ?_⟩
            simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 28 F),
              execList_lift hF hr' (Nat.le_max_right 28 F), bind, Except.bind]
          · intro hbad hp
            by_cases hok : okTy h w t = true
            · have hrest : allOk h ws ts0 = false := by
                rcases hbad with h1 | h1
                · rw [hok] at h1; cases h1
                · exact h1
              obtain ⟨F, hF⟩ := ih2 hrest (plain_tail hp)
              simp only [hok, ↓reduceIte] at hs
              refine ⟨max 28 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 28 F),
                execList_lift hF thrown_ne_fuel (Nat.le_max_right 28 F), bind, Except.bind]
            · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hs
              exact ⟨29, by simp [execList.eq_3, hs, bind, Except.bind]⟩
      · cases hc
    · cases hc

theorem init_den (vs : List Value) (h0 : Heap) (fuel : Nat) : ∀ (qs : List Name) (ts : List Ty) (i : Nat),
    qs.length = ts.length → allOk h0 (pad qs.length (vs.drop i)) ts = true →
    EnvDen ⟨vs, h0, fuel⟩ h0.length [] (initialSlots i qs ts) (bindParams qs (vs.drop i))
  | [], [], _, _, _ => by simp [initialSlots, bindParams]; exact .nil
  | q :: qs, t :: ts, i, hl, hok => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    cases hd : vs.drop i with
    | nil => cases t <;> simp [hd, pad, allOk, okTy] at hok
    | cons v rest =>
      rw [hd] at hok
      simp only [List.length_cons, pad, allOk, Bool.and_eq_true] at hok
      have hv : vs[i]? = some v := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      have hrest : rest = vs.drop (i + 1) := by
        have := congrArg (List.drop 1) hd
        simpa [List.drop_drop, Nat.add_comm] using this.symm
      have ih := init_den vs h0 fuel qs ts (i + 1) hl (by rw [← hrest]; exact hok.2)
      rw [← hrest] at ih
      cases t with
      | bytes =>
        refine .cons ⟨rfl, id, ?_⟩ ih
        have hk := hok.1
        cases v with
        | ref a =>
          cases ha : h0[a]? with
          | none => simp [okTy, ha] at hk
          | some o =>
            cases o with
            | bytes cs =>
              simp only [okTy, ha, decide_eq_true_eq] at hk
              have hlt : a < h0.length := by
                rcases Nat.lt_or_ge a h0.length with hl | hl
                · exact hl
                · rw [List.getElem?_eq_none hl] at ha; cases ha
              exact ⟨hv, a, cs, rfl, hlt, ha, hk⟩
            | _ => simp [okTy, ha] at hk
        | _ => simp [okTy] at hk
      | obj fs =>
        refine .cons ⟨rfl, id, ?_⟩ ih
        have hk := hok.1
        cases v with
        | ref a =>
          cases ha : h0[a]? with
          | none => simp [okTy, ha] at hk
          | some o =>
            cases o with
            | record ws =>
              simp only [okTy, ha] at hk
              have hlt : a < h0.length := by
                rcases Nat.lt_or_ge a h0.length with hl | hl
                · exact hl
                · rw [List.getElem?_eq_none hl] at ha; cases ha
              refine ⟨hv, a, ws, rfl, hlt, ha, fun k t hkt => ?_⟩
              obtain ⟨w, hw, hok'⟩ := okFields_lookup hk hkt
              exact ⟨w, hw, okScalar_ty hok'⟩
            | _ => simp [okTy, ha] at hk
        | _ => simp [okTy] at hk
      | pay vars =>
        refine .cons ⟨rfl, id, ?_⟩ ih
        have hk := hok.1
        cases v with
        | ref a =>
          cases ha : h0[a]? with
          | none => simp [okTy, ha] at hk
          | some o =>
            cases o with
            | record ws =>
              simp only [okTy, ha] at hk
              have hlt : a < h0.length := by
                rcases Nat.lt_or_ge a h0.length with hl | hl
                · exact hl
                · rw [List.getElem?_eq_none hl] at ha; cases ha
              cases htag : ws.lookup "$tag" with
              | none => simp [htag] at hk
              | some tv =>
              cases tv with
              | str n =>
                cases hfs : vars.lookup n with
                | none => simp [htag, hfs] at hk
                | some fs =>
                simp only [htag, hfs] at hk
                refine ⟨hv, a, ws, n, fs, rfl, hlt, ha, htag, hfs, fun k t hkt => ?_⟩
                obtain ⟨w, hw, hok'⟩ := okFields_lookup hk hkt
                exact ⟨w, hw, okScalar_ty hok'⟩
              | _ => simp [htag] at hk
            | _ => simp [okTy, ha] at hk
        | _ => simp [okTy] at hk
      | u32 => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | bool => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | u8 =>
        refine .cons ⟨rfl, id, by simpa [evalE] using hv, ?_⟩ ih
        have hk := hok.1
        cases v <;> simp [okTy] at hk
        simp only [hasTy, u32Max]; omega
      | i32 => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | wide => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | u64 => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | text => exact .cons ⟨rfl, id, by simpa [evalE] using hv, (okTy_iff v _ (by decide)).1 hok.1⟩ ih
      | mapToken r s =>
        have hk := hok.1
        cases v with
        | ref t =>
          refine .cons ⟨rfl, id, ?_⟩ ih
          simp only [okTy, tokenOk, Bool.and_eq_true] at hk
          obtain ⟨k1, k2⟩ := hk
          have lt : ∀ {a : Nat} {o : Obj}, h0[a]? = some o → a < h0.length := fun {a o} e => by
            rcases Nat.lt_or_ge a h0.length with hl | hl
            · exact hl
            · rw [List.getElem?_eq_none hl] at e; cases e
          cases hr : h0[r]? with
          | none => simp [hr] at k1
          | some o =>
          cases o <;> simp only [hr, Bool.false_eq_true, beq_iff_eq] at k1
          rename_i fs
          cases hs : h0[s]? with
          | none => simp [hs] at k2
          | some o =>
          cases o <;> simp only [hs, Bool.false_eq_true] at k2
          rename_i es
          cases he : es.lookup t with
          | none => simp [he] at k2
          | some x =>
          cases x <;> simp only [he, Bool.false_eq_true] at k2
          rename_i m
          cases hm : h0[m]? with
          | none => simp [hm] at k2
          | some o =>
          cases o <;> simp only [hm, Bool.false_eq_true] at k2
          rename_i en
          exact ⟨hv, t, rfl, lt hr, lt hs, ⟨fs, hr, k1⟩, es, m, en, hs, he, lt hm, hm⟩
        | _ => simp [okTy] at hk
      | cell =>
        have hk := hok.1
        refine .cons ⟨rfl, id, ?_⟩ ih
        cases v with
        | ref a =>
          cases ha : h0[a]? with
          | none => simp [okTy, ha] at hk
          | some o =>
          cases o <;> simp only [okTy, ha, Bool.false_eq_true] at hk
          rename_i fs
          cases hvl : fs.lookup "value" with
          | none => simp [hvl] at hk
          | some x =>
          cases x <;> simp only [hvl, Bool.false_eq_true] at hk
          rename_i t
          have hlt : a < h0.length := by
            rcases Nat.lt_or_ge a h0.length with hl | hl
            · exact hl
            · rw [List.getElem?_eq_none hl] at ha; cases ha
          exact ⟨hv, a, fs, t, rfl, hlt, ha, hvl⟩
        | _ => simp [okTy] at hk
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem scalarFields_eval {ps : Ctx} {base : Nat} {lv : List Value} :
    ∀ {r : SRecord} {fs : List (Name × Value)} {sfs : List (Name × SExpr)},
    FieldsDen ps base lv r fs → scalarFields r = some sfs → evalFieldsE ps lv sfs = some fs
  | [], [], sfs, .nil, h => by simp only [scalarFields, Option.some.injEq] at h; subst h; rfl
  | (k, v) :: r, (k', w) :: fs, sfs, .cons ⟨hk, hv⟩ hr, h => by
    simp only at hk; subst hk
    cases v with
    | scalar s t =>
      simp only [scalarFields, bind, Option.bind] at h
      cases hr' : scalarFields r with
      | none => simp [hr'] at h
      | some sfs' =>
        simp only [hr', pure, Option.some.injEq] at h; subst h
        simp [evalFieldsE, hv.1, scalarFields_eval hr hr', bind, Option.bind, pure]
    | str t =>
      simp only [scalarFields, bind, Option.bind] at h
      cases hr' : scalarFields r with
      | none => simp [hr'] at h
      | some sfs' =>
        simp only [hr', pure, Option.some.injEq] at h; subst h
        simp only [SVal.Den] at hv; subst hv
        simp [evalFieldsE, evalE, scalarFields_eval hr hr', bind, Option.bind, pure]
    | _ => simp [scalarFields] at h

mutual
/-- A returned value seen in the heap `h`. -/
def RValAt (h : Heap) : RVal → Value → Prop
  | .val v, w => w = v
  | .obj fs, w => ∃ a ws, w = .ref a ∧ h[a]? = some (.record ws) ∧ RValsAt h fs ws
def RValsAt (h : Heap) : RVals → List (Name × Value) → Prop
  | .nil, ws => ws = []
  | .cons k v rest, ws => ∃ w ws', ws = (k, w) :: ws' ∧ RValAt h v w ∧ RValsAt h rest ws'
end

theorem objFields_eval {ps : Ctx} {base : Nat} {lv : List Value} {sh : SHeap} {h : Heap}
    (hh : HeapDen ps base lv sh h) :
    ∀ (d : Nat) {r : SRecord} {fs : List (Name × Value)} {rf : RFields},
    FieldsDen ps base lv r fs → objFields sh d r = some rf → ∃ rv, evalRF ps lv rf = some rv ∧ RValsAt h rv fs
  | 0, _, _, _, _, hr => by simp [objFields] at hr
  | _ + 1, [], [], rf, .nil, hr => by
    simp only [objFields, Option.some.injEq] at hr; subst hr
    exact ⟨.nil, rfl, rfl⟩
  | d + 1, (k, v) :: r, (k', w) :: fs, rf, .cons ⟨hk, hv⟩ hrest, hr => by
    simp only at hk; subst hk
    cases v with
    | scalar s t =>
      simp only [objFields, bind, Option.bind] at hr
      cases h1 : objFields sh d r with
      | none => simp [h1] at hr
      | some rf' =>
        simp only [h1, pure, Option.some.injEq] at hr; subst hr
        obtain ⟨rv, e1, a1⟩ := objFields_eval hh d hrest h1
        refine ⟨.cons k (.val w) rv, ?_, w, fs, rfl, rfl, a1⟩
        simp [evalRF, evalRE, hv.1, e1, bind, Option.bind, pure]
    | ref b =>
      simp only [SVal.Den] at hv; subst hv
      simp only [objFields] at hr
      cases hb : sh.objs[b]? with
      | none => simp [hb] at hr
      | some o =>
        obtain ⟨kind, ofs⟩ := o
        cases kind with
        | dense => simp [hb] at hr
        | record =>
          simp only [hb, bind, Option.bind] at hr
          cases h1 : objFields sh d ofs with
          | none => simp [h1] at hr
          | some inner =>
          cases h2 : objFields sh d r with
          | none => simp [h1, h2] at hr
          | some rf' =>
          simp only [h1, h2, pure, Option.some.injEq] at hr; subst hr
          obtain ⟨ws, hws, hd⟩ := hh.2.1 b _ hb
          obtain ⟨iv, ie, ia⟩ := objFields_eval hh d hd h1
          obtain ⟨rv, e2, a2⟩ := objFields_eval hh d hrest h2
          refine ⟨.cons k (.obj iv) rv, ?_, _, fs, rfl, ⟨base + b, ws, rfl, by simpa [ObjectKind.make] using hws, ia⟩, a2⟩
          simp [evalRF, evalRE, ie, e2, bind, Option.bind, pure]
    | null =>
      simp only [SVal.Den] at hv; subst hv
      simp only [objFields, bind, Option.bind] at hr
      cases h1 : objFields sh d r with
      | none => simp [h1] at hr
      | some rf' =>
        simp only [h1, pure, Option.some.injEq] at hr; subst hr
        obtain ⟨rv, e1, a1⟩ := objFields_eval hh d hrest h1
        refine ⟨.cons k (.val .null) rv, ?_, .null, fs, rfl, rfl, a1⟩
        simp [evalRF, evalRE, evalE, e1, bind, Option.bind, pure]
    | str t =>
      simp only [SVal.Den] at hv; subst hv
      simp only [objFields, bind, Option.bind] at hr
      cases h1 : objFields sh d r with
      | none => simp [h1] at hr
      | some rf' =>
        simp only [h1, pure, Option.some.injEq] at hr; subst hr
        obtain ⟨rv, e1, a1⟩ := objFields_eval hh d hrest h1
        refine ⟨.cons k (.val (.str t)) rv, ?_, _, fs, rfl, rfl, a1⟩
        simp [evalRF, evalRE, evalE, e1, bind, Option.bind, pure]
    | _ => simp [objFields] at hr

/-! ## Soundness -/

/-! ## A body ending in `Array(n).fill(v)` -/

theorem fillTail_eq {body pre : List Stmt} {x : Name} {a b : Expr} (h : fillTail? body = some (pre, x, a, b)) :
    body = pre ++ [.assign (.var x) .set (.arrayFill a b), .ret (some (.var x))] := by
  unfold fillTail? at h
  split at h
  · rename_i y x' a' b' rpre hr
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      subst hxy
      have := congrArg List.reverse hr
      simp only [List.reverse_reverse, List.reverse_cons] at this
      rw [this]; simp
    · cases h
  · cases h

theorem lookup_store : ∀ {ls ls' : Locals} {x : Name} {w : Value}, store ls x w = .ok ls' → lookup ls' x = .ok w
  | [], _, _, _, h => by simp [store] at h
  | b :: rest, ls', x, w, h => by
    simp only [store] at h
    by_cases hb : (b.name == x) = true
    · rw [if_pos hb] at h
      split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h
        simp [lookup, List.find?, hb]
    · rw [if_neg hb] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases hr : store rest x w with
      | error e => simp [hr] at h
      | ok r =>
        simp only [hr, Except.ok.injEq] at h; subst h
        have := lookup_store hr
        simp only [lookup] at this ⊢
        simp only [List.find?, Bool.not_eq_true] at hb ⊢
        simp only [hb]
        exact this

theorem execList_append_next {p : Program} {path : String} {tail : List Stmt} :
    ∀ (pre : List Stmt) (f : Nat) (ls : Locals) (h : Heap) (ls' : Locals) (h' : Heap),
    execList f p path ls h pre = .ok (.next, ls', h') → ∀ g r, execList g p path ls' h' tail = r →
    r ≠ .error .fuel → ∃ F, execList F p path ls h (pre ++ tail) = r
  | [], f, ls, h, ls', h', hpre, g, r, ht, hne => by
    cases f with
    | zero => simp [execList] at hpre
    | succ f =>
      simp only [execList, Except.ok.injEq, Prod.mk.injEq] at hpre
      obtain ⟨-, rfl, rfl⟩ := hpre
      exact ⟨g, by simpa using ht⟩
  | s :: pre, f, ls, h, ls', h', hpre, g, r, ht, hne => by
    cases f with
    | zero => simp [execList] at hpre
    | succ f =>
      simp only [execList, bind, Except.bind] at hpre
      cases hs : execStmt f p path ls h s with
      | error e => simp [hs] at hpre
      | ok res =>
        obtain ⟨fl, ls1, h1⟩ := res
        simp only [hs] at hpre
        cases fl with
        | next =>
          obtain ⟨F, hF⟩ := execList_append_next pre f ls1 h1 ls' h' hpre g r ht hne
          refine ⟨max F f + 1, ?_⟩
          simp only [List.cons_append, execList, bind, Except.bind]
          rw [execStmt_lift hs ok_ne_fuel (Nat.le_max_right _ _)]
          exact execList_lift hF hne (Nat.le_max_left _ _)
        | _ => simp [pure, Except.pure] at hpre

theorem execList_append_error {p : Program} {path : String} {tail : List Stmt} :
    ∀ (pre : List Stmt) (f : Nat) (ls : Locals) (h : Heap) (er : Fault),
    execList f p path ls h pre = .error er → er ≠ .fuel → execList f p path ls h (pre ++ tail) = .error er
  | [], f, ls, h, er, hp, hne => by
    cases f with
    | zero => simp [execList] at hp; exact absurd hp.symm hne
    | succ f => simp [execList] at hp
  | s :: pre, f, ls, h, er, hp, hne => by
    cases f with
    | zero => simp [execList] at hp; exact absurd hp.symm hne
    | succ f =>
      simp only [List.cons_append, execList, bind, Except.bind] at hp ⊢
      cases hs : execStmt f p path ls h s with
      | error e => simpa [hs] using hp
      | ok res =>
        obtain ⟨fl, ls1, h1⟩ := res
        simp only [hs] at hp ⊢
        cases fl with
        | next => exact execList_append_error pre f ls1 h1 er hp hne
        | _ => simp [pure, Except.pure] at hp

theorem fill_export_sound {k : Nat} {p : Program} {path : String} {exported : Name} {tys : List Ty}
    {m : Module} {localName e : Name} {fn : Function} {rest pre : List Stmt} {x : Name} {a b : Expr}
    {T : STree Out} {tree : Tree}
    (hm : p.lookup path = some m) (hx : m.exports.find? (·.2 == exported) = some (localName, e))
    (hfn : m.function? localName = some fn) (hlen : fn.params.length = tys.length)
    (hd : distinct fn.params = true)
    (hg : checkGuards p path fn.params fn.params tys fn.body = some rest)
    (hft : fillTail? rest = some (pre, x, a, b))
    (ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ pre = some T)
    (hs : finishWith (fillLeaf x a b) T = some tree) (inputs : List Input) :
    (allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = true → ∀ fuel,
      match evalT ⟨(allocateAll [] inputs).1, (allocateAll [] inputs).2, fuel⟩ [] tree with
      | .ok v => ∃ f h, callExport f p path exported inputs = .ok (v, h)
      | .record fs => ∃ f h a, callExport f p path exported inputs = .ok (.ref a, h) ∧ h[a]? = some (.record fs)
      | .obj rv => ∃ f h w, callExport f p path exported inputs = .ok (w, h) ∧ RValAt h (.obj rv) w
      | .dense fs => ∃ f h a, callExport f p path exported inputs = .ok (.ref a, h) ∧ h[a]? = some (.dense fs)
      | .panic => ∃ f, callExport f p path exported inputs = .error .thrown
      | _ => True) ∧
    (allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = false →
      plainTys tys = true → ∃ f, callExport f p path exported inputs = .error .thrown) := by
  have hrest := fillTail_eq hft
  generalize hal : allocateAll [] inputs = al
  obtain ⟨vs, h0⟩ := al
  simp only
  have hr := resolve_local hm hfn p.length
  have hcall : ∀ f, callExport (f + 1) p path exported inputs =
      execList f p path (bindParams fn.params vs) h0 fn.body >>= finish := by
    intro f
    rw [← callFunction_body hr]
    simp [callExport, hm, hx, hal]
  have hlk := lookups_bindParams fn.params vs hd
  rw [hlen] at hlk
  obtain ⟨hgood, hbad⟩ := guards_run fn.params fn.params tys fn.body rest hg (bindParams fn.params vs) _ h0 hlk
    (bindParams_names fn.params vs)
  constructor
  · intro hok fuel
    have hden := init_den vs h0 fuel fn.params tys 0 hlen (by simpa [hlen] using hok)
    simp only [List.drop_zero] at hden
    have hsim := good ⟨vs, h0, fuel⟩ h0.length p k |>.2.2.2.2 path _ pre T ht [] (bindParams fn.params vs) h0
      ⟨hden, ⟨by simp, fun a r hr => by simp at hr, ⟨_, rfl, fun a cs _ h => h⟩⟩, rfl⟩
    have htree := finishWith_run ⟨vs, h0, fuel⟩ (fillLeaf x a b) T tree hs []
    unfold Sim at hsim
    revert hsim htree
    cases T.run ⟨vs, h0, fuel⟩ [] with
    | ok o lv' =>
      intro hsim htree
      obtain ⟨t, hl, he⟩ := htree
      rw [he]
      cases o with
      | next st =>
        obtain ⟨f, ⟨fl, ls', h'⟩, hf, rfl, hen, hh', -⟩ := hsim
        cases hlg : st.heap.log with
        | some _ => simp [fillLeaf, hlg] at hl
        | none =>
        cases hcl : st.heap.cell with
        | some _ => simp [fillLeaf, hlg, hcl] at hl
        | none =>
        simp only [fillLeaf, hlg, hcl, bind, Option.bind] at hl
        cases hxl : lookupS st.env x with
        | none => simp [hxl] at hl
        | some xv =>
        cases hxs : storeS st.env x .havoc with
        | none => simp [hxl, hxs] at hl
        | some env2 =>
        cases ha : pureE st.env st.heap a with
        | none => simp [hxl, hxs, ha] at hl
        | some va =>
        cases hb : pureE st.env st.heap b with
        | none => cases va <;> simp [hxl, hxs, ha, hb] at hl
        | some vb =>
        cases va with
        | scalar sa ta =>
          cases vb with
          | scalar sb tb =>
            cases tb <;> simp only [hxl, hxs, ha, hb, Option.some.injEq, reduceCtorEq] at hl
            subst hl
            obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound hen hh' p path a _ ha
            obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound hen hh' p path b _ hb
            obtain ⟨n, rfl, hevb, hn0, hn1⟩ := den_u32 hwb
            obtain ⟨xw, hxw, -⟩ := lookupS_sound hen hxl
            obtain ⟨ls'', hst, -⟩ := storeS_sound (w := .ref h'.length) hen (by trivial) hxs
            have ea : evalExpr (fa + fb) p path ls' h' a = .ok (wa, h') := evalExpr_lift hfa ok_ne_fuel (by omega)
            have eb : evalExpr (fa + fb) p path ls' h' b = .ok (.num n, h') := evalExpr_lift hfb ok_ne_fuel (by omega)
            have hlt : n < 4294967296 := by unfold u32Max at hn1; omega
            have htail : execList (fa + fb + 4) p path ls' h'
                [.assign (.var x) .set (.arrayFill a b), .ret (some (.var x))] =
                .ok (.ret (.ref h'.length), ls'',
                  h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
              have hlk2 := lookup_store hst
              have e1 : evalExpr (fa + fb + 1) p path ls' h' (.arrayFill a b) =
                  .ok (.ref h'.length, h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
                simp only [evalExpr, ea, eb, bind, Except.bind]
                rw [if_pos ⟨hn0, hlt⟩]
              have s1 : execStmt (fa + fb + 2) p path ls' h' (.assign (.var x) .set (.arrayFill a b)) =
                  .ok (.next, ls'', h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
                simp only [execStmt, hxw, e1, combine, hst, bind, Except.bind, pure, Except.pure]
              have s2 : execStmt (fa + fb + 2) p path ls''
                  (h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) (.ret (some (.var x))) =
                  .ok (.ret (.ref h'.length), ls'', h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
                simp only [execStmt, evalExpr, hlk2, bind, Except.bind, pure, Except.pure]
              have s1' := execStmt_lift s1 ok_ne_fuel (show fa + fb + 2 ≤ fa + fb + 3 by omega)
              simp only [execList, s1', s2, bind, Except.bind, pure, Except.pure]
            obtain ⟨F, hF⟩ := execList_append_next pre f _ _ ls' h' hf _ _ htail ok_ne_fuel
            rw [← hrest] at hF
            obtain ⟨F', hF'⟩ := hgood hok F _ hF ok_ne_fuel
            simp only [evalT, hwa.1, hevb]
            rw [if_pos ⟨hn0, hlt⟩]
            exact ⟨F' + 1, _, h'.length, by rw [hcall, hF']; rfl, by simp⟩
          | _ => simp [hxl, hxs, ha, hb] at hl
        | _ => simp [hxl, hxs, ha, hb] at hl
      | _ => simp [fillLeaf] at hl
    | panic =>
      intro hsim htree
      rw [htree]
      obtain ⟨f, hf⟩ := hsim
      have hf' := execList_append_error (tail := [.assign (.var x) .set (.arrayFill a b), .ret (some (.var x))])
        pre f _ _ _ hf (by simp)
      rw [← hrest] at hf'
      obtain ⟨F, hF⟩ := hgood hok f _ hf' thrown_ne_fuel
      exact ⟨F + 1, by rw [hcall, hF]; rfl⟩
    | stuck => intro _ htree; rw [htree]; trivial
  · intro hbad' hp
    obtain ⟨F, hF⟩ := hbad hbad' hp
    exact ⟨F + 1, by rw [hcall, hF]; rfl⟩

/-- **Soundness.** If `symExport` computes `tree`, calling the export with any
arguments throws when some argument is not of its parameter type, and
otherwise does what the tree computes (at any bound on loop iterations): it
returns the tree's value or a fresh record with the tree's fields, or throws
exactly where the tree panics. -/
theorem finishLeaf_log {v : SVal} {sh : SHeap} {n : Nat} {t : Tree} (h : finishLeaf (.ret v sh n) = some t) :
    ∃ t0 tm, finishRet (.ret v sh n) = some t0 ∧
      ((sh.log = none ∧ tm = t0) ∨ ∃ l, sh.log = some l ∧ tm = .wrote l.store l.param l.writes t0) ∧
      ((sh.cell = none ∧ t = tm) ∨ ∃ i e, sh.cell = some (i, e) ∧ t = .cell i e tm) := by
  simp only [finishLeaf, finishMap, bind, Option.bind] at h
  cases hr : finishRet (.ret v sh n) with
  | none => simp [hr] at h
  | some t0 =>
    simp only [hr] at h
    cases hl : sh.log with
    | none =>
      cases hc : sh.cell with
      | none => simp only [hl, hc, Option.some.injEq] at h; exact ⟨t0, t0, rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, h.symm⟩⟩
      | some c =>
        simp only [hl, hc, Option.some.injEq] at h
        exact ⟨t0, t0, rfl, .inl ⟨rfl, rfl⟩, .inr ⟨c.1, c.2, rfl, h.symm⟩⟩
    | some l =>
      cases hc : sh.cell with
      | none =>
        simp only [hl, hc, Option.some.injEq] at h
        exact ⟨t0, _, rfl, .inr ⟨l, rfl, rfl⟩, .inl ⟨rfl, h.symm⟩⟩
      | some c =>
        simp only [hl, hc, Option.some.injEq] at h
        exact ⟨t0, _, rfl, .inr ⟨l, rfl, rfl⟩, .inr ⟨c.1, c.2, rfl, h.symm⟩⟩

theorem finishLeaf_cases {o : Out} {t : Tree} (h : finishLeaf o = some t) :
    finishRet o = some t ∨ (∃ s i w t', t = .wrote s i w t') ∨ ∃ i e t', t = .cell i e t' := by
  cases o with
  | ret v sh n =>
    obtain ⟨t0, tm, hr, hlog, hcl⟩ := finishLeaf_log h
    rcases hcl with ⟨-, rfl⟩ | ⟨i, e, -, rfl⟩
    · rcases hlog with ⟨-, rfl⟩ | ⟨l, -, rfl⟩
      · exact .inl hr
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
    · exact .inr (.inr ⟨_, _, _, rfl⟩)
  | _ => simp [finishLeaf, finishMap, finishRet, bind, Option.bind] at h

/-- Call the function a module exports under `exported` with the values `vs`,
on the heap `h` of an instantiated program. -/
def callExportWith (fuel : Nat) (p : Program) (path : String) (exported : Name) (vs : List Value)
    (h : Heap) : Except Fault (Value × Heap) := do
  let some m := p.lookup path | .error .stuck
  let some (localName, _) := m.exports.find? (·.2 == exported) | .error .stuck
  callFunction fuel p path localName vs h

/-- Object `o` the caller had at `a`, as `h` has it after the call: unchanged,
unless `c = some (a, t)` names it as the cell argument written with `t`. -/
def CellKept (c : Option (Nat × String)) (a : Nat) (o : Obj) (h : Heap) : Prop :=
  match c with
  | none => h[a]? = some o
  | some (a', t) =>
    if a = a' then ∃ fs, o = .record fs ∧ h[a]? = some (.record (setFieldIn fs "value" (.str t)))
    else h[a]? = some o

/-- Every object of `h0` is still in `h`, except the `Map` at `m` if `w = some (m, en)`,
which now holds `en`, and the cell record `c` names, whose `value` field now holds its string. -/
def Keeps (h0 h : Heap) (w : Option (Nat × List (Value × Value))) (c : Option (Nat × String)) : Prop :=
  (∀ a o, a < h0.length → (∀ m en, w = some (m, en) → a ≠ m) → h0[a]? = some o → CellKept c a o h) ∧
  (∀ m en, w = some (m, en) → h[m]? = some (.map en))

/-- What an outcome of the tree says about a call `run` that starts on `ctx.heap`. -/
def Lands (ctx : Ctx) (run : Nat → Except Fault (Value × Heap)) (w : Option (Nat × List (Value × Value)))
    (c : Option (Nat × String)) : Outcome → Prop
  | .ok v => ∃ f h, run f = .ok (v, h) ∧ Keeps ctx.heap h w c
  | .record fs => ∃ f h a, run f = .ok (.ref a, h) ∧ h[a]? = some (.record fs) ∧ Keeps ctx.heap h w c
  | .obj rv => ∃ f h x, run f = .ok (x, h) ∧ RValAt h (.obj rv) x ∧ Keeps ctx.heap h w c
  | .dense fs => ∃ f h a, run f = .ok (.ref a, h) ∧ h[a]? = some (.dense fs) ∧ Keeps ctx.heap h w c
  | .panic => ∃ f, run f = .error .thrown
  | .wrote s i en o => ∃ m, mapRef ctx s i = some m ∧ Lands ctx run (some (m, en)) c o
  | .cell i t o => match ctx.args[i]? with
    | some (.ref a) => Lands ctx run w (some (a, t)) o
    | _ => Lands ctx run w none o
  | _ => True

theorem cellKept_map {c : Option (Nat × String)} {a : Nat} {en : List (Value × Value)} {h : Heap}
    (hk : CellKept c a (.map en) h) : h[a]? = some (.map en) := by
  unfold CellKept at hk
  split at hk
  · exact hk
  · split at hk
    · obtain ⟨_, e, _⟩ := hk; cases e
    · exact hk

theorem cellKept_none {ps : Ctx} {lv : List Value} {a : Nat} {o : Obj} {h : Heap}
    (hk : CellAt ps lv none a o h) : CellKept none a o h := hk

theorem cellKept_some {ps : Ctx} {lv : List Value} {i : Nat} {e : SExpr} {t : String} {a0 : Nat}
    (he : evalE ps lv e = some (.str t)) (hi : ps.args[i]? = some (.ref a0)) {a : Nat} {o : Obj} {h : Heap}
    (hk : CellAt ps lv (some (i, e)) a o h) : CellKept (some (a0, t)) a o h := by
  unfold CellAt at hk; dsimp only at hk
  unfold CellKept; dsimp only
  by_cases ha : a = a0
  · subst ha
    rw [if_pos hi] at hk
    obtain ⟨fs, t', ho, het, hh⟩ := hk
    rw [he] at het
    cases het
    rw [if_pos rfl]; exact ⟨fs, ho, hh⟩
  · have hne : ps.args[i]? ≠ some (.ref a) := by rw [hi]; intro e; cases e; exact ha rfl
    rw [if_neg hne] at hk; rw [if_neg ha]; exact hk

theorem cellKept_noref {ps : Ctx} {lv : List Value} {i : Nat} {e : SExpr}
    (hi : ∀ a0, ps.args[i]? ≠ some (.ref a0)) {a : Nat} {o : Obj} {h : Heap}
    (hk : CellAt ps lv (some (i, e)) a o h) : CellKept none a o h := by
  unfold CellAt at hk; dsimp only at hk; rw [if_neg (hi a)] at hk; exact hk

theorem keeps_none {ps : Ctx} {lv : List Value} {sh : SHeap} {h : Heap} {c : Option (Nat × String)}
    (hh : HeapDen ps ps.heap.length lv sh h) (hl : sh.log = none)
    (hc : ∀ a o, CellAt ps lv sh.cell a o h → CellKept c a o h) : Keeps ps.heap h none c := by
  obtain ⟨H, hH, hk⟩ := hh.2.2
  simp only [hl, callerHeap, Option.some.injEq] at hH; subst hH
  exact ⟨fun a o ha _ hs => hc a o (hk a o ha hs), fun m en h => by cases h⟩

theorem keeps_some {ps : Ctx} {lv : List Value} {sh : SHeap} {h : Heap} {l : MapLog} {c : Option (Nat × String)}
    {en : List (Value × Value)} (hh : HeapDen ps ps.heap.length lv sh h) (hl : sh.log = some l)
    (hen : mapAfter ps lv l.store l.param l.writes = some en)
    (hc : ∀ a o, CellAt ps lv sh.cell a o h → CellKept c a o h) :
    ∃ m, mapRef ps l.store l.param = some m ∧ Keeps ps.heap h (some (m, en)) c := by
  obtain ⟨H, hH, hk⟩ := hh.2.2
  simp only [hl, callerHeap, bind, Option.bind] at hH
  cases hm : mapRef ps l.store l.param with
  | none => simp [hm] at hH
  | some m =>
  simp only [hm, hen, pure, Option.some.injEq] at hH; subst hH
  have hlt : m < ps.heap.length := by
    simp only [mapAfter, mapEntries, hm, bind, Option.bind] at hen
    cases hx : ps.heap[m]? with
    | none => simp [hx] at hen
    | some o => exact (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨m, rfl, fun a o ha hne hs => ?_, fun m' en' he => ?_⟩
  · apply hc a o; apply hk a o ha
    rw [List.getElem?_set_ne (hne m en rfl).symm]; exact hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    apply cellKept_map; apply hc; apply hk m _ hlt
    simp [List.getElem?_set_self hlt]

/-- `fill_export_sound` for a call on any heap whose arguments pass the guards. -/
theorem fill_with_sound {k : Nat} {p : Program} {path : String} {exported : Name} {tys : List Ty}
    {m : Module} {localName e : Name} {fn : Function} {rest pre : List Stmt} {x : Name} {a b : Expr}
    {T : STree Out} {tree : Tree}
    (hm : p.lookup path = some m) (hx : m.exports.find? (·.2 == exported) = some (localName, e))
    (hfn : m.function? localName = some fn) (hlen : fn.params.length = tys.length)
    (hd : distinct fn.params = true)
    (hg : checkGuards p path fn.params fn.params tys fn.body = some rest)
    (hft : fillTail? rest = some (pre, x, a, b))
    (ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ pre = some T)
    (hs : finishWith (fillLeaf x a b) T = some tree) (vs : List Value) (h0 : Heap)
    (hok : allOk h0 (pad tys.length vs) tys = true) (fuel : Nat) :
    Lands ⟨vs, h0, fuel⟩ (fun f => callExportWith f p path exported vs h0) none none
      (evalT ⟨vs, h0, fuel⟩ [] tree) := by
  have hrest := fillTail_eq hft
  have hr := resolve_local hm hfn p.length
  have hcall : ∀ f, callExportWith (f + 1) p path exported vs h0 =
      execList f p path (bindParams fn.params vs) h0 fn.body >>= finish := by
    intro f
    rw [← callFunction_body hr]
    simp [callExportWith, hm, hx]
  have hlk := lookups_bindParams fn.params vs hd
  rw [hlen] at hlk
  obtain ⟨hgood, -⟩ := guards_run fn.params fn.params tys fn.body rest hg (bindParams fn.params vs) _ h0 hlk
    (bindParams_names fn.params vs)
  have hden := init_den vs h0 fuel fn.params tys 0 hlen (by simpa [hlen] using hok)
  simp only [List.drop_zero] at hden
  have hsim := good ⟨vs, h0, fuel⟩ h0.length p k |>.2.2.2.2 path _ pre T ht [] (bindParams fn.params vs) h0
    ⟨hden, ⟨by simp, fun a r hr => by simp at hr, ⟨_, rfl, fun a cs _ h => h⟩⟩, rfl⟩
  have htree := finishWith_run ⟨vs, h0, fuel⟩ (fillLeaf x a b) T tree hs []
  unfold Sim at hsim
  revert hsim htree
  cases T.run ⟨vs, h0, fuel⟩ [] with
  | ok o lv' =>
    intro hsim htree
    obtain ⟨t, hl, he⟩ := htree
    rw [he]
    cases o with
    | next st =>
      obtain ⟨f, ⟨fl, ls', h'⟩, hf, rfl, hen, hh', -⟩ := hsim
      cases hlg : st.heap.log with
      | some _ => simp [fillLeaf, hlg] at hl
      | none =>
      cases hcl : st.heap.cell with
      | some _ => simp [fillLeaf, hlg, hcl] at hl
      | none =>
      simp only [fillLeaf, hlg, hcl, bind, Option.bind] at hl
      cases hxl : lookupS st.env x with
      | none => simp [hxl] at hl
      | some xv =>
      cases hxs : storeS st.env x .havoc with
      | none => simp [hxl, hxs] at hl
      | some env2 =>
      cases ha : pureE st.env st.heap a with
      | none => simp [hxl, hxs, ha] at hl
      | some va =>
      cases hb : pureE st.env st.heap b with
      | none => cases va <;> simp [hxl, hxs, ha, hb] at hl
      | some vb =>
      cases va with
      | scalar sa ta =>
        cases vb with
        | scalar sb tb =>
          cases tb <;> simp only [hxl, hxs, ha, hb, Option.some.injEq, reduceCtorEq] at hl
          subst hl
          obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound hen hh' p path a _ ha
          obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound hen hh' p path b _ hb
          obtain ⟨n, rfl, hevb, hn0, hn1⟩ := den_u32 hwb
          obtain ⟨xw, hxw, -⟩ := lookupS_sound hen hxl
          obtain ⟨ls'', hst, -⟩ := storeS_sound (w := .ref h'.length) hen (by trivial) hxs
          have ea : evalExpr (fa + fb) p path ls' h' a = .ok (wa, h') := evalExpr_lift hfa ok_ne_fuel (by omega)
          have eb : evalExpr (fa + fb) p path ls' h' b = .ok (.num n, h') := evalExpr_lift hfb ok_ne_fuel (by omega)
          have hlt : n < 4294967296 := by unfold u32Max at hn1; omega
          have htail : execList (fa + fb + 4) p path ls' h'
              [.assign (.var x) .set (.arrayFill a b), .ret (some (.var x))] =
              .ok (.ret (.ref h'.length), ls'',
                h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
            have hlk2 := lookup_store hst
            have e1 : evalExpr (fa + fb + 1) p path ls' h' (.arrayFill a b) =
                .ok (.ref h'.length, h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
              simp only [evalExpr, ea, eb, bind, Except.bind]
              rw [if_pos ⟨hn0, hlt⟩]
            have s1 : execStmt (fa + fb + 2) p path ls' h' (.assign (.var x) .set (.arrayFill a b)) =
                .ok (.next, ls'', h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
              simp only [execStmt, hxw, e1, combine, hst, bind, Except.bind, pure, Except.pure]
            have s2 : execStmt (fa + fb + 2) p path ls''
                (h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) (.ret (some (.var x))) =
                .ok (.ret (.ref h'.length), ls'', h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))]) := by
              simp only [execStmt, evalExpr, hlk2, bind, Except.bind, pure, Except.pure]
            have s1' := execStmt_lift s1 ok_ne_fuel (show fa + fb + 2 ≤ fa + fb + 3 by omega)
            simp only [execList, s1', s2, bind, Except.bind, pure, Except.pure]
          obtain ⟨F, hF⟩ := execList_append_next pre f _ _ ls' h' hf _ _ htail ok_ne_fuel
          rw [← hrest] at hF
          obtain ⟨F', hF'⟩ := hgood hok F _ hF ok_ne_fuel
          simp only [evalT, hwa.1, hevb]
          rw [if_pos ⟨hn0, hlt⟩]
          have hk := keeps_none (c := none) hh' hlg (fun a o h => by rw [hcl] at h; exact h)
          refine ⟨F' + 1, h' ++ [.dense ((List.range n.toNat).map fun i => (toString i, wa))], h'.length,
              show callExportWith (F' + 1) p path exported vs h0 = _ by rw [hcall, hF']; rfl, by simp, ?_,
              fun m en h => by cases h⟩
          intro i o hi _ ho
          have := hk.1 i o hi (fun m en h => by cases h) ho
          simp only [CellKept] at this ⊢
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
        | _ => simp [hxl, hxs, ha, hb] at hl
      | _ => simp [hxl, hxs, ha, hb] at hl
    | _ => simp [fillLeaf] at hl
  | panic =>
    intro hsim htree
    rw [htree]
    obtain ⟨f, hf⟩ := hsim
    have hf' := execList_append_error (tail := [.assign (.var x) .set (.arrayFill a b), .ret (some (.var x))])
      pre f _ _ _ hf (by simp)
    rw [← hrest] at hf'
    obtain ⟨F, hF⟩ := hgood hok f _ hf' thrown_ne_fuel
    exact ⟨F + 1, show callExportWith (F + 1) p path exported vs h0 = _ by rw [hcall, hF]; rfl⟩
  | stuck => intro _ htree; rw [htree]; simp [Lands]

/-- An export of an instantiated program, called with values `vs` on a heap
`h0` that pass its guards: the tree's outcome is what the call returns, every
object of `h0` stays, and a `Map` the tree says was written holds the written
entries. -/
theorem symExport_with_sound {k : Nat} {p : Program} {path : String} {exported : Name} {tys : List Ty}
    {tree : Tree} (hs : symExport k p path exported tys = some tree) (vs : List Value) (h0 : Heap)
    (hok : allOk h0 (pad tys.length vs) tys = true) (fuel : Nat) :
    Lands ⟨vs, h0, fuel⟩ (fun f => callExportWith f p path exported vs h0) none none
      (evalT ⟨vs, h0, fuel⟩ [] tree) := by
  simp only [symExport, bind, Option.bind] at hs
  cases hm : p.lookup path with
  | none => simp [hm] at hs
  | some m =>
  cases hx : m.exports.find? (·.2 == exported) with
  | none => simp [hm, hx] at hs
  | some ex =>
  obtain ⟨localName, e⟩ := ex
  cases hfn : m.function? localName with
  | none => simp [hm, hx, hfn] at hs
  | some fn =>
  simp only [hm, hx, hfn] at hs
  split at hs
  · rename_i hc
    obtain ⟨hlen, hd, -⟩ := hc
    cases hg : checkGuards p path fn.params fn.params tys fn.body with
    | none => simp [hg] at hs
    | some rest =>
    cases hft : fillTail? rest with
    | some q =>
      obtain ⟨pre, x, a, b⟩ := q
      cases ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ pre with
      | none => simp [hg, hft, ht] at hs
      | some T =>
      simp only [hg, hft, ht] at hs
      exact fill_with_sound hm hx hfn hlen hd hg hft ht hs vs h0 hok fuel
    | none =>
    cases ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ rest with
    | none => simp [hg, hft, ht] at hs
    | some T =>
    simp only [hg, hft, ht] at hs
    have hr := resolve_local hm hfn p.length
    have hcall : ∀ f, callExportWith (f + 1) p path exported vs h0 =
        execList f p path (bindParams fn.params vs) h0 fn.body >>= finish := by
      intro f
      rw [← callFunction_body hr]
      simp [callExportWith, hm, hx]
    have hlk := lookups_bindParams fn.params vs hd
    rw [hlen] at hlk
    obtain ⟨hgood, -⟩ := guards_run fn.params fn.params tys fn.body rest hg (bindParams fn.params vs) _ h0 hlk
      (bindParams_names fn.params vs)
    have hden := init_den vs h0 fuel fn.params tys 0 hlen (by simpa [hlen] using hok)
    simp only [List.drop_zero] at hden
    have hsim := good ⟨vs, h0, fuel⟩ h0.length p k |>.2.2.2.2 path _ rest T ht [] (bindParams fn.params vs) h0
      ⟨hden, ⟨by simp, fun a r hr => by simp at hr, ⟨_, rfl, fun a cs _ h => h⟩⟩, rfl⟩
    have htree := finishWith_run ⟨vs, h0, fuel⟩ finishLeaf T tree hs []
    unfold Sim at hsim
    revert hsim htree
    cases T.run ⟨vs, h0, fuel⟩ [] with
    | ok a lv' =>
      intro hsim htree
      obtain ⟨t, hl, he⟩ := htree
      rw [he]
      rcases a with _ | ⟨v, sh', n'⟩ | _ | _
      · simp [finishLeaf, finishMap, finishRet, bind, Option.bind] at hl
      rotate_left
      · simp [finishLeaf, finishMap, finishRet, bind, Option.bind] at hl
      · simp [finishLeaf, finishMap, finishRet, bind, Option.bind] at hl
      obtain ⟨f, ⟨fl, ls', h'⟩, hf, w, rfl, hw, hh', -⟩ := hsim
      obtain ⟨F, hF⟩ := hgood hok f _ hf ok_ne_fuel
      have key : ∀ t0 W C, finishRet (.ret v sh' n') = some t0 → Keeps h0 h' W C →
          Lands ⟨vs, h0, fuel⟩ (fun f => callExportWith f p path exported vs h0) W C
            (evalT ⟨vs, h0, fuel⟩ lv' t0) := by
        intro t0 W C hl hk
        cases v with
        | scalar s ty =>
          simp only [finishRet, Option.some.injEq] at hl; subst hl
          simp only [evalT, hw.1, Lands]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl, hk⟩
        | ref a =>
          simp only [SVal.Den] at hw; subst hw
          simp only [finishRet] at hl
          cases hsa : sh'.objs[a]? with
          | none => simp [hsa] at hl
          | some r =>
            obtain ⟨kind, fs⟩ := r
            cases kind with
            | dense =>
              cases hsf : scalarFields fs with
              | none => simp [hsa, hsf] at hl
              | some sfs =>
                simp only [hsa, hsf, Functor.map, Option.map_some, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                simp only [evalT, scalarFields_eval h2 hsf, Lands]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, by simpa [ObjectKind.make] using h1, hk⟩
            | record =>
              cases hsf : scalarFields fs with
              | none =>
                simp only [hsa, hsf] at hl
                cases hof : objFields sh' 1000 fs with
                | none => simp [hof] at hl
                | some rf =>
                simp only [hof, Functor.map, Option.map_some, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                obtain ⟨rv, e1, a1⟩ := objFields_eval hh' 1000 h2 hof
                simp only [evalT, e1, Lands]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, ⟨_, fs', rfl, by simpa [ObjectKind.make] using h1, a1⟩,
                  hk⟩
              | some sfs =>
                simp only [hsa, hsf, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                simp only [evalT, scalarFields_eval h2 hsf, Lands]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, by simpa [ObjectKind.make] using h1, hk⟩
        | null =>
          simp only [SVal.Den] at hw; subst hw
          simp only [finishRet, Option.some.injEq] at hl; subst hl
          simp only [evalT, evalE, Lands]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl, hk⟩
        | undef =>
          simp only [SVal.Den] at hw; subst hw
          simp only [finishRet, Option.some.injEq] at hl; subst hl
          simp only [evalT, evalE, Lands]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl, hk⟩
        | _ => simp [finishRet] at hl
      obtain ⟨t0, tm, hr, hlog, hcl⟩ := finishLeaf_log hl
      have tail : ∀ C, (∀ a o, CellAt ⟨vs, h0, fuel⟩ lv' sh'.cell a o h' → CellKept C a o h') →
          Lands ⟨vs, h0, fuel⟩ (fun f => callExportWith f p path exported vs h0) none C
            (evalT ⟨vs, h0, fuel⟩ lv' tm) := by
        intro C hC
        rcases hlog with ⟨hlog, rfl⟩ | ⟨l, hlog, rfl⟩
        · exact key _ none C hr (keeps_none hh' hlog hC)
        · simp only [evalT]
          cases hma : mapAfter ⟨vs, h0, fuel⟩ lv' l.store l.param l.writes with
          | none => simp [Lands]
          | some en =>
            obtain ⟨mr, hmr, hk⟩ := keeps_some hh' hlog hma hC
            exact ⟨mr, hmr, key _ _ C hr hk⟩
      rcases hcl with ⟨hcl, rfl⟩ | ⟨i, e, hcl, rfl⟩
      · exact tail none (fun a o hk => cellKept_none (by rw [hcl] at hk; exact hk))
      · simp only [evalT]
        cases hev : evalE ⟨vs, h0, fuel⟩ lv' e with
        | none => simp [Lands]
        | some x =>
        cases x with
        | str tx =>
          simp only [Lands]
          cases hai : vs[i]? with
          | none =>
            exact tail none (fun a o hk => cellKept_noref (ps := ⟨vs, h0, fuel⟩) (i := i) (by intro a0; simp [hai]) (by rw [hcl] at hk; exact hk))
          | some x =>
          cases x with
          | ref a0 =>
            exact tail _ (fun a o hk => cellKept_some hev hai (by rw [hcl] at hk; exact hk))
          | _ =>
            exact tail none (fun a o hk => cellKept_noref (ps := ⟨vs, h0, fuel⟩) (i := i) (by intro a0; simp [hai]) (by rw [hcl] at hk; exact hk))
        | _ => simp [Lands]
    | panic =>
      intro hsim htree
      rw [htree]
      obtain ⟨f, hf⟩ := hsim
      obtain ⟨F, hF⟩ := hgood hok f _ hf thrown_ne_fuel
      exact ⟨F + 1, show callExportWith (F + 1) p path exported vs h0 = _ by rw [hcall, hF]; rfl⟩
    | stuck => intro _ htree; rw [htree]; simp [Lands]
  · simp at hs

theorem symExport_sound {k : Nat} {p : Program} {path : String} {exported : Name} {tys : List Ty}
    {tree : Tree} (hs : symExport k p path exported tys = some tree) (inputs : List Input) :
    (allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = true → ∀ fuel,
      match evalT ⟨(allocateAll [] inputs).1, (allocateAll [] inputs).2, fuel⟩ [] tree with
      | .ok v => ∃ f h, callExport f p path exported inputs = .ok (v, h)
      | .record fs => ∃ f h a, callExport f p path exported inputs = .ok (.ref a, h) ∧ h[a]? = some (.record fs)
      | .obj rv => ∃ f h w, callExport f p path exported inputs = .ok (w, h) ∧ RValAt h (.obj rv) w
      | .dense fs => ∃ f h a, callExport f p path exported inputs = .ok (.ref a, h) ∧ h[a]? = some (.dense fs)
      | .panic => ∃ f, callExport f p path exported inputs = .error .thrown
      | _ => True) ∧
    (allOk (allocateAll [] inputs).2 (pad tys.length (allocateAll [] inputs).1) tys = false →
      plainTys tys = true → ∃ f, callExport f p path exported inputs = .error .thrown) := by
  simp only [symExport, bind, Option.bind] at hs
  cases hm : p.lookup path with
  | none => simp [hm] at hs
  | some m =>
  cases hx : m.exports.find? (·.2 == exported) with
  | none => simp [hm, hx] at hs
  | some ex =>
  obtain ⟨localName, e⟩ := ex
  cases hfn : m.function? localName with
  | none => simp [hm, hx, hfn] at hs
  | some fn =>
  simp only [hm, hx, hfn] at hs
  split at hs
  · rename_i hc
    obtain ⟨hlen, hd, -⟩ := hc
    cases hg : checkGuards p path fn.params fn.params tys fn.body with
    | none => simp [hg] at hs
    | some rest =>
    cases hft : fillTail? rest with
    | some q =>
      obtain ⟨pre, x, a, b⟩ := q
      cases ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ pre with
      | none => simp [hg, hft, ht] at hs
      | some T =>
      simp only [hg, hft, ht] at hs
      exact fill_export_sound hm hx hfn hlen hd hg hft ht hs inputs
    | none =>
    cases ht : symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ rest with
    | none => simp [hg, hft, ht] at hs
    | some T =>
    simp only [hg, hft, ht] at hs
    generalize hal : allocateAll [] inputs = al
    obtain ⟨vs, h0⟩ := al
    simp only
    have hr := resolve_local hm hfn p.length
    have hcall : ∀ f, callExport (f + 1) p path exported inputs =
        execList f p path (bindParams fn.params vs) h0 fn.body >>= finish := by
      intro f
      rw [← callFunction_body hr]
      simp [callExport, hm, hx, hal]
    have hlk := lookups_bindParams fn.params vs hd
    rw [hlen] at hlk
    obtain ⟨hgood, hbad⟩ := guards_run fn.params fn.params tys fn.body rest hg (bindParams fn.params vs) _ h0 hlk
      (bindParams_names fn.params vs)
    constructor
    · intro hok fuel
      have hden := init_den vs h0 fuel fn.params tys 0 hlen (by simpa [hlen] using hok)
      simp only [List.drop_zero] at hden
      have hsim := good ⟨vs, h0, fuel⟩ h0.length p k |>.2.2.2.2 path _ rest T ht [] (bindParams fn.params vs) h0
        ⟨hden, ⟨by simp, fun a r hr => by simp at hr, ⟨_, rfl, fun a cs _ h => h⟩⟩, rfl⟩
      have htree := finishWith_run ⟨vs, h0, fuel⟩ finishLeaf T tree hs []
      unfold Sim at hsim
      revert hsim htree
      cases T.run ⟨vs, h0, fuel⟩ [] with
      | ok a lv' =>
        intro hsim htree
        obtain ⟨t, hl, he⟩ := htree
        rw [he]
        rcases finishLeaf_cases hl with hl | ⟨s, i, w, t', rfl⟩ | ⟨i, e, t', rfl⟩
        rotate_left
        · simp only [evalT]
          cases mapAfter _ lv' s i w <;> trivial
        · simp only [evalT]
          cases evalE _ lv' e with
          | none => trivial
          | some x => cases x <;> trivial
        rcases a with _ | ⟨v, sh', n'⟩ | _ | _ <;> simp only [finishRet] at hl <;> try cases hl
        obtain ⟨f, ⟨fl, ls', h'⟩, hf, w, rfl, hw, hh', -⟩ := hsim
        obtain ⟨F, hF⟩ := hgood hok f _ hf ok_ne_fuel
        cases v with
        | scalar s ty =>
          simp only [Option.some.injEq] at hl; subst hl
          simp only [evalT, hw.1]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl⟩
        | ref a =>
          simp only [SVal.Den] at hw; subst hw
          cases hsa : sh'.objs[a]? with
          | none => simp [hsa] at hl
          | some r =>
            obtain ⟨kind, fs⟩ := r
            cases kind with
            | dense =>
              cases hsf : scalarFields fs with
              | none => simp [hsa, hsf] at hl
              | some sfs =>
                simp only [hsa, hsf, Functor.map, Option.map_some, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                simp only [evalT, scalarFields_eval h2 hsf]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, by simpa [ObjectKind.make] using h1⟩
            | record =>
              cases hsf : scalarFields fs with
              | none =>
                simp only [hsa, hsf] at hl
                cases hof : objFields sh' 1000 fs with
                | none => simp [hof] at hl
                | some rf =>
                simp only [hof, Functor.map, Option.map_some, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                obtain ⟨rv, e1, a1⟩ := objFields_eval hh' 1000 h2 hof
                simp only [evalT, e1]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, _, fs', rfl, by simpa [ObjectKind.make] using h1, a1⟩
              | some sfs =>
                simp only [hsa, hsf, Option.some.injEq] at hl; subst hl
                obtain ⟨fs', h1, h2⟩ := hh'.2.1 a _ hsa
                simp only [evalT, scalarFields_eval h2 hsf]
                exact ⟨F + 1, h', _, by rw [hcall, hF]; rfl, by simpa [ObjectKind.make] using h1⟩
        | null =>
          simp only [SVal.Den] at hw; subst hw
          simp only [Option.some.injEq] at hl; subst hl
          simp only [evalT, evalE]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl⟩
        | undef =>
          simp only [SVal.Den] at hw; subst hw
          simp only [Option.some.injEq] at hl; subst hl
          simp only [evalT, evalE]
          exact ⟨F + 1, h', by rw [hcall, hF]; rfl⟩
        | _ => simp at hl
      | panic =>
        intro hsim htree
        rw [htree]
        obtain ⟨f, hf⟩ := hsim
        obtain ⟨F, hF⟩ := hgood hok f _ hf thrown_ne_fuel
        exact ⟨F + 1, by rw [hcall, hF]; rfl⟩
      | stuck => intro _ htree; rw [htree]; trivial
    · intro hbad' hp
      obtain ⟨F, hF⟩ := hbad hbad' hp
      exact ⟨F + 1, by rw [hcall, hF]; rfl⟩
  · cases hs

/-- The interpreter's answer for an export is the same at every larger fuel. -/
theorem callExport_lift {f g : Nat} {p : Program} {path : String} {exported : Name} {inputs : List Input}
    {r : Except Fault (Value × Heap)} (run : callExport f p path exported inputs = r) (ne : r ≠ .error .fuel)
    (le : f ≤ g) : callExport g p path exported inputs = r := by
  unfold callExport at run ⊢
  cases hm : p.lookup path with
  | none => simp [hm] at run ⊢; exact run
  | some m =>
    cases hx : m.exports.find? (·.2 == exported) with
    | none => simp [hm, hx] at run ⊢; exact run
    | some ex =>
      simp only [hm, hx] at run ⊢
      exact callFunction_lift run ne le

end JsCore.Sym
