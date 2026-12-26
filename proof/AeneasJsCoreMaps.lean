import JsCoreSymSound
import AeneasCalls
import AeneasJsCoreRead
import AeneasTextMap

/-!
# Rust `BTreeMap<String, u32>` functions against their JavaScript

A function that takes `&mut BTreeMap<String, u32>` returns, in Aeneas, its
result paired with the map after the call. The emitted JavaScript instead
takes a token for a `Map` held in a `WeakMap` and writes that `Map` in place
(`$maps.u32.get(t)`, `.has`, `.size`, `$mapInsert`). The symbolic executor
reads such an export into a tree whose leaves say which writes the path made
(`Tree.wrote`).

`chk` relates an Aeneas tree of map steps (`contains_key`, `len`, `insert`),
`&str`-to-`String` copies, `u32` additions, Boolean branches and pairs to that
tree. `chk_sound` is proved once: where the Rust function returns
`(r, map')`, the JavaScript returns `r` and its `Map` holds the entries of
`map'` (in the same order); where it fails (only a `u32` overflow is
possible), the JavaScript throws.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace AeneasJsCoreMaps
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym

abbrev AValue := AeneasScalar.Value

/-! ## Keys -/

/-- The UTF-8 bytes of a `String`. -/
def keyBytes (k : String) : List Nat := k.toByteArray.toList.map UInt8.toNat

theorem list_bytes (bs : ByteArray) : bs.toList = bs.data.toList := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      have hi : i < bs.data.size := h
      rw [ih, List.drop_eq_getElem_cons (by simpa using hi : i < bs.data.toList.length)]
      have read : bs.get! i = bs.data[i] := by
        cases bs
        simp_all only [ByteArray.get!, getElem!_pos]
      simp [read]
    | case2 i r h =>
      have hi : bs.data.size ≤ i := Nat.le_of_not_gt h
      rw [List.drop_eq_nil_of_le (by simpa using hi)]
      simp
  unfold ByteArray.toList
  simpa using loop 0 []

theorem keyBytes_inj {a b : String} (h : keyBytes a = keyBytes b) : a = b := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [← list_bytes, ← list_bytes]
  exact List.map_injective_iff.mpr (fun x y hxy => UInt8.toNat_inj.mp hxy) h

theorem compareString_ok (a b : String) :
    AeneasTextMap.compareString a b = .ok (AeneasTextMap.compareBytes (keyBytes a) (keyBytes b)) := rfl

theorem compareString_eq (a b : String) :
    AeneasTextMap.compareBytes (keyBytes a) (keyBytes b) = .eq ↔ a = b := by
  rw [AeneasTextMap.compareBytes_eq]
  exact ⟨keyBytes_inj, fun h => h ▸ rfl⟩

/-- A borrowed `str` holding the UTF-8 bytes of `s`. -/
theorem strBytes_decode {v : Str} {s : String} (h : AeneasBorrowedText.decode v = some s) :
    AeneasTextMap.strBytes v = keyBytes s := by
  have hb := AeneasBorrowedText.decode_exact h
  simp only [AeneasTextMap.strBytes, keyBytes, hb, AeneasBorrowedText.bytes, list_bytes, Array.toList_map,
    List.map_map]
  apply List.map_congr_left
  intro x _
  have := x.hBounds
  simp [UScalarTy.numBits] at this
  simp [Nat.mod_eq_of_lt this]

theorem strBytes_toStr (k : String) (hk : k.toByteArray.size ≤ U32.max) :
    AeneasTextMap.strBytes (toStr k hk) = keyBytes k := by
  simp only [AeneasTextMap.strBytes, keyBytes]
  exact AeneasBorrowedText.toStr_values k hk

/-! ## Maps -/

/-- How JavaScript holds the entries of a `BTreeMap<String, u32>`. -/
def encMap (en : List (String × U32)) : List (Value × Value) :=
  en.map fun (k, x) => (.str k, .num x.val)

/-- Every key fits a borrowed `str` (the model's `Borrow<str>` refuses longer keys). -/
def SmallKeys (en : List (String × U32)) : Prop := ∀ k x, (k, x) ∈ en → k.toByteArray.size ≤ U32.max

theorem lookup_encMap (s : String) : ∀ en : List (String × U32),
    (encMap en).lookup (.str s) = (en.lookup s).map fun x => Value.num x.val
  | [] => rfl
  | (k, x) :: rest => by
    have ih := lookup_encMap s rest
    by_cases h : s = k
    · subst h; simp [encMap, List.lookup]
    · have h' : (Value.str s == Value.str k) = false := by simp [h]
      have h'' : (s == k) = false := by simp [h]
      simp only [encMap, List.map_cons, List.lookup, h', h''] at ih ⊢
      exact ih

theorem borrow_ok {k : String} (hk : k.toByteArray.size ≤ U32.max) :
    AeneasTextMap.borrowString k = .ok (toStr k hk) := by
  simp only [AeneasTextMap.borrowString, dite_eq_left hk]

theorem find_spec {v : Str} {s : String} (hv : AeneasBorrowedText.decode v = some s) :
    ∀ en : List (String × U32), SmallKeys en →
    AeneasTextMap.find AeneasTextMap.borrowString AeneasTextMap.compareStr v en = .ok (en.lookup s)
  | [], _ => by simp [AeneasTextMap.find]
  | (k, x) :: rest, hs => by
    have hk : k.toByteArray.size ≤ U32.max := hs k x (by simp)
    have ih := find_spec hv rest (fun k' x' h => hs k' x' (by simp [h]))
    simp only [AeneasTextMap.find, borrow_ok hk, bind_ok, AeneasTextMap.compareStr, strBytes_toStr,
      strBytes_decode hv]
    by_cases h : k = s
    · subst h
      have : AeneasTextMap.compareBytes (keyBytes k) (keyBytes k) = .eq := (compareString_eq k k).mpr rfl
      simp [this, List.lookup]
    · have hne : AeneasTextMap.compareBytes (keyBytes k) (keyBytes s) ≠ .eq :=
        fun e => h ((compareString_eq k s).mp e)
      have h' : (s == k) = false := by simp [Ne.symm h]
      simp only [hne, ite_false, List.lookup, h']
      exact ih

theorem containsKey_spec {v : Str} {s : String} (hv : AeneasBorrowedText.decode v = some s)
    (en : List (String × U32)) (hs : SmallKeys en) :
    AeneasTextMap.containsKey AeneasTextMap.borrowString AeneasTextMap.compareStr en v =
      .ok ((en.lookup s).isSome) := by
  simp only [AeneasTextMap.containsKey, find_spec hv en hs, bind_ok]

/-- `insert` keeps the first equal key in place and replaces its value, as
`Map.prototype.set` does. -/
theorem insertIn_spec (key : String) (y : U32) (hk : key.toByteArray.size ≤ U32.max) :
    ∀ en : List (String × U32), SmallKeys en →
    ∃ en', AeneasTextMap.insertIn AeneasTextMap.compareString key y en = .ok (en.lookup key, en') ∧
      encMap en' = setEntry (encMap en) (.str key) (.num y.val) ∧ SmallKeys en'
  | [], _ => ⟨[(key, y)], rfl, rfl, fun k x h => by simp at h; rw [h.1]; exact hk⟩
  | (k, x) :: rest, hs => by
    obtain ⟨r, hr, he, hsr⟩ := insertIn_spec key y hk rest (fun k' x' h => hs k' x' (by simp [h]))
    by_cases h : k = key
    · subst h
      have : AeneasTextMap.compareBytes (keyBytes k) (keyBytes k) = .eq := (compareString_eq k k).mpr rfl
      refine ⟨(k, y) :: rest, ?_, ?_, ?_⟩
      · simp [AeneasTextMap.insertIn, compareString_ok, this, List.lookup]
      · simp [encMap, setEntry]
      · intro k' x' hm
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, -⟩ | hm
        · exact hk
        · exact hs k' x' (by simp [hm])
    · have hne : AeneasTextMap.compareBytes (keyBytes k) (keyBytes key) ≠ .eq :=
        fun e => h ((compareString_eq k key).mp e)
      have h' : (key == k) = false := by simp [Ne.symm h]
      have h'' : (Value.str k == Value.str key) = false := by simp [h]
      refine ⟨(k, x) :: r, ?_, ?_, ?_⟩
      · simp only [AeneasTextMap.insertIn, compareString_ok, bind_ok, hne, ite_false, hr,
          List.lookup, h']
      · simp only [encMap, List.map_cons, setEntry, h'', ite_false, Bool.false_eq_true] at he ⊢
        rw [he]
      · intro k' x' hm
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, -⟩ | hm
        · exact hs k' x (by simp)
        · exact hsr k' x' hm

/-! ## The checker -/

abbrev AExpr := AeneasScalar.ScalarExpr
abbrev ATree := AeneasScalar.Tree

/-- The Rust type of a value JavaScript holds in an expression. -/
inductive MTy where
  | u32 | usize | bool | str | string
  deriving DecidableEq, Repr

/-- What an Aeneas value is on the JavaScript side. -/
inductive MEnt where
  /-- The value of a JavaScript expression. -/
  | js (e : SExpr) (ty : MTy)
  /-- The map argument after the writes `w` (pairs of locals: key, value). -/
  | tmap (w : List (Nat × Nat))
  /-- A pair (a Rust tuple, record `id`). -/
  | pair (id : Nat) (a b : MEnt)
  /-- `None : Option<u32>`, which JavaScript returns as `null`. -/
  | none_
  /-- `Some(x) : Option<u32>`, `x` the value of `e`. -/
  | some_ (e : SExpr)
  deriving DecidableEq, Repr

section
variable (S I : Nat) (penv : List MEnt)

def readM (env : List MEnt) : AExpr → Option MEnt
  | .param i => penv[i]?
  | .local i => env[i]?
  | .literal v => some (.js (.lit v.val) .u32)
  | .boolean b => some (.js (.boolean b) .bool)
  | .cast .u32 x => match readM env x with
    | some (.js e .usize) => some (.js e .u32)
    | some (.js e .u32) => some (.js e .u32)
    | _ => none
  | .record id [a, b] => match readM env a, readM env b with
    | some x, some y => some (.pair id x y)
    | _, _ => none
  | .field id 0 x => match readM env x with
    | some (.pair id' a _) => if id = id' then some a else none
    | _ => none
  | .field id 1 x => match readM env x with
    | some (.pair id' _ b) => if id = id' then some b else none
    | _ => none
  | _ => none

/-- JavaScript returns the Rust result `r`. -/
def resOk : MEnt → Tree → Bool
  | .js e .u32, .ret e' => e == e'
  | .none_, .ret .null => true
  | .some_ e, .record [("value", e')] => e == e'
  | _, _ => false

/-- A Rust function returning `(r, map)`: JavaScript returns `r`, after the map's writes. -/
def leafOk : MEnt → Tree → Bool
  | .pair _ r (.tmap []), t => resOk r t
  | .pair _ r (.tmap w), .wrote s i w' t => s == S && i == I && w == w' && resOk r t
  | _, _ => false

/-- `map.insert(key, x)`, which JavaScript's `$mapInsert` runs as: copy the key
and value, look the old value up, then set (the write is logged on the leaf). -/
def insertOk (env : List MEnt) (n : Nat) (m k x : AExpr) (T : Tree) (K : MEnt → Nat → Tree → Bool) : Bool :=
  match readM penv env m, readM penv env k, readM penv env x, T with
  | some (.tmap w), some (.js ke .string), some (.js xe .u32),
    .let_ ke' (.let_ xe' (.branch (.atom (.mapHas s i w1 (.local j)))
      (.let_ (.mapGet s2 i2 w2 (.local j2)) T1) T2)) =>
      ke == ke' && xe == xe' && s == S && i == I && s2 == S && i2 == I && w1 == w && w2 == w &&
      j == n && j2 == n &&
      K (.some_ (.local (n + 2))) (n + 3) T1 && K .none_ (n + 2) T2
  | _, _, _, _ => false

/-- One Rust step bound as the next local; `K` checks the rest with its meaning. -/
def step (env : List MEnt) (n : Nat) : ATree → Tree → (MEnt → Nat → Tree → Bool) → Bool
  | .ret e, T, K => match readM penv env e with
    | some m => K m n T
    | none => false
  | .text .toOwned x, T, K => match readM penv env x with
    | some (.js e .str) => K (.js e .string) n T
    | _ => false
  | .mapContains m k, T, K => match readM penv env m, readM penv env k with
    | some (.tmap w), some (.js e .str) => K (.js (.mapHas S I w e) .bool) n T
    | _, _ => false
  | .mapLen m, .let_ (.mapSize s i []) T, K =>
    readM penv env m == some (.tmap []) && s == S && i == I && K (.js (.local n) .usize) (n + 1) T
  | .add a b, .bind .add ea eb T, K => match readM penv env a, readM penv env b with
    | some (.js ea' .u32), some (.js eb' .u32) =>
      ea == ea' && eb == eb' && K (.js (.local n) .u32) (n + 1) T
    | _, _ => false
  | .mapInsert pid m k x, T, K => insertOk S I penv env n m k x T fun o n' T' => K (.pair pid o (.tmap (match readM penv env m with
      | some (.tmap w) => w ++ [(n, n + 1)]
      | _ => []))) n' T'
  | _, _, _ => false

def chk : List MEnt → Nat → ATree → Tree → Bool
  | env, _, .ret e, T => match readM penv env e with
    | some m => leafOk S I m T
    | none => false
  | env, n, .mapInsert pid m k x, T => step S I penv env n (.mapInsert pid m k x) T fun o _ T' => leafOk S I o T'
  | env, n, .branch (.atom c) yes no, .branch (.atom c') yes' no' =>
    readM penv env c == some (.js c' .bool) && chk env n yes yes' && chk env n no no'
  | env, n, .bind _ v body, T => step S I penv env n v T fun o n' T' => chk (env ++ [o]) n' body T'
  | _, _, _, _ => false

end

/-! ## What the checker's entries mean -/

section
variable (ctx : Ctx) (S I : Nat)

/-- `m` describes the Aeneas value `v`, with JavaScript's locals `lv`. -/
def Rel (lv : List Value) : MEnt → AValue → Prop
  | .js e .u32, .uint x => evalE ctx lv e = some (.num x.val)
  | .js e .usize, .usize x => evalE ctx lv e = some (.num x.val) ∧ x.val ≤ U32.max
  | .js e .bool, .boolean b => evalE ctx lv e = some (.bool b)
  | .js e .str, .str v => ∃ s, evalE ctx lv e = some (.str s) ∧ AeneasBorrowedText.decode v = some s ∧
      s.toByteArray.size ≤ U32.max
  | .js e .string, .string s => evalE ctx lv e = some (.str s) ∧ s.toByteArray.size ≤ U32.max
  | .tmap w, .textMap en => mapAfter ctx lv S I w = some (encMap en) ∧ SmallKeys en ∧
      (w = [] → en.length ≤ U32.max)
  | .pair id a b, .record id' [x, y] => id = id' ∧ Rel lv a x ∧ Rel lv b y
  | .none_, .optNone => True
  | .some_ e, .optSome (.uint x) => evalE ctx lv e = some (.num x.val)
  | _, _ => False

/-- Entries and values agree pointwise. -/
def Agree (lv : List Value) (env : List MEnt) (L : List AValue) : Prop :=
  env.length = L.length ∧ ∀ (i : Nat) m v, env[i]? = some m → L[i]? = some v → Rel ctx S I lv m v

theorem rel_append (lv more : List Value) (m : MEnt) : ∀ (v : AValue),
    Rel ctx S I lv m v → Rel ctx S I (lv ++ more) m v := by
  induction m with
  | js e ty =>
    intro v h
    cases ty <;> cases v <;> simp only [Rel] at h ⊢
    all_goals first
      | exact evalE_append ctx lv more e _ h
      | exact ⟨evalE_append ctx lv more e _ h.1, h.2⟩
      | (obtain ⟨s, h1, h2, h3⟩ := h; exact ⟨s, evalE_append ctx lv more e _ h1, h2, h3⟩)
  | tmap w =>
    intro v h
    cases v <;> simp only [Rel] at h ⊢
    exact ⟨mapAfter_append ctx lv more S I w _ h.1, h.2.1, h.2.2⟩
  | pair id a b iha ihb =>
    intro v h
    cases v <;> (try simp only [Rel] at h)
    rename_i id' fs
    rcases fs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [Rel] at h ⊢
    exact ⟨h.1, iha x h.2.1, ihb y h.2.2⟩
  | none_ => intro v h; cases v <;> simp only [Rel] at h ⊢
  | some_ e =>
    intro v h
    cases v <;> (try simp only [Rel] at h)
    rename_i x
    cases x <;> simp only [Rel] at h ⊢
    exact evalE_append ctx lv more e _ h

theorem agree_append {lv : List Value} {env : List MEnt} {L : List AValue} (more : List Value)
    (h : Agree ctx S I lv env L) : Agree ctx S I (lv ++ more) env L :=
  ⟨h.1, fun i m v hm hv => rel_append ctx S I lv more m v (h.2 i m v hm hv)⟩

theorem agree_push {lv : List Value} {env : List MEnt} {L : List AValue} {m : MEnt} {v : AValue}
    (h : Agree ctx S I lv env L) (hm : Rel ctx S I lv m v) : Agree ctx S I lv (env ++ [m]) (L ++ [v]) := by
  refine ⟨by simp [h.1], fun i m' v' hm' hv' => ?_⟩
  rcases Nat.lt_or_ge i env.length with hi | hi
  · rw [List.getElem?_append_left hi] at hm'
    rw [List.getElem?_append_left (h.1 ▸ hi)] at hv'
    exact h.2 i m' v' hm' hv'
  · rw [List.getElem?_append_right hi] at hm'
    rw [List.getElem?_append_right (h.1 ▸ hi)] at hv'
    rw [h.1] at hm'
    cases hk : i - L.length with
    | zero => simp [hk] at hm' hv'; subst hm'; subst hv'; exact hm
    | succ k => simp [hk] at hm'

theorem readM_sound {penv env : List MEnt} {P L : List AValue} {lv : List Value}
    (hp : Agree ctx S I lv penv P) (he : Agree ctx S I lv env L) (e : AExpr) :
    ∀ m, readM penv env e = some m → ∃ v, AeneasScalar.evalExpr P L e = some v ∧ Rel ctx S I lv m v := by
  fun_induction readM penv env e with
  | case1 i =>
    intro m h
    have hi : i < P.length := by
      rcases Nat.lt_or_ge i penv.length with hi | hi
      · exact hp.1 ▸ hi
      · rw [List.getElem?_eq_none hi] at h; cases h
    obtain ⟨v, hv⟩ : ∃ v, P[i]? = some v := ⟨P[i], List.getElem?_eq_getElem hi⟩
    exact ⟨v, by simp [AeneasScalar.evalExpr, hv], hp.2 i m v h hv⟩
  | case2 i =>
    intro m h
    have hi : i < L.length := by
      rcases Nat.lt_or_ge i env.length with hi | hi
      · exact he.1 ▸ hi
      · rw [List.getElem?_eq_none hi] at h; cases h
    obtain ⟨v, hv⟩ : ∃ v, L[i]? = some v := ⟨L[i], List.getElem?_eq_getElem hi⟩
    exact ⟨v, by simp [AeneasScalar.evalExpr, hv], he.2 i m v h hv⟩
  | case3 v =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    refine ⟨_, by simp [AeneasScalar.evalExpr]; rfl, ?_⟩
    simp only [Rel, evalE, U32.ofNatCore]
    have := v.isLt
    simp [u32Max]; omega
  | case4 b =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    exact ⟨_, by simp [AeneasScalar.evalExpr]; rfl, by simp [Rel, evalE]⟩
  | case5 x e hx ih =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨v, hv, hr⟩ := ih _ hx
    cases v <;> simp only [Rel] at hr
    rename_i u
    refine ⟨.uint (UScalar.cast .U32 u), by simp [AeneasScalar.evalExpr, hv, AeneasScalar.castValue], ?_⟩
    simp only [Rel]
    rw [AeneasJsCoreRead.cast_u32_usize_val u (by have := hr.2; rw [U32.max_eq] at this; simp only [u32Max]; omega)]
    exact hr.1
  | case6 x e hx ih =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨v, hv, hr⟩ := ih _ hx
    cases v <;> simp only [Rel] at hr
    rename_i u
    refine ⟨.uint (UScalar.cast .U32 u), by simp [AeneasScalar.evalExpr, hv, AeneasScalar.castValue], ?_⟩
    simp only [Rel, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (by have := u.hBounds; simpa using this)]
    exact hr
  | case8 id a b x y hb ha iha ihb =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨va, hva, hra⟩ := iha _ ha
    obtain ⟨vb, hvb, hrb⟩ := ihb _ hb
    exact ⟨.record id [va, vb], by simp [AeneasScalar.evalExpr, hva, hvb], ⟨rfl, hra, hrb⟩⟩
  | case10 x id a b hx ih =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨v, hv, hr⟩ := ih _ hx
    cases v <;> (try simp only [Rel] at hr)
    rename_i id'' fs
    rcases fs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [Rel] at hr
    obtain ⟨rfl, h1, -⟩ := hr
    exact ⟨x, by simp [AeneasScalar.evalExpr, hv], h1⟩
  | case13 x id a b hx ih =>
    intro m h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨v, hv, hr⟩ := ih _ hx
    cases v <;> (try simp only [Rel] at hr)
    rename_i id'' fs
    rcases fs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [Rel] at hr
    obtain ⟨rfl, -, h2⟩ := hr
    exact ⟨y, by simp [AeneasScalar.evalExpr, hv], h2⟩
  | _ => intro m h; cases h

/-- JavaScript's result for the Rust result `x`. -/
def ResOut : AValue → Outcome → Prop
  | .uint x, o => o = .ok (.num x.val)
  | .optNone, o => o = .ok .null
  | .optSome (.uint x), o => o = .record [("value", .num x.val)]
  | _, _ => False

/-- The Rust function returned `(x, map)`: JavaScript returns `x`, and the
written map holds `map` (or, where nothing was written, the map already did). -/
def MapOut (v : AValue) (O : Outcome) : Prop :=
  match v with
  | .record _ [x, .textMap en] =>
    (∃ o, O = .wrote S I (encMap en) o ∧ ResOut x o) ∨ (mapEntries ctx S I = some (encMap en) ∧ ResOut x O)
  | _ => False

/-- Rust's result and JavaScript's outcome agree: a return returns the same, and
a failure other than an ill-typed step (`undef`) is a JavaScript throw. -/
def Good (r : Result AValue) (O : Outcome) : Prop :=
  (∃ v, r = .ok v ∧ MapOut ctx S I v O) ∨ (∃ e, r = .fail e ∧ (e = .undef ∨ O = .panic))

theorem resOk_sound {lv : List Value} {m : MEnt} {v : AValue} (hr : Rel ctx S I lv m v) {T : Tree}
    (h : resOk m T = true) : ResOut v (evalT ctx lv T) := by
  unfold resOk at h
  split at h
  · rename_i e e'
    have he : e = e' := by simpa using h
    subst he
    cases v <;> simp only [Rel] at hr
    simp [ResOut, evalT, hr]
  · cases v <;> simp only [Rel] at hr
    simp [ResOut, evalT, evalE]
  · rename_i e e'
    have he : e = e' := by simpa using h
    subst he
    cases v <;> (try simp only [Rel] at hr)
    rename_i x
    cases x <;> simp only [Rel] at hr
    simp [ResOut, evalT, evalFieldsE, hr]
  · cases h

theorem mapAfter_nil (lv : List Value) : mapAfter ctx lv S I [] = mapEntries ctx S I := by
  unfold mapAfter
  cases mapEntries ctx S I <;> rfl

theorem leafOk_sound {lv : List Value} {m : MEnt} {v : AValue} (hr : Rel ctx S I lv m v) {T : Tree}
    (h : leafOk S I m T = true) : MapOut ctx S I v (evalT ctx lv T) := by
  unfold leafOk at h
  split at h
  · rename_i id r
    cases v <;> (try simp only [Rel] at hr)
    rename_i id' fs
    rcases fs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [Rel] at hr
    obtain ⟨-, h1, h2⟩ := hr
    cases y <;> simp only [Rel] at h2
    rename_i en
    refine .inr ⟨?_, resOk_sound ctx S I h1 h⟩
    rw [← mapAfter_nil ctx S I lv]; exact h2.1
  · rename_i id r w s i w' t hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hs, hi⟩, hw'⟩, hres⟩ := h
    subst s; subst i; subst w'
    cases v <;> (try simp only [Rel] at hr)
    rename_i id' fs
    rcases fs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [Rel] at hr
    obtain ⟨-, h1, h2⟩ := hr
    cases y <;> simp only [Rel] at h2
    rename_i en
    refine .inl ⟨evalT ctx lv t, ?_, resOk_sound ctx S I h1 hres⟩
    simp [evalT, h2.1]
  · cases h

theorem applyWrites_appendW (lv : List Value) : ∀ (w rest : List (Nat × Nat)) (en : List (Value × Value)),
    applyWrites lv en (w ++ rest) = (applyWrites lv en w).bind fun e => applyWrites lv e rest
  | [], rest, en => rfl
  | (k, v) :: w, rest, en => by
    simp only [List.cons_append, applyWrites]
    cases lv[k]? <;> cases lv[v]? <;> simp [Option.bind, applyWrites_appendW lv w rest]

theorem mapAfter_snoc (lv : List Value) (w : List (Nat × Nat)) (a b : Nat) {en : List (Value × Value)}
    {k x : Value} (hw : mapAfter ctx lv S I w = some en) (ha : lv[a]? = some k) (hb : lv[b]? = some x) :
    mapAfter ctx lv S I (w ++ [(a, b)]) = some (setEntry en k x) := by
  unfold mapAfter at hw ⊢
  cases hm : mapEntries ctx S I with
  | none => simp [hm] at hw
  | some e0 =>
    simp only [hm, Option.bind_some] at hw ⊢
    simp only [Option.bind_eq_bind, Option.bind_some] at hw ⊢
    rw [applyWrites_appendW, hw]
    simp [applyWrites, ha, hb]

theorem len_ok (en : List (String × U32)) (h : en.length ≤ U32.max) :
    ∃ u : Usize, AeneasTextMap.len en = .ok u ∧ u.val = en.length := by
  have hb : en.length < 2 ^ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq
    rw [U32.max_eq] at h
    simp only [UScalarTy.numBits]
    rcases this with h' | h' <;> rw [h'] <;> omega
  exact ⟨Usize.ofNatCore en.length hb, by simp only [AeneasTextMap.len, dite_eq_left hb], rfl⟩

theorem step_sound (calls : AeneasScalar.CallResolver) {penv env : List MEnt} {P L : List AValue}
    {lv : List Value} {n : Nat}
    (hn : lv.length = n) (hp : Agree ctx S I lv penv P) (he : Agree ctx S I lv env L)
    (v : ATree) (T : Tree) (K : MEnt → Nat → Tree → Bool) (hs : step S I penv env n v T K = true)
    (g : AValue → Result AValue)
    (hK : ∀ m n' T' X y, K m n' T' = true → (lv ++ X).length = n' → Rel ctx S I (lv ++ X) m y →
      Good ctx S I (g y) (evalT ctx (lv ++ X) T')) :
    Good ctx S I (do let y ← AeneasScalar.evalCalls calls P L v; g y) (evalT ctx lv T) := by
  unfold step at hs
  split at hs
  next _ _ _ e =>
    split at hs
    · rename_i m hm
      obtain ⟨y, hy, hr⟩ := readM_sound ctx S I hp he e m hm
      have := hK m n T [] y hs (by simp [hn]) (by simpa using hr)
      simp only [List.append_nil] at this
      simpa only [AeneasScalar.evalCalls, hy, bind_ok, bind_tc_ok, bind_tc_fail, pure_tc_eq] using this
    · cases hs
  next _ _ _ x =>
    split at hs
    · rename_i e hm
      obtain ⟨y, hy, hr⟩ := readM_sound ctx S I hp he x _ hm
      cases y <;> simp only [Rel] at hr
      rename_i view
      obtain ⟨s, h1, h2, h3⟩ := hr
      have := hK (.js e .string) n T [] (.string s) hs (by simp [hn]) (by simpa [Rel] using ⟨h1, h3⟩)
      simp only [List.append_nil] at this
      simpa only [AeneasScalar.evalCalls, AeneasScalar.evalText, hy, AeneasBorrowedText.toOwned, h2, bind_ok, bind_tc_ok, bind_tc_fail, pure_tc_eq]
        using this
    · cases hs
  next _ _ _ mE kE =>
    split at hs
    · rename_i w e hm hk
      obtain ⟨y1, hy1, hr1⟩ := readM_sound ctx S I hp he mE _ hm
      obtain ⟨y2, hy2, hr2⟩ := readM_sound ctx S I hp he kE _ hk
      cases y1 <;> simp only [Rel] at hr1
      rename_i en
      cases y2 <;> simp only [Rel] at hr2
      rename_i view
      obtain ⟨s, h1, h2, h3⟩ := hr2
      have hc := containsKey_spec h2 en hr1.2.1
      have := hK (.js (.mapHas S I w e) .bool) n T [] (.boolean (en.lookup s).isSome) hs (by simp [hn])
        (by simp [Rel, evalE, hr1.1, h1, lookup_encMap])
      simp only [List.append_nil] at this
      simpa only [AeneasScalar.evalCalls, AeneasScalar.evalMapContains, hy1, hy2, hc, bind_ok, bind_tc_ok, bind_tc_fail, pure_tc_eq] using this
    · cases hs
  next _ mE s i T' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨hm, hs1⟩, hi1⟩, hk⟩ := hs
    subst s; subst i
    obtain ⟨y, hy, hr⟩ := readM_sound ctx S I hp he mE _ hm
    cases y <;> simp only [Rel] at hr
    rename_i en
    have hl := hr.2.2 trivial
    obtain ⟨u, hu, huv⟩ := len_ok en hl
    have hlen : ((encMap en).length : Int) ≤ u32Max := by
      simp only [encMap, List.length_map, u32Max]; rw [U32.max_eq] at hl; omega
    have := hK (.js (.local n) .usize) (n + 1) T' [.num (encMap en).length] (.usize u) hk (by simp [hn])
      ⟨by simp [evalE, ← hn, huv, encMap], by rw [huv]; exact hl⟩
    simpa only [AeneasScalar.evalCalls, AeneasScalar.evalMapLen, hy, hu, bind_ok, bind_tc_ok, pure_tc_eq, evalT, evalE, hr.1,
      Option.bind_eq_bind, Option.bind_some, hlen, ite_true] using this
  next _ aE bE ea eb T' =>
    split at hs
    · rename_i ea' eb' ha hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨rfl, rfl⟩, hk⟩ := hs
      obtain ⟨y1, hy1, hr1⟩ := readM_sound ctx S I hp he aE _ ha
      obtain ⟨y2, hy2, hr2⟩ := readM_sound ctx S I hp he bE _ hb
      cases y1 <;> simp only [Rel] at hr1
      cases y2 <;> simp only [Rel] at hr2
      rename_i x z
      have bx : ((x.val : Nat) : Int) ≤ 4294967295 := by scalar_tac
      have bz : ((z.val : Nat) : Int) ≤ 4294967295 := by scalar_tac
      by_cases hov : x.val + z.val ≤ U32.max
      · obtain ⟨r, hr, hrv⟩ := AeneasJsCoreSound.add_ok x z hov
        rw [U32.max_eq] at hov
        have := hK (.js (.local n) .u32) (n + 1) T' [.num ((x.val : Int) + z.val)] (.uint r) hk
          (by simp [hn]) (by simp [Rel, evalE, ← hn, hrv])
        have hj : evalT ctx lv (.bind .add ea eb T') = evalT ctx (lv ++ [.num ((x.val : Int) + z.val)]) T' := by
          have hc : checked .add (some (.num (x.val : Int))) (some (.num (z.val : Int))) =
              .ok (.num ((x.val : Int) + z.val)) := by
            have hb : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (z.val : Int) ∧ (z.val : Int) ≤ u32Max := by
              simp only [u32Max]; omega
            have c : 0 ≤ Op.apply .add x.val z.val ∧ Op.apply .add x.val z.val ≤ u32Max := by
              simp only [Op.apply, u32Max]; omega
            simp only [checked]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true c)]; rfl
          simp only [evalT, hr1, hr2, hc]
        rw [hj]
        simpa only [AeneasScalar.evalCalls, hy1, hy2, hr, bind_ok, bind_tc_ok, pure_tc_eq] using this
      · have hf := AeneasJsCoreSound.add_fail x z (by omega)
        rw [U32.max_eq] at hov
        refine .inr ⟨.integerOverflow, by simp only [AeneasScalar.evalCalls, hy1, hy2, hf, bind_tc_fail], .inr ?_⟩
        have hc : checked .add (some (.num (x.val : Int))) (some (.num (z.val : Int))) = .panic := by
          have hb : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (z.val : Int) ∧ (z.val : Int) ≤ u32Max := by
            simp only [u32Max]; omega
          have c : ¬ (0 ≤ Op.apply .add x.val z.val ∧ Op.apply .add x.val z.val ≤ u32Max) := by
            simp only [Op.apply, u32Max]; omega
          simp only [checked]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_right_of_eq_false _ _ (eq_false c)]
        simp only [evalT, hr1, hr2, hc]
    · cases hs
  next _ _ pid mE kE xE =>
    unfold insertOk at hs
    split at hs
    · rename_i T0 w ke xe ke' xe' s i w1 j s2 i2 w2 j2 T1 T2 hm hk hx
      simp only [hm, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hke, hxe⟩, hs1⟩, hi1⟩, hs2⟩, hi2⟩, hw1⟩, hw2⟩, hj1⟩, hj2⟩, hK1⟩, hK2⟩ := hs
      subst ke' xe' s i s2 i2 w1 w2 j j2
      obtain ⟨y1, hy1, hr1⟩ := readM_sound ctx S I hp he mE _ hm
      obtain ⟨y2, hy2, hr2⟩ := readM_sound ctx S I hp he kE _ hk
      obtain ⟨y3, hy3, hr3⟩ := readM_sound ctx S I hp he xE _ hx
      cases y1 <;> simp only [Rel] at hr1
      rename_i en
      cases y2 <;> simp only [Rel] at hr2
      rename_i key
      cases y3 <;> simp only [Rel] at hr3
      rename_i val
      obtain ⟨en', hins, henc, hsm⟩ := insertIn_spec key val hr2.2 en hr1.2.1
      have hev : AeneasScalar.evalCalls calls P L (.mapInsert pid mE kE xE) =
          .ok (.record pid [AeneasScalar.encodeOption .uint (en.lookup key), .textMap en']) := by
        simp only [AeneasScalar.evalCalls, AeneasScalar.evalMapInsert, hy1, hy2, hy3, AeneasTextMap.insert, hins,
          bind_tc_ok, pure_tc_eq]
      rw [hev, bind_tc_ok]
      have hx1 : evalE ctx (lv ++ [.str key]) xe = some (.num val.val) := evalE_append _ _ _ _ _ hr3
      have hmap2 : mapAfter ctx (lv ++ [.str key, .num val.val]) S I w = some (encMap en) :=
        mapAfter_append _ _ _ _ _ _ _ hr1.1
      have hkey2 : (lv ++ [.str key, .num val.val])[n]? = some (.str key) := by
        rw [List.getElem?_append_right (by omega)]; simp [hn]
      have hval2 : (lv ++ [.str key, .num val.val])[n + 1]? = some (.num val.val) := by
        rw [List.getElem?_append_right (by omega)]; simp [hn]
      have hwrite : ∀ more, mapAfter ctx (lv ++ [.str key, .num val.val] ++ more) S I (w ++ [(n, n + 1)]) =
          some (encMap en') := by
        intro more
        rw [henc]
        apply mapAfter_snoc ctx S I _ w n (n + 1) (mapAfter_append _ _ _ _ _ _ _ hmap2)
        · rw [List.getElem?_append_left (by simp; omega)]; exact hkey2
        · rw [List.getElem?_append_left (by simp; omega)]; exact hval2
      have hjs : evalT ctx lv (.let_ ke (.let_ xe (.branch (.atom (.mapHas S I w (.local n)))
            (.let_ (.mapGet S I w (.local n)) T1) T2))) =
          evalT ctx (lv ++ [.str key, .num val.val]) (.branch (.atom (.mapHas S I w (.local n)))
            (.let_ (.mapGet S I w (.local n)) T1) T2) := by
        simp only [evalT, hr2.1, hx1, List.append_assoc, List.cons_append, List.nil_append]
      rw [hjs]
      cases hl : en.lookup key with
      | some old =>
        have bo : ((old.val : Nat) : Int) ≤ u32Max := by simp only [u32Max]; scalar_tac
        have hb : evalT ctx (lv ++ [.str key, .num val.val]) (.branch (.atom (.mapHas S I w (.local n)))
            (.let_ (.mapGet S I w (.local n)) T1) T2) =
            evalT ctx (lv ++ [.str key, .num val.val] ++ [.num old.val]) T1 := by
          simp only [evalT, Cond.expr, evalE, hmap2, hkey2, lookup_encMap, hl, Option.bind_eq_bind,
            Option.bind_some, Option.map_some, Option.isSome_some]
          simp [bo]
        rw [hb]
        have := hK _ (n + 3) T1 [.str key, .num val.val, .num old.val]
          (.record pid [.optSome (.uint old), .textMap en']) hK1 (by simp [hn]) ?_
        · simpa [AeneasScalar.encodeOption] using this
        · simp only [Rel]
          refine ⟨trivial, ?_, ?_, hsm, fun h => by simp at h⟩
          · simp [evalE, hn]
          · simpa using hwrite [.num old.val]
      | none =>
        have hb : evalT ctx (lv ++ [.str key, .num val.val]) (.branch (.atom (.mapHas S I w (.local n)))
            (.let_ (.mapGet S I w (.local n)) T1) T2) =
            evalT ctx (lv ++ [.str key, .num val.val]) T2 := by
          simp only [evalT, Cond.expr, evalE, hmap2, hkey2, lookup_encMap, hl, Option.bind_eq_bind,
            Option.bind_some, Option.map_none, Option.isSome_none]
        rw [hb]
        have := hK _ (n + 2) T2 [.str key, .num val.val]
          (.record pid [.optNone, .textMap en']) hK2 (by simp [hn]) ?_
        · simpa [AeneasScalar.encodeOption] using this
        · simp only [Rel]
          refine ⟨trivial, trivial, ?_, hsm, fun h => by simp at h⟩
          simpa using hwrite []
    · cases hs
  next => cases hs

theorem chk_sound (calls : AeneasScalar.CallResolver) (penv : List MEnt) (P : List AValue) (t : ATree)
    (env : List MEnt) (n : Nat) (T : Tree) (lv : List Value) (L : List AValue)
    (hn : lv.length = n) (hp : Agree ctx S I lv penv P) (he : Agree ctx S I lv env L)
    (h : chk S I penv env n t T = true) :
    Good ctx S I (AeneasScalar.evalCalls calls P L t) (evalT ctx lv T) := by
  match t with
  | .ret e =>
    simp only [chk] at h
    split at h
    · rename_i m hm
      obtain ⟨v, hv, hr⟩ := readM_sound ctx S I hp he e m hm
      exact .inl ⟨v, by simp only [AeneasScalar.evalCalls, hv], leafOk_sound ctx S I hr h⟩
    · cases h
  | .mapInsert pid m k x =>
    simp only [chk] at h
    have := step_sound ctx S I calls hn hp he _ T _ h (fun y => .ok y)
      (fun o n' T' X y hk _ hr => .inl ⟨y, rfl, leafOk_sound ctx S I hr hk⟩)
    simpa only [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_pure] using this
  | .branch (.atom c) yes no =>
    cases T <;> (try simp only [chk, Bool.false_eq_true] at h)
    rename_i cj yes' no'
    cases cj <;> (try simp only [chk, Bool.false_eq_true] at h)
    rename_i c'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, hy⟩, hn'⟩ := h
    obtain ⟨v, hv, hr⟩ := readM_sound ctx S I hp he c _ hc
    cases v <;> simp only [Rel] at hr
    rename_i b
    cases b
    · have := chk_sound calls penv P no env n no' lv L hn hp he hn'
      simpa [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hv, evalT, Cond.expr, hr] using this
    · have := chk_sound calls penv P yes env n yes' lv L hn hp he hy
      simpa [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hv, evalT, Cond.expr, hr] using this
  | .bind ty v body =>
    simp only [chk] at h
    rw [show AeneasScalar.evalCalls calls P L (.bind ty v body) = (do let y ← AeneasScalar.evalCalls calls P L v; AeneasScalar.evalCalls calls P (L ++ [y]) body) by rw [AeneasScalar.evalCalls]]
    exact step_sound ctx S I calls hn hp he v T _ h _ fun m n' T' X y hk hlen hr =>
      chk_sound calls penv P body (env ++ [m]) n' T' (lv ++ X) (L ++ [y]) hlen (agree_append ctx S I X hp)
        (agree_push ctx S I (agree_append ctx S I X he) hr) hk
  | .branch (.less _ _) _ _ | .branch (.greater _ _) _ _ => cases T <;> simp [chk] at h
  | .add .. | .sub .. | .arithmetic .. | .negate .. | .shift .. | .matchEnum .. | .matchEnumResult ..
  | .matchOptionalU32 .. | .matchOptionalRecord .. | .panic | .assertFail | .call .. | .byteSliceGet ..
  | .wordArrayGet .. | .vectorIndex .. | .vectorRemoveFront .. | .vectorAppend .. | .text .. | .loop ..
  | .matchOption .. | .div .. | .rem .. | .matchResult .. | .signedRem .. | .trySignedRem .. | .mul ..
  | .byteArith .. | .longArith .. | .mapContains .. | .mapLen .. | .mapNew => simp [chk] at h

end

/-! ## Exports -/

theorem agree_nil (ctx : Ctx) (S I : Nat) (lv : List Value) : Agree ctx S I lv [] [] :=
  ⟨rfl, fun i m v h => by simp at h⟩

theorem agree_cons {ctx : Ctx} {S I : Nat} {lv : List Value} {m : MEnt} {ms : List MEnt} {v : AValue}
    {vs : List AValue} (hm : Rel ctx S I lv m v) (hs : Agree ctx S I lv ms vs) :
    Agree ctx S I lv (m :: ms) (v :: vs) := by
  refine ⟨by simp [hs.1], fun i m' v' h1 h2 => ?_⟩
  cases i with
  | zero => simp at h1 h2; subst h1; subst h2; exact hm
  | succ i => simp at h1 h2; exact hs.2 i m' v' h1 h2

/-! The arguments a certificate states: each Rust argument with its JavaScript value. -/

theorem rel_map {ctx : Ctx} {S I : Nat} {en : List (String × U32)} (hm : mapEntries ctx S I = some (encMap en))
    (hs : SmallKeys en) (hl : en.length ≤ U32.max) : Rel ctx S I [] (.tmap []) (.textMap en) :=
  ⟨by rw [mapAfter_nil]; exact hm, hs, fun _ => hl⟩

theorem rel_str {ctx : Ctx} {S I i : Nat} {v : Str} {s : String} (ha : ctx.args[i]? = some (.str s))
    (hd : AeneasBorrowedText.decode v = some s) (hz : s.toByteArray.size ≤ U32.max) :
    Rel ctx S I [] (.js (.param i) .str) (.str v) :=
  ⟨s, by simpa [evalE] using ha, hd, hz⟩

theorem rel_bool {ctx : Ctx} {S I i : Nat} {b : Bool} (ha : ctx.args[i]? = some (.bool b)) :
    Rel ctx S I [] (.js (.param i) .bool) (.boolean b) := by
  simpa [Rel, evalE] using ha

theorem rel_u32 {ctx : Ctx} {S I i : Nat} {x : U32} (ha : ctx.args[i]? = some (.num x.val)) :
    Rel ctx S I [] (.js (.param i) .u32) (.uint x) := by
  simpa [Rel, evalE] using ha

/-- How JavaScript returned the Rust result `x`: a `u32` as a number, `None`
as `null`, `Some(x)` as a fresh `{ value: x }`. -/
def JsRes (x : AValue) (w : Value) (h : Heap) : Prop :=
  match x with
  | .uint x => w = .num x.val
  | .optNone => w = .null
  | .optSome (.uint x) => ∃ a, w = .ref a ∧ h[a]? = some (.record [("value", .num x.val)])
  | _ => False

/-- A call that returned `w` on heap `h`, from a caller's heap `h0` whose `Map`
at `m` the function was given: the result is Rust's `x`, the `Map` holds `en`,
and every other object of `h0` is unchanged. -/
def Returned (h0 : Heap) (m : Nat) (x : AValue) (en : List (String × U32)) (w : Value) (h : Heap) : Prop :=
  h[m]? = some (.map (encMap en)) ∧ (∀ a o, a < h0.length → a ≠ m → h0[a]? = some o → h[a]? = some o) ∧
    JsRes x w h

theorem resOut_lands {ctx : Ctx} {run : Nat → Except Fault (Value × Heap)} {w : Option (Nat × List (Value × Value))}
    {x : AValue} {o : Outcome} (hr : ResOut x o) (hl : Lands ctx run w none o) :
    ∃ f v h, run f = .ok (v, h) ∧ Keeps ctx.heap h w none ∧ JsRes x v h := by
  unfold ResOut at hr
  split at hr
  · subst hr; obtain ⟨f, h, hf, hk⟩ := hl; exact ⟨f, _, h, hf, hk, rfl⟩
  · subst hr; obtain ⟨f, h, hf, hk⟩ := hl; exact ⟨f, _, h, hf, hk, rfl⟩
  · subst hr; obtain ⟨f, h, a, hf, ha, hk⟩ := hl; exact ⟨f, _, h, hf, hk, a, rfl, ha⟩
  · cases hr

theorem mapEntries_ref {ctx : Ctx} {S I : Nat} {en : List (Value × Value)} (h : mapEntries ctx S I = some en) :
    ∃ m, mapRef ctx S I = some m ∧ ctx.heap[m]? = some (.map en) := by
  unfold mapEntries at h
  split at h
  · rename_i m hm
    split at h
    · rename_i en' he; cases h; exact ⟨m, hm, he⟩
    · cases h
  · cases h

/-- An export that takes a `BTreeMap<String, u32>` token: where the checker
relates the Rust function's tree to the export's, calling it on arguments
that pass its guards (and describe the Rust arguments, `hp`) returns what Rust
returns and leaves the map holding Rust's map; where Rust fails (other than
on an ill-typed step), the call throws. -/
theorem map_export_agrees {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (S I : Nat) (penv : List MEnt) {src : ATree} (hck : chk S I penv [] 0 src target = true)
    (calls : AeneasScalar.CallResolver) (P : List AValue)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.evalCalls calls P [] src = (do return enc (← model)))
    (vs : List Value) (h0 : Heap) (hok : allOk h0 (pad tys.length vs) tys = true)
    (hp : Agree ⟨vs, h0, 0⟩ S I [] penv P) :
    (∀ r, model = .ok r → ∃ pid x en, enc r = .record pid [x, .textMap en] ∧
      ∃ m f w h, mapRef ⟨vs, h0, 0⟩ S I = some m ∧ callExportWith f prog path exported vs h0 = .ok (w, h) ∧
        Returned h0 m x en w h) ∧
    (∀ e, model = .fail e → e ≠ .undef → ∃ f, callExportWith f prog path exported vs h0 = .error .thrown) := by
  obtain ⟨t, ht, same⟩ := AeneasJsCoreScalar.computes hc
  let ctx : Ctx := ⟨vs, h0, 0⟩
  have hl := symExport_with_sound ht vs h0 hok 0
  rw [same] at hl
  have hg := chk_sound ctx S I calls penv P src [] 0 target [] [] rfl hp (agree_nil ctx S I []) hck
  rw [source] at hg
  constructor
  · intro r hr
    subst hr
    rcases hg with ⟨v, hv, hout⟩ | ⟨e, he, -⟩
    · simp only [bind_tc_ok, pure_tc_eq, Result.ok.injEq] at hv
      subst hv
      unfold MapOut at hout
      split at hout
      · rename_i pid x en heq
        refine ⟨pid, x, en, heq, ?_⟩
        rcases hout with ⟨o, ho, hx⟩ | ⟨hm, hx⟩
        · rw [ho] at hl
          obtain ⟨m, hm, hl'⟩ := hl
          obtain ⟨f, w, h, hf, hk, hj⟩ := resOut_lands hx hl'
          exact ⟨m, f, w, h, hm, hf, hk.2 m _ rfl, fun a o ha hne hs => hk.1 a o ha
            (fun m' en' hw => by simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.1]; exact hne) hs, hj⟩
        · obtain ⟨m, hm', hh⟩ := mapEntries_ref hm
          obtain ⟨f, w, h, hf, hk, hj⟩ := resOut_lands hx hl
          have hlt : m < h0.length := (List.getElem?_eq_some_iff.mp hh).1
          exact ⟨m, f, w, h, hm', hf, hk.1 m _ hlt (fun _ _ hw => by cases hw) hh,
            fun a o ha _ hs => hk.1 a o ha (fun _ _ hw => by cases hw) hs, hj⟩
      · exact hout.elim
    · simp only [bind_tc_ok, pure_tc_eq] at he
      exact absurd he ok_not_fail
  · intro e hr hne
    subst hr
    rcases hg with ⟨v, hv, -⟩ | ⟨e', he, hpan⟩
    · simp only [bind_tc_fail] at hv
      exact absurd hv.symm ok_not_fail
    · simp only [bind_tc_fail] at he
      have he' : e = e' := Result.fail_injective he
      subst he'
      rcases hpan with h | h
      · exact absurd h hne
      · rw [h] at hl; exact hl

/-! ## A new map

`BTreeMap::new()` is `$newMap($maps.u32)`: a fresh token object, mapped in the
`WeakMap` to a fresh empty `Map`. The executor does not read allocation, so the
export's shape is checked and its behaviour proved on any heap. -/

/-- The helper `$newMap` as the emitter prints it. -/
def newMapHelper (g : JsCore.Function) : Bool :=
  g.params == ["store"] &&
  match g.body with
  | [.decl true [("token", some (.object .record []))],
     .eval (.mapCall .set (.var "store") [.var "token", .newMap false]),
     .ret (some (.var "token"))] => true
  | _ => false

/-- A constructor may return the helper call directly or through a local. -/
def newMapTarget : List Stmt → Option Name
  | [.ret (some (.call helper [.field (.global "$maps") "u32"]))] => some helper
  | [.decl false [("v0", none)], .assign (.var "v0") .set (.call helper [.field (.global "$maps") "u32"]),
     .ret (some (.var "v0"))] => some helper
  | _ => none

theorem newMapTarget_spec {body : List Stmt} {helper : Name} (h : newMapTarget body = some helper) :
    body = [.ret (some (.call helper [.field (.global "$maps") "u32"]))] ∨
    body = [.decl false [("v0", none)], .assign (.var "v0") .set (.call helper [.field (.global "$maps") "u32"]),
            .ret (some (.var "v0"))] := by
  unfold newMapTarget at h
  split at h <;> cases h <;> simp

/-- The export returns the token allocated by the helper using its own module's
`$maps.u32` store. The module's `$maps` is the record at `R`. -/
def newMapShape (p : Program) (path : String) (exported : Name) (R : Nat) : Bool :=
  match p.lookup path with
  | none => false
  | some m => match m.exports.find? (·.2 == exported), m.globals.lookup "$maps" with
    | some (ln, _), some (.ref R') => R' == R && match resolve p (p.length + 1) path ln with
      | some (path1, fn) => path1 == path && fn.params == [] && match newMapTarget fn.body with
        | some helper => match resolve p (p.length + 1) path helper with
          | some (_, g) => newMapHelper g
          | none => false
        | _ => false
      | none => false
    | _, _ => false

theorem lookup_setEntry_self {α : Type} [BEq α] [LawfulBEq α] (k : α) (v : Value) :
    ∀ es : List (α × Value), (setEntry es k v).lookup k = some v
  | [] => by simp [setEntry, List.lookup]
  | (k', v') :: rest => by
    by_cases h : k' = k
    · subst h; simp [setEntry, List.lookup]
    · have h' : (k' == k) = false := by simp [h]
      have h'' : (k == k') = false := by simp [Ne.symm h]
      simp only [setEntry, h', Bool.false_eq_true, ite_false, List.lookup, h'']
      exact lookup_setEntry_self k v rest

theorem newMap_call {p : Program} {path : String} {exported : Name} {R : Nat}
    (hs : newMapShape p path exported R = true) (h : Heap) (W : Nat) (fs : List (Name × Value))
    (es : List (Nat × Value)) (hR : h[R]? = some (.record fs)) (hW : fs.lookup "u32" = some (.ref W))
    (hWm : h[W]? = some (.weakMap es)) :
    callExportWith 20 p path exported [] h =
      .ok (.ref h.length, (h ++ [Obj.record [], Obj.map []]).set W (.weakMap (setEntry es h.length (.ref (h.length + 1))))) := by
  unfold newMapShape at hs
  split at hs
  · cases hs
  rename_i m hm
  split at hs
  · rename_i ln e R' hx hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨hR', hs⟩ := hs
    subst R'
    split at hs
    · rename_i path1 fn hres
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨hp1, hpar⟩, hs⟩ := hs
      subst path1
      split at hs
      · rename_i helper hbody
        split at hs
        · rename_i path2 g hres2
          unfold newMapHelper at hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨hgp, hs⟩ := hs
          split at hs
          · rename_i hgb
            have hRl : R < h.length := (List.getElem?_eq_some_iff.mp hR).1
            have hWl : W < h.length := (List.getElem?_eq_some_iff.mp hWm).1
            have hW2 : (h ++ [Obj.record []] ++ [Obj.map []])[W]? = some (.weakMap es) := by
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hWl, hWm]
            rcases newMapTarget_spec hbody with hbody | hbody <;>
              simp only [callExportWith, hm, hx, callFunction, hres, hres2, hpar, hbody, hgp, hgb, execList,
                execStmt, execDecl, evalExpr, evalList, evalFields, bindParams, lookup, store, getField, hg,
                List.lookup, mapCall, hR, hW, List.getElem?_append_left hRl, List.getElem?_append_left hWl, hWm,
                ObjectKind.make, Obj.newMap] <;>
              simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hR, hW, hWm, List.getElem?_append_left hRl,
                List.getElem?_append_left hWl, mapCall, bindParams, hW2, combine, store]
          · cases hs
        · cases hs
      · cases hs
    · cases hs
  · cases hs

/-- The heap holds the `$maps` record at `R`, whose `u32` field is the `WeakMap` at `W`. -/
def storeAt (h : Heap) (R W : Nat) : Bool :=
  match h[R]?, h[W]? with
  | some (.record fs), some (.weakMap _) => fs.lookup "u32" == some (.ref W)
  | _, _ => false

theorem storeAt_spec {h : Heap} {R W : Nat} (hs : storeAt h R W = true) :
    ∃ fs es, h[R]? = some (.record fs) ∧ fs.lookup "u32" = some (.ref W) ∧ h[W]? = some (.weakMap es) := by
  unfold storeAt at hs
  split at hs
  · rename_i fs es hR hW
    exact ⟨fs, es, hR, by simpa using hs, hW⟩
  · cases hs

/-- `BTreeMap::new()`'s export: called on any heap where the module's `$maps`
record (at `R`) holds the `WeakMap` at `W`, it returns a fresh token whose
`Map` holds the entries of the Rust map (none), and keeps every other object. -/
theorem newMap_agrees {p : Program} {path : String} {exported : Name} {R : Nat}
    (hs : newMapShape p path exported R = true) (calls : AeneasScalar.CallResolver) {src : ATree}
    (hsrc : src = .mapNew) {model : Result (List (String × U32))}
    (source : AeneasScalar.evalCalls calls [] [] src = (do return AeneasScalar.Value.textMap (← model)))
    (h : Heap) (W : Nat) (fs : List (Name × Value)) (es : List (Nat × Value))
    (hR : h[R]? = some (.record fs)) (hW : fs.lookup "u32" = some (.ref W)) (hWm : h[W]? = some (.weakMap es)) :
    ∃ en, model = .ok en ∧ ∃ f t h', callExportWith f p path exported [] h = .ok (.ref t, h') ∧
      mapEntries ⟨[.ref t], h', 0⟩ W 0 = some (encMap en) ∧
      (∀ a o, a < h.length → a ≠ W → h[a]? = some o → h'[a]? = some o) := by
  subst hsrc
  have hm : AeneasScalar.evalCalls calls [] [] .mapNew = .ok (.textMap []) := by
    rw [AeneasScalar.evalCalls]
  rw [hm] at source
  have hok : ∃ en, model = .ok en := by
    obtain ⟨y, hx, -⟩ := AeneasJsCoreSound.bind_eq_ok model _ _ source.symm
    exact ⟨y, hx⟩
  obtain ⟨en, rfl⟩ := hok
  simp only [bind_tc_ok, pure_tc_eq, Result.ok.injEq, AeneasScalar.Value.textMap.injEq] at source
  subst source
  have hWl : W < h.length := (List.getElem?_eq_some_iff.mp hWm).1
  refine ⟨[], rfl, 20, h.length, _, newMap_call hs h W fs es hR hW hWm, ?_, ?_⟩
  · simp [mapEntries, mapRef, List.getElem?_set_self (by simp; omega : W < (h ++ [Obj.record [], Obj.map []]).length),
      lookup_setEntry_self, encMap]
    rw [List.getElem_set_ne (by omega)]
    simp
  · intro a o ha hne hs
    rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_append_left ha]; exact hs

end AeneasJsCoreMaps
