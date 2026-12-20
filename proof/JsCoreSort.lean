import JsCoreMono
import Std.Data.String.ToNat

/-!
# Sorting a `Vec<u32>` or `Vec<i32>` argument in place

The default emitter lowers `values.sort(); values` for a `Vec<u32>` or
`Vec<i32>` argument to

```js
function $f(v1) {
  if (!$u32_list(v1)) throw new TypeError("Invalid Rust value");
  let v0, v2, v3;
  v3 = v1;
  v2 = void Array.prototype.sort.call(v3, (a, b) => a - b);
  v0 = v1;
  return v0;
}
```

with the closure-free guard `$u32_list` (or `$i32_list`). `check` recognises
such an export by its exact shape: the guard helper by its exact text, then
copies between locals, one ascending sort of a copy of the argument, and a
return of a copy of it. `agrees` proves, for every caller heap holding the
argument as a dense array of numbers in range, that the call returns the same
array, now holding `sortNums` of its numbers, and changes no other object.
-/
namespace JsCore.SortExport
open JsCore

set_option linter.unusedSimpArgs false

/-! ## Dense slots -/

theorem natStr_inj {a b : Nat} (h : toString a = toString b) : a = b :=
  Nat.repr_injective h

theorem slots_lookup : ∀ (ns : List Int) (k j : Nat) (h : j < ns.length),
    ((ns.zipIdx k).map fun (n, i) => (toString i, Value.num n)).lookup (toString (k + j)) = some (.num ns[j])
  | [], _, _, h => by simp at h
  | n :: rest, k, j, h => by
    rw [List.zipIdx_cons, List.map_cons]
    cases j with
    | zero => simp [List.lookup]
    | succ j =>
      have hne : (toString (k + (j + 1)) == toString k) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := natStr_inj e; omega
      simp only [List.lookup, hne]
      have := slots_lookup rest (k + 1) j (by simp at h; omega)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

theorem numSlots_lookup (ns : List Int) (j : Nat) (h : j < ns.length) :
    (numSlots ns).lookup (toString j) = some (.num ns[j]) := by
  have := slots_lookup ns 0 j h
  simpa [numSlots] using this

theorem numSlots_length (ns : List Int) : (numSlots ns).length = ns.length := by
  simp [numSlots]

theorem slots_keys : ∀ (ns : List Int) (k : Nat),
    ((ns.zipIdx k).map fun (n, i) => (toString i, Value.num n)).map (·.1) =
      (List.range' k ns.length).map toString
  | [], _ => rfl
  | n :: rest, k => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, slots_keys rest (k + 1)]
    simp [List.range'_succ]

theorem slots_values (F : Name × Value → Option Int) (hF : ∀ k n, F (k, .num n) = some n) :
    ∀ (ns : List Int) (k : Nat),
      ((ns.zipIdx k).map fun (n, i) => (toString i, Value.num n)).mapM F = some ns
  | [], _ => rfl
  | n :: rest, k => by
    rw [List.zipIdx_cons, List.map_cons, List.mapM_cons, slots_values F hF rest (k + 1), hF]
    rfl

theorem slotNums_numSlots (ns : List Int) : slotNums (numSlots ns) = some ns := by
  have hk := slots_keys ns 0
  unfold slotNums numSlots
  rw [slots_values _ (fun _ _ => rfl), List.length_map, List.length_zipIdx, List.range_eq_range', hk]
  simp

theorem length_ne (i : Nat) : (toString i == "length") = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have h : 'l' ∈ (Nat.repr i).toList := by
    simp only [toString] at e
    rw [e]
    simp
  rw [Nat.toList_repr] at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this
  decide

theorem slots_length_lookup : ∀ (ns : List Int) (k : Nat),
    ((ns.zipIdx k).map fun (n, i) => (toString i, Value.num n)).lookup "length" = none
  | [], _ => rfl
  | n :: rest, k => by
    rw [List.zipIdx_cons, List.map_cons]
    have : ("length" == toString k) = false := by
      rw [beq_eq_false_iff_ne]; intro e; have := length_ne k; rw [← e] at this; simp at this
    simp only [List.lookup, this]
    exact slots_length_lookup rest (k + 1)

theorem numSlots_lookup_length (ns : List Int) : (numSlots ns).lookup "length" = none :=
  slots_length_lookup ns 0

/-! ## The guard helpers -/

/-- The element test of `$u32_list` (or, `signed`, of `$i32_list`). The parser
reads `Object.is(item, -0)` as `item !== item`. -/
def itemOk : Bool → Expr
  | false => .and (.and (.isInteger (.var "item")) (.bin .ge (.var "item") (.lit (.num 0))))
      (.bin .le (.var "item") (.lit (.num 4294967295)))
  | true => .and (.and (.and (.isInteger (.var "item")) (.bin .ge (.var "item") (.lit (.num (-2147483648)))))
      (.bin .le (.var "item") (.lit (.num 2147483647))))
      (.not (.bin .strictNe (.var "item") (.var "item")))

def loopBody (signed : Bool) : Stmt :=
  .block [.decl true [("item", some (.index (.var "value") (.var "i")))],
    .branch (.not (itemOk signed)) (.ret (some (.bool false))) none,
    .assign (.var "i") .set (.bin .add (.var "i") (.lit (.num 1)))]

def loopStmt (signed : Bool) : Stmt :=
  .loop none (.bin .lt (.var "i") (.field (.var "value") "length")) (loopBody signed)

def listBody (signed : Bool) : List Stmt :=
  [.branch (.not (.isArray (.var "value"))) (.ret (some (.bool false))) none,
   .decl false [("i", some (.lit (.num 0)))],
   loopStmt signed,
   .ret (some (.bool true))]

/-- The helper `$u32_list` or `$i32_list`, by its exact text: which one. -/
def listHelper? (fn : Function) : Option Bool :=
  match fn.params, fn.body with
  | ["value"],
    [.branch (.not (.isArray (.var "value"))) (.ret (some (.bool false))) none,
     .decl false [("i", some (.lit (.num 0)))],
     .loop none (.bin .lt (.var "i") (.field (.var "value") "length")) (.block
       [.decl true [("item", some (.index (.var "value") (.var "i")))],
        .branch (.not (.and (.and (.isInteger (.var "item")) (.bin .ge (.var "item") (.lit (.num 0))))
          (.bin .le (.var "item") (.lit (.num 4294967295))))) (.ret (some (.bool false))) none,
        .assign (.var "i") .set (.bin .add (.var "i") (.lit (.num 1)))]),
     .ret (some (.bool true))] => some false
  | ["value"],
    [.branch (.not (.isArray (.var "value"))) (.ret (some (.bool false))) none,
     .decl false [("i", some (.lit (.num 0)))],
     .loop none (.bin .lt (.var "i") (.field (.var "value") "length")) (.block
       [.decl true [("item", some (.index (.var "value") (.var "i")))],
        .branch (.not (.and (.and (.and (.isInteger (.var "item"))
            (.bin .ge (.var "item") (.lit (.num (-2147483648)))))
          (.bin .le (.var "item") (.lit (.num 2147483647))))
          (.not (.bin .strictNe (.var "item") (.var "item"))))) (.ret (some (.bool false))) none,
        .assign (.var "i") .set (.bin .add (.var "i") (.lit (.num 1)))]),
     .ret (some (.bool true))] => some true
  | _, _ => none

theorem listHelper?_spec {fn : Function} {signed : Bool} (h : listHelper? fn = some signed) :
    fn.params = ["value"] ∧ fn.body = listBody signed := by
  unfold listHelper? at h
  split at h
  · rename_i hp hb; cases h; exact ⟨hp, hb⟩
  · rename_i hp hb; cases h; exact ⟨hp, hb⟩
  · cases h

/-- The numbers each guard accepts. -/
def inRange : Bool → Int → Prop
  | false, n => 0 ≤ n ∧ n ≤ 4294967295
  | true, n => -2147483648 ≤ n ∧ n ≤ 2147483647

def locsL (r : Nat) (i : Int) : Locals := [⟨"value", false, .ref r⟩, ⟨"i", false, .num i⟩]

theorem lift20' {p : Program} {path : String} {ls : Locals} {h : Heap} {s : Stmt} {r} (f : Nat)
    (run : execStmt 20 p path ls h s = r) (ne : r ≠ .error .fuel) (hf : 20 ≤ f) : execStmt f p path ls h s = r :=
  execStmt_lift run ne hf

def locsI (r : Nat) (i x : Int) : Locals := locsL r i ++ [⟨"item", true, .num x⟩]

theorem decl_item {p : Program} {path : String} {h : Heap} {r : Nat} {ns : List Int}
    (hr : h[r]? = some (.dense (numSlots ns))) (i : Nat) {x : Int}
    (hl : (numSlots ns).lookup (Nat.repr i) = some (.num x)) :
    execStmt 10 p path (locsL r i) h (.decl true [("item", some (.index (.var "value") (.var "i")))]) =
      .ok (.next, locsI r i x, h) := by
  simp [locsI, locsL, execStmt, execDecl, evalExpr, lookup, List.find?, List.any, getIndex, hr, hl,
    bind, Except.bind, pure, Except.pure]

theorem branch_item {p : Program} {path : String} {h : Heap} {r : Nat} {signed : Bool} {i x : Int}
    (hok : inRange signed x) :
    execStmt 10 p path (locsI r i x) h (.branch (.not (itemOk signed)) (.ret (some (.bool false))) none) =
      .ok (.next, locsI r i x, h) := by
  cases signed <;> simp only [inRange] at hok <;>
    simp [itemOk, locsI, locsL, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, hok,
      bind, Except.bind, pure, Except.pure] <;> omega

theorem assign_i {p : Program} {path : String} {h : Heap} {r : Nat} {i x : Int} (hi : 0 ≤ i ∧ i < 9007199254740992) :
    execStmt 10 p path (locsI r i x) h (.assign (.var "i") .set (.bin .add (.var "i") (.lit (.num 1)))) =
      .ok (.next, locsI r (i + 1) x, h) := by
  have ha : binary .add (.num i) (.num 1) = .ok (.num (i + 1)) := by
    show exact _ = _
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  simp [locsI, locsL, execStmt, evalExpr, lookup, List.find?, Lit.value, ha, combine, store, bind, Except.bind,
    pure, Except.pure]

theorem lift10 {p : Program} {path : String} {ls : Locals} {h : Heap} {s : Stmt} {r} (f : Nat)
    (run : execStmt 10 p path ls h s = r) (ne : r ≠ .error .fuel) (hf : 10 ≤ f) : execStmt f p path ls h s = r :=
  execStmt_lift run ne hf

theorem execList_three {f : Nat} {p : Program} {path : String} {ls0 ls1 ls2 ls3 : Locals} {h : Heap}
    {s1 s2 s3 : Stmt}
    (e1 : execStmt (f + 3) p path ls0 h s1 = .ok (.next, ls1, h))
    (e2 : execStmt (f + 2) p path ls1 h s2 = .ok (.next, ls2, h))
    (e3 : execStmt (f + 1) p path ls2 h s3 = .ok (.next, ls3, h)) :
    execList (f + 4) p path ls0 h [s1, s2, s3] = .ok (.next, ls3, h) := by
  simp [execList, e1, e2, e3, bind, Except.bind, pure, Except.pure]

theorem block_take {r : Nat} {i : Int} {x : Int} :
    (locsI r (i + 1) x).take (locsL r i).length = locsL r (i + 1) := rfl

/-- One iteration reads slot `i`, accepts it and steps `i`. -/
theorem body_step {p : Program} {path : String} {h : Heap} {r : Nat} {ns : List Int} {signed : Bool}
    (hr : h[r]? = some (.dense (numSlots ns))) (i : Nat) {x : Int}
    (hl : (numSlots ns).lookup (Nat.repr i) = some (.num x))
    (hok : inRange signed x) (hi : i < 9007199254740992) (F : Nat) :
    execStmt (F + 20) p path (locsL r i) h (loopBody signed) = .ok (.next, locsL r (i + 1), h) := by
  have e1 := lift10 (F + 18) (decl_item (p := p) (path := path) hr i hl) (by simp) (by omega)
  have e2 := lift10 (F + 17) (branch_item (p := p) (path := path) (h := h) (r := r) (i := i) hok) (by simp) (by omega)
  have e3 := lift10 (F + 16) (assign_i (p := p) (path := path) (h := h) (r := r) (i := i) (x := x)
    ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi⟩) (by simp) (by omega)
  have hl3 := execList_three (f := F + 15) e1 e2 e3
  rw [show F + 20 = (F + 19) + 1 from rfl, loopBody, execStmt.eq_6, hl3]
  simp only [bind, Except.bind, pure, Except.pure, block_take]

theorem loop_run {p : Program} {path : String} {h : Heap} {r : Nat} {ns : List Int} {signed : Bool}
    (hr : h[r]? = some (.dense (numSlots ns))) (hok : ∀ n ∈ ns, inRange signed n)
    (hL : ns.length < 9007199254740992) :
    ∀ (k i : Nat), i + k = ns.length →
      execStmt (k + 21) p path (locsL r i) h (loopStmt signed) = .ok (.next, locsL r ns.length, h) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [show i = ns.length by omega, show 0 + 21 = 20 + 1 from rfl, loopStmt, execStmt.eq_8]
    simp [evalExpr, locsL, lookup, List.find?, getField, hr, numSlots_length, numSlots_lookup_length, binary,
      bind, Except.bind, pure, Except.pure]
  | succ k ih =>
    intro i hk
    have hi : i < ns.length := by omega
    have hb := body_step (p := p) (path := path) hr i (numSlots_lookup ns i hi) (hok _ (List.getElem_mem hi))
      (Nat.lt_trans hi hL) (k + 1)
    rw [show k + 1 + 20 = k + 21 by omega] at hb
    rw [show k + 1 + 21 = (k + 21) + 1 from rfl, loopStmt, execStmt.eq_8]
    have hc : evalExpr (k + 21) p path (locsL r i) h (.bin .lt (.var "i") (.field (.var "value") "length")) =
        .ok (.bool true, h) := by
      simp [evalExpr, locsL, lookup, List.find?, getField, hr, numSlots_length, numSlots_lookup_length, binary,
        bind, Except.bind, pure, Except.pure]; omega
    have hn := ih (i + 1) (by omega)
    simp only [loopStmt] at hn
    simp only [hc, bind, Except.bind]
    rw [hb]
    simp only []
    rw [← Int.natCast_add_one]
    exact hn

theorem guard_array {p : Program} {path : String} {h : Heap} {r : Nat} {ns : List Int}
    (hr : h[r]? = some (.dense (numSlots ns))) (F : Nat) (hF : 5 ≤ F) :
    execStmt F p path [⟨"value", false, .ref r⟩] h
      (.branch (.not (.isArray (.var "value"))) (.ret (some (.bool false))) none) =
      .ok (.next, [⟨"value", false, .ref r⟩], h) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
  simp [execStmt, evalExpr, lookup, List.find?, arrayValue, hr, bind, Except.bind, pure, Except.pure]

theorem decl_i {p : Program} {path : String} {h : Heap} {r : Nat} (F : Nat) (hF : 5 ≤ F) :
    execStmt F p path [⟨"value", false, .ref r⟩] h (.decl false [("i", some (.lit (.num 0)))]) =
      .ok (.next, locsL r 0, h) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
  simp [locsL, execStmt, execDecl, evalExpr, List.any, Lit.value, bind, Except.bind, pure, Except.pure]

theorem ret_true {p : Program} {path : String} {h : Heap} {ls : Locals} (F : Nat) (hF : 5 ≤ F) :
    execStmt F p path ls h (.ret (some (.bool true))) = .ok (.ret (.bool true), ls, h) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
  simp [execStmt, evalExpr, bind, Except.bind, pure, Except.pure]

/-- Calling the guard on an argument it accepts returns `true` and changes nothing. -/
theorem list_call {p : Program} {path path' : String} {g : Name} {fn : Function} {signed : Bool}
    (hres : resolve p (p.length + 1) path g = some (path', fn)) (hg : listHelper? fn = some signed)
    {h : Heap} {r : Nat} {ns : List Int} (hr : h[r]? = some (.dense (numSlots ns)))
    (hok : ∀ n ∈ ns, inRange signed n) (hL : ns.length < 9007199254740992) (f : Nat) (hf : ns.length + 30 ≤ f) :
    callFunction f p path g [.ref r] h = .ok (.bool true, h) := by
  obtain ⟨hp, hb⟩ := listHelper?_spec hg
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 5 := ⟨f - 5, by omega⟩
  have hloop := execStmt_lift (loop_run (p := p) (path := path') hr hok hL ns.length 0 (by omega))
    (by simp) (show ns.length + 21 ≤ m + 1 by omega)
  rw [callFunction.eq_2, hres]
  simp only [hp, hb, bindParams, listBody]
  rw [show m + 4 = (m + 3) + 1 from rfl, execList.eq_3, guard_array hr (m + 3) (by omega)]
  simp only [bind, Except.bind]
  rw [show m + 3 = (m + 2) + 1 from rfl, execList.eq_3, decl_i (m + 2) (by omega)]
  simp only [bind, Except.bind]
  rw [show m + 2 = (m + 1) + 1 from rfl, execList.eq_3]
  simp only [Int.natCast_zero] at hloop
  rw [hloop]
  simp only [bind, Except.bind]
  rw [execList.eq_3, ret_true m (by omega)]
  rfl


/-! ## Locals that copy the argument -/

/-- Every binding is a `let` (or a parameter), so assignments succeed. -/
def Writable (ls : Locals) : Prop := ∀ b ∈ ls, b.constant = false

theorem lookup_cons (b : Binding) (rest : Locals) (n : Name) :
    lookup (b :: rest) n = if b.name = n then .ok b.value else lookup rest n := by
  unfold lookup
  by_cases e : b.name = n
  · simp [List.find?, e]
  · have : (b.name == n) = false := by simpa using e
    simp [List.find?, this, e]

theorem lookup_some : ∀ (ls : Locals) (x : Name), x ∈ ls.map (·.name) → ∃ v, lookup ls x = .ok v
  | [], _, h => by simp at h
  | b :: rest, x, h => by
    rw [lookup_cons]
    by_cases e : b.name = x
    · exact ⟨b.value, by simp [e]⟩
    · simp only [e, ↓reduceIte]
      simp only [List.map_cons, List.mem_cons] at h
      exact lookup_some rest x (h.resolve_left (fun h' => e h'.symm))

theorem store_ok : ∀ (ls : Locals) (x : Name) (v : Value), Writable ls → x ∈ ls.map (·.name) →
    ∃ ls', store ls x v = .ok ls' ∧ ls'.map (·.name) = ls.map (·.name) ∧ Writable ls' ∧
      lookup ls' x = .ok v ∧ ∀ m, m ≠ x → lookup ls' m = lookup ls m
  | [], _, _, _, h => by simp at h
  | b :: rest, x, v, hw, h => by
    by_cases e : b.name = x
    · refine ⟨{ b with value := v } :: rest, ?_, by simp, ?_, ?_, ?_⟩
      · have hc : b.constant = false := hw b (by simp)
        simp [store, e, hc]
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hw b (by simp)
        · exact hw c (by simp [hc])
      · rw [lookup_cons]; simp [e]
      · intro m hm
        rw [lookup_cons, lookup_cons]
        have : ¬ b.name = m := by rw [e]; exact fun h' => hm h'.symm
        simp [this]
    · have hx : x ∈ rest.map (·.name) := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (fun h' => e h'.symm)
      obtain ⟨ls', h1, h2, h3, h4, h5⟩ := store_ok rest x v (fun c hc => hw c (by simp [hc])) hx
      refine ⟨b :: ls', ?_, by simp [h2], ?_, ?_, ?_⟩
      · have : (b.name == x) = false := by simpa using e
        simp [store, this, h1, bind, Except.bind, pure, Except.pure]
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hw c (by simp)
        · exact h3 c hc
      · rw [lookup_cons]; simp [e, h4]
      · intro m hm
        rw [lookup_cons, lookup_cons, h5 m hm]

/-- Copies between locals, one ascending sort of a copy of the argument, and
a return of a copy of it. `al` are the locals known to hold the argument. -/
def aliasRun (names : List Name) : List Name → Bool → List Stmt → Bool
  | _, _, [] => false
  | al, sorted, s :: rest =>
    match s, rest with
    | .ret (some (.var y)), [] => sorted && al.contains y
    | .assign (.var x) .set (.var y), _ =>
      names.contains x && al.contains y && aliasRun names (x :: al) sorted rest
    | .assign (.var x) .set (.sortNumbers false (.var y)), _ =>
      !sorted && names.contains x && al.contains y && aliasRun names (al.filter (· != x)) true rest
    | _, _ => false

structure Inv (names al : List Name) (r : Nat) (ls : Locals) : Prop where
  names : ls.map (·.name) = names
  writable : Writable ls
  aliases : ∀ a ∈ al, lookup ls a = .ok (.ref r)

theorem orderNums_false (ns : List Int) : orderNums false ns = sortNums ns := rfl

theorem aliasRun_sound {p : Program} {path : String} {names : List Name} {r : Nat} {h0 : Heap} {ns : List Int}
    (hr0 : h0[r]? = some (.dense (numSlots ns))) :
    ∀ (ss : List Stmt) (al : List Name) (sorted : Bool) (ls : Locals), aliasRun names al sorted ss = true →
      Inv names al r ls → ∀ f, ss.length + 4 ≤ f →
      ∃ ls', execList f p path ls (if sorted then h0.set r (.dense (numSlots (sortNums ns))) else h0) ss =
        .ok (.ret (.ref r), ls', h0.set r (.dense (numSlots (sortNums ns)))) := by
  intro ss
  induction ss with
  | nil => intro al sorted ls hrun; simp [aliasRun] at hrun
  | cons s rest ih =>
  intro al sorted ls hrun hi f hf
  simp only [aliasRun] at hrun
  split at hrun
  · -- `return y`
    rename_i y
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hrun
    obtain ⟨hs, hy⟩ := hrun
    subst hs
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by simp at hf; omega⟩
    refine ⟨ls, ?_⟩
    simp [execList, execStmt, evalExpr, hi.aliases y hy, bind, Except.bind, pure, Except.pure]
  · -- `x = y`
    rename_i x y
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hrun
    obtain ⟨⟨hx, hy⟩, hrest⟩ := hrun
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by simp at hf; omega⟩
    have hxn : x ∈ ls.map (·.name) := by rw [hi.names]; exact hx
    obtain ⟨old, hold⟩ := lookup_some ls x hxn
    obtain ⟨ls', h1, h2, h3, h4, h5⟩ := store_ok ls x (.ref r) hi.writable hxn
    have hi' : Inv names (x :: al) r ls' := ⟨h2.trans hi.names, h3, fun a ha => by
      simp only [List.mem_cons] at ha
      by_cases e : a = x
      · subst e; exact h4
      · rw [h5 a e]; exact hi.aliases a (ha.resolve_left e)⟩
    obtain ⟨ls'', hl⟩ := ih (x :: al) sorted ls' hrest hi' (f + 3) (by simp at hf; omega)
    refine ⟨ls'', ?_⟩
    rw [show f + 4 = (f + 3) + 1 from rfl, execList.eq_3]
    have hs : execStmt (f + 3) p path ls (if sorted then h0.set r (.dense (numSlots (sortNums ns))) else h0)
        (.assign (.var x) .set (.var y)) =
        .ok (.next, ls', if sorted then h0.set r (.dense (numSlots (sortNums ns))) else h0) := by
      simp [execStmt, evalExpr, hold, hi.aliases y hy, combine, h1, bind, Except.bind, pure, Except.pure]
    rw [hs]
    simpa [bind, Except.bind] using hl
  · -- `x = void Array.prototype.sort.call(y, (a, b) => a - b)`
    rename_i x y
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hrun
    obtain ⟨⟨⟨hsorted, hx⟩, hy⟩, hrest⟩ := hrun
    subst hsorted
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by simp at hf; omega⟩
    have hxn : x ∈ ls.map (·.name) := by rw [hi.names]; exact hx
    obtain ⟨old, hold⟩ := lookup_some ls x hxn
    obtain ⟨ls', h1, h2, h3, h4, h5⟩ := store_ok ls x .undef hi.writable hxn
    have hi' : Inv names (al.filter (· != x)) r ls' := ⟨h2.trans hi.names, h3, fun a ha => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at ha
      rw [h5 a ha.2]; exact hi.aliases a ha.1⟩
    obtain ⟨ls'', hl⟩ := ih _ true ls' hrest hi' (f + 3) (by simp at hf; omega)
    refine ⟨ls'', ?_⟩
    rw [show f + 4 = (f + 3) + 1 from rfl, execList.eq_3]
    have hs : execStmt (f + 3) p path ls h0 (.assign (.var x) .set (.sortNumbers false (.var y))) =
        .ok (.next, ls', h0.set r (.dense (numSlots (sortNums ns)))) := by
      simp [execStmt, evalExpr, hold, hi.aliases y hy, hr0, slotNums_numSlots, orderNums_false, combine, h1,
        bind, Except.bind, pure, Except.pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs]
    simpa [bind, Except.bind] using hl
  · cases hrun


/-! ## The export -/

/-- Call an export on argument values in a caller's heap. -/
def callExportOn (f : Nat) (p : Program) (path : String) (exported : Name) (args : List Value) (h : Heap) :
    Except Fault (Value × Heap) := do
  let some m := p.lookup path | .error .stuck
  let some (localName, _) := m.exports.find? (·.2 == exported) | .error .stuck
  callFunction f p path localName args h

/-- `let a, b, c;` declaring names not yet bound. -/
def freshDecls (seen : List Name) : List (Name × Option Expr) → Bool
  | [] => true
  | (n, none) :: rest => !seen.contains n && freshDecls (seen ++ [n]) rest
  | _ => false

theorem decls_run {p : Program} {path : String} {h : Heap} :
    ∀ (decls : List (Name × Option Expr)) (ls : Locals), freshDecls (ls.map (·.name)) decls = true →
      ∀ F, decls.length + 1 ≤ F →
      execDecl F p path false ls h decls = .ok (ls ++ decls.map (fun d => ⟨d.1, false, .undef⟩), h)
  | [], ls, _, F, hF => by
    obtain ⟨F, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    simp [execDecl]
  | (n, none) :: rest, ls, hfresh, F, hF => by
    simp only [freshDecls, Bool.and_eq_true, Bool.not_eq_true'] at hfresh
    obtain ⟨hn, hrest⟩ := hfresh
    obtain ⟨F, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by simp at hF; omega⟩
    have hany : ls.any (·.name == n) = false := by
      rw [List.any_eq_false]; intro b hb e
      have : n ∈ ls.map (·.name) := List.mem_map.mpr ⟨b, hb, by simpa using e⟩
      rw [← List.contains_iff_mem, hn] at this
      cases this
    have hrest' : freshDecls ((ls ++ [(⟨n, false, .undef⟩ : Binding)]).map (·.name)) rest = true := by
      simpa using hrest
    have := decls_run (p := p) (path := path) (h := h) rest (ls ++ [⟨n, false, .undef⟩]) hrest' F (by simp at hF; omega)
    simp only [execDecl, hany, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [this]
    simp
  | (n, some _) :: rest, ls, hfresh, F, hF => by simp [freshDecls] at hfresh

structure Witness (p : Program) (path publicName : String) where
  m : Module
  binding : Name
  aliasName : Name
  owner : String
  fn : Function
  v : Name
  g : Name
  thr : Stmt
  decls : List (Name × Option Expr)
  rest : List Stmt
  hfile : String
  hfn : Function
  signed : Bool
  loaded : p.lookup path = some m
  exported : m.exports.find? (·.2 == publicName) = some (binding, aliasName)
  wrapper : resolve p (p.length + 1) path binding = some (owner, fn)
  params : fn.params = [v]
  body : fn.body = .branch (.not (.call g [.var v])) thr none :: .decl false decls :: rest
  helper : resolve p (p.length + 1) owner g = some (hfile, hfn)
  helperOk : listHelper? hfn = some signed
  fresh : freshDecls [v] decls = true
  run : aliasRun (v :: decls.map (·.1)) [v] false rest = true

/-- Recognise the export by its exact shape. The witness is derived from
resolution in the parsed program, so no name supplied by a driver is trusted. -/
def check (p : Program) (path publicName : String) : Option (Witness p path publicName) :=
  match hm : p.lookup path with
  | none => none
  | some m =>
    match hn : m.exports.find? (·.2 == publicName) with
    | none => none
    | some (n, e) =>
      match hw : resolve p (p.length + 1) path n with
      | none => none
      | some (o, fn) =>
        match hp : fn.params with
        | [v] =>
          match hb : fn.body with
          | .branch (.not (.call g [.var v'])) thr none :: .decl false decls :: rest =>
            if hv : v' = v then
              match hg : resolve p (p.length + 1) o g with
              | none => none
              | some (file, hfn) =>
                match hs : listHelper? hfn with
                | none => none
                | some signed =>
                  if hf : freshDecls [v] decls = true then
                    if hr : aliasRun (v :: decls.map (·.1)) [v] false rest = true then
                      some ⟨m, n, e, o, fn, v, g, thr, decls, rest, file, hfn, signed, hm, hn, hw, hp,
                        by rw [hb, hv], hg, hs, hf, hr⟩
                    else none
                  else none
            else none
          | _ => none
        | _ => none

variable {p : Program} {path publicName : String}

theorem agrees (w : Witness p path publicName) {h : Heap} {r : Nat} {ns : List Int}
    (hr : h[r]? = some (.dense (numSlots ns))) (hok : ∀ n ∈ ns, inRange w.signed n)
    (hL : ns.length < 9007199254740992) :
    ∃ f, callExportOn f p path publicName [.ref r] h = .ok (.ref r, h.set r (.dense (numSlots (sortNums ns)))) := by
  let G := ns.length + w.decls.length + w.rest.length + 60
  refine ⟨G + 3, ?_⟩
  let ls0 : Locals := [⟨w.v, false, .ref r⟩]
  -- The guard passes.
  have hguard : execStmt (G + 1) p w.owner ls0 h (.branch (.not (.call w.g [.var w.v])) w.thr none) =
      .ok (.next, ls0, h) := by
    have hc := list_call w.helper w.helperOk hr hok hL (G - 2) (by omega)
    obtain ⟨g, hg⟩ : ∃ g, G = g + 3 := ⟨G - 3, by omega⟩
    rw [hg] at hc ⊢
    simp only [show g + 3 - 2 = g + 1 by omega] at hc
    have hv : evalList (g + 1) p w.owner ls0 h [.var w.v] = .ok ([.ref r], h) := by
      obtain ⟨k, hk⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      rw [hk]
      simp [evalList, evalExpr, lookup, List.find?, ls0, bind, Except.bind, pure, Except.pure]
    rw [show g + 3 + 1 = (g + 3) + 1 from rfl, execStmt.eq_def]
    simp only []
    rw [show g + 3 = (g + 2) + 1 from rfl, evalExpr.eq_def]
    simp only []
    rw [show g + 2 = (g + 1) + 1 from rfl, evalExpr.eq_def]
    simp only [bind, Except.bind, hv, hc]
    rfl
  -- The declarations bind fresh locals to `undefined`.
  have hfresh : freshDecls (ls0.map (·.name)) w.decls = true := w.fresh
  have hdecl : execStmt G p w.owner ls0 h (.decl false w.decls) =
      .ok (.next, ls0 ++ w.decls.map (fun d => ⟨d.1, false, .undef⟩), h) := by
    obtain ⟨g, hg⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
    rw [hg, execStmt.eq_2, decls_run w.decls ls0 hfresh g (by omega)]
    rfl
  have hinv : Inv (w.v :: w.decls.map (·.1)) [w.v] r (ls0 ++ w.decls.map (fun d => ⟨d.1, false, .undef⟩)) := by
    constructor
    · simp [ls0]
    · intro b hb
      simp only [ls0, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hb
      rcases hb with hb | ⟨a, _, hb⟩
      · subst hb; rfl
      · subst hb; rfl
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp [ls0, lookup, List.find?]
  obtain ⟨ls', hrest⟩ := aliasRun_sound (p := p) (path := w.owner) hr w.rest [w.v] false _ w.run hinv G
    (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hrest
  unfold callExportOn
  rw [w.loaded]
  simp only []
  rw [w.exported]
  simp only []
  rw [show G + 3 = (G + 2) + 1 from rfl, callFunction.eq_2, w.wrapper]
  simp only [w.params, w.body, bindParams]
  rw [show G + 2 = (G + 1) + 1 from rfl, execList.eq_3, hguard]
  simp only [bind, Except.bind]
  obtain ⟨g, hg⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
  rw [hg] at hdecl hrest ⊢
  rw [show g + 1 + 1 = (g + 1) + 1 from rfl, execList.eq_3, hdecl]
  simp only [bind, Except.bind, Nat.add_sub_cancel] at hrest ⊢
  rw [hrest]
  rfl

end JsCore.SortExport
