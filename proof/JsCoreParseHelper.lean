import JsCoreMono
import TextParse

/-!
# The default emitter's decimal parsing helpers

`$parse_decimal(text, signed)` returns the value Rust's `str::parse::<u32>()`
(or `i32`) reads from `text`, or `undefined` where Rust returns `Err`;
`$parsed_or(result, fallback)` is `unwrap_or`. The symbolic executor
recognises both by their exact text (`parseHelper?`, `parsedOrHelper?`), and
`parse_call` / `parsedOr_call` say what calling them does under `JsCore`.

The JavaScript reads UTF-16 code units; `parse_utf16` shows that this agrees
with reading the text's characters (and `AeneasParse.parse_view`, with Rust's
UTF-8 bytes).
-/
namespace JsCore.ParseHelper
open JsCore TextParse
set_option linter.unusedSimpArgs false

/-! ## UTF-16 code units -/

theorem utf16_exact : AsciiExact utf16Units where
  ascii c h := by
    unfold utf16Units
    rw [ite_eq_left (by omega)]
  other c h := by
    unfold utf16Units
    split
    · exact ⟨_, List.mem_singleton_self _, h⟩
    · exact ⟨_, List.mem_cons_self .., by omega⟩

/-- Parsing a text's UTF-16 code units is parsing its characters. -/
theorem parse_utf16 (signed : Bool) (s : String) :
    parse signed (utf16 s) = parse signed (s.toList.map Char.toNat) :=
  parse_encoded utf16_exact signed s.toList


/-! ## The helpers -/

theorem digitsGo_le {lim : Nat} : ∀ {acc : Nat} {ds : List Nat} {v : Nat},
    TextParse.digitsGo lim acc ds = some v → acc ≤ lim → v ≤ lim
  | acc, [], v, h, ha => by simp [TextParse.digitsGo] at h; omega
  | acc, d :: rest, v, h, ha => by
    simp only [TextParse.digitsGo] at h
    split at h
    · rename_i hc; exact digitsGo_le h hc.2.2
    · cases h
theorem utf16Units_lt (c : Char) : ∀ x ∈ utf16Units c, x < 65536 := by
  have hv : c.toNat < 1114112 := by
    have h := c.valid
    show c.val.toNat < 1114112
    unfold UInt32.isValidChar Nat.isValidChar at h
    omega
  unfold utf16Units
  split
  · rename_i hc
    intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hc
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    generalize c.toNat = n at hv hx
    have h1 : (n - 65536) / 1024 < 1024 := Nat.div_lt_of_lt_mul (by omega)
    have h2 : (n - 65536) % 1024 < 1024 := Nat.mod_lt _ (by omega)
    cases hx with
    | inl h => rw [h]; omega
    | inr h => rw [h]; omega

theorem utf16_lt (s : String) : ∀ x ∈ utf16 s, x < 65536 := by
  intro x hx
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
  exact utf16Units_lt c x hc
def locs (s : String) (b : Bool) (len first : Int) (neg : Bool) (lim i v : Int) : Locals :=
  [⟨"text", false, .str s⟩, ⟨"signed", false, .bool b⟩, ⟨"length", true, .num len⟩,
   ⟨"first", true, .num first⟩, ⟨"negative", true, .bool neg⟩, ⟨"i", false, .num i⟩,
   ⟨"limit", true, .num lim⟩, ⟨"value", false, .num v⟩]

theorem decl_digit {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim : Int} {i : Int} {v : Int} {d : Nat} (hi : 0 ≤ i) (hd : (utf16 s)[i.toNat]? = some d) (hd65 : d < 65536) :
    execStmt 10 p path (locs s b len first neg lim i v) h
      (.decl true [("digit", some (.bin .sub (.charCodeAt (.var "text") (.var "i")) (.lit (.num 48))))]) =
      .ok (.next, locs s b len first neg lim i v ++ [⟨"digit", true, .num ((d : Int) - 48)⟩], h) := by
  have hx : exact ((d : Int) - 48) = .ok (.num ((d : Int) - 48)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  simp only [execStmt.eq_2, execDecl.eq_3, execDecl.eq_2, locs, List.any, evalExpr.eq_2]
  simp [evalExpr, lookup, List.find?, hd, hi, Lit.value, binary, hx, bind, Except.bind, pure, Except.pure]

def locsD (s : String) (b : Bool) (len first : Int) (neg : Bool) (lim i v x : Int) : Locals :=
  locs s b len first neg lim i v ++ [⟨"digit", true, .num x⟩]

theorem branch_digit {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim i v x : Int} :
    execStmt 10 p path (locsD s b len first neg lim i v x) h
      (.branch (.or (.bin .lt (.var "digit") (.lit (.num 0))) (.bin .gt (.var "digit") (.lit (.num 9))))
        (.ret (some .undef)) none) =
      if x < 0 ∨ x > 9 then .ok (.ret .undef, locsD s b len first neg lim i v x, h)
      else .ok (.next, locsD s b len first neg lim i v x, h) := by
  by_cases h0 : x < 0
  · simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, h0, bind, Except.bind, pure, Except.pure]
  · by_cases h9 : x > 9
    · simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, h0, h9, bind, Except.bind, pure, Except.pure]
    · simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, h0, h9, bind, Except.bind, pure, Except.pure]

theorem assign_value {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim i v x : Int} (hv : 0 ≤ v ∧ v ≤ 4294967295) (hx : 0 ≤ x ∧ x ≤ 9) :
    execStmt 10 p path (locsD s b len first neg lim i v x) h
      (.assign (.var "value") .set (.bin .add (.bin .mul (.var "value") (.lit (.num 10))) (.var "digit"))) =
      .ok (.next, locsD s b len first neg lim i (v * 10 + x) x, h) := by
  have hm : binary .mul (.num v) (.num 10) = .ok (.num (v * 10)) := by
    have hr : roundDouble (v * 10) = v * 10 := by
      unfold roundDouble
      rw [ite_eq_left (by omega)]
    simp only [binary]
    rw [ite_eq_left (by omega), hr]
  have ha : binary .add (.num (v * 10)) (.num x) = .ok (.num (v * 10 + x)) := by
    show exact _ = _
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, hm, ha, combine, store, bind, Except.bind,
    pure, Except.pure]

theorem branch_limit {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim i v x : Int} :
    execStmt 10 p path (locsD s b len first neg lim i v x) h
      (.branch (.bin .gt (.var "value") (.var "limit")) (.ret (some .undef)) none) =
      if v > lim then .ok (.ret .undef, locsD s b len first neg lim i v x, h)
      else .ok (.next, locsD s b len first neg lim i v x, h) := by
  by_cases hl : v > lim
  · simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, hl, bind, Except.bind, pure, Except.pure]
  · simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, binary, hl, bind, Except.bind, pure, Except.pure]

theorem assign_i {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim i v x : Int} (hi : 0 ≤ i ∧ i < 9007199254740992) :
    execStmt 10 p path (locsD s b len first neg lim i v x) h (.assign (.var "i") .add (.lit (.num 1))) =
      .ok (.next, locsD s b len first neg lim (i + 1) v x, h) := by
  have ha : binary .add (.num i) (.num 1) = .ok (.num (i + 1)) := by
    show exact _ = _
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  simp [locsD, locs, execStmt, evalExpr, lookup, List.find?, Lit.value, ha, combine, store, bind, Except.bind,
    pure, Except.pure]

def loopBody : Stmt :=
  .block
    [.decl true [("digit", some (.bin .sub (.charCodeAt (.var "text") (.var "i")) (.lit (.num 48))))],
     .branch (.or (.bin .lt (.var "digit") (.lit (.num 0))) (.bin .gt (.var "digit") (.lit (.num 9))))
       (.ret (some .undef)) none,
     .assign (.var "value") .set (.bin .add (.bin .mul (.var "value") (.lit (.num 10))) (.var "digit")),
     .branch (.bin .gt (.var "value") (.var "limit")) (.ret (some .undef)) none,
     .assign (.var "i") .add (.lit (.num 1))]

theorem lift10 {p : Program} {path : String} {ls : Locals} {h : Heap} {s : Stmt} {r} (f : Nat)
    (run : execStmt 10 p path ls h s = r) (ne : r ≠ .error .fuel) (hf : 10 ≤ f) : execStmt f p path ls h s = r :=
  execStmt_lift run ne hf

/-- One iteration on the unit `d` at index `i`. -/
theorem body_step {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {len first : Int} {neg : Bool}
    {lim : Int} {i : Int} {acc : Nat} {d : Nat} (hi : 0 ≤ i ∧ i < 9007199254740992) (hd : (utf16 s)[i.toNat]? = some d)
    (hd65 : d < 65536) (hacc : (acc : Int) ≤ 4294967295) : ∃ ls,
    execStmt 20 p path (locs s b len first neg lim i acc) h loopBody =
      if 48 ≤ d ∧ d ≤ 57 ∧ ((acc * 10 + (d - 48) : Nat) : Int) ≤ lim then
        .ok (.next, locs s b len first neg lim (i + 1) (acc * 10 + (d - 48) : Nat), h)
      else .ok (.ret .undef, ls, h) := by
  have e1 := lift10 18 (decl_digit (p := p) (path := path) (h := h) (b := b) (len := len) (first := first) (neg := neg)
    (lim := lim) (v := acc) hi.1 hd hd65) (by simp) (by omega)
  have hL : (locs s b len first neg lim i acc).length = 8 := rfl
  simp only [loopBody, execStmt.eq_6, execList.eq_3, e1, bind, Except.bind]
  have e2 := lift10 17 (branch_digit (p := p) (path := path) (h := h) (s := s) (b := b) (len := len) (first := first)
    (neg := neg) (lim := lim) (i := i) (v := acc) (x := (d : Int) - 48)) (by split <;> simp) (by omega)
  simp only [locsD] at e2
  rw [e2]
  by_cases c1 : (d : Int) - 48 < 0 ∨ (d : Int) - 48 > 9
  · refine ⟨locs s b len first neg lim i acc, ?_⟩
    have : ¬ (48 ≤ d ∧ d ≤ 57 ∧ ((acc * 10 + (d - 48) : Nat) : Int) ≤ lim) := by omega
    simp only [c1, ↓reduceIte, this]
    simp [pure, Except.pure, hL, locs]
  · simp only [c1, ↓reduceIte]
    have e3 := lift10 16 (assign_value (p := p) (path := path) (h := h) (s := s) (b := b) (len := len) (first := first)
      (neg := neg) (lim := lim) (i := i) (v := acc) (x := (d : Int) - 48) ⟨by omega, hacc⟩ (by omega)) (by simp) (by omega)
    simp only [locsD] at e3
    simp only [e3]
    have e4 := lift10 15 (branch_limit (p := p) (path := path) (h := h) (s := s) (b := b) (len := len) (first := first)
      (neg := neg) (lim := lim) (i := i) (v := acc * 10 + ((d : Int) - 48)) (x := (d : Int) - 48)) (by split <;> simp) (by omega)
    simp only [locsD] at e4
    simp only [e4]
    by_cases c2 : (acc : Int) * 10 + ((d : Int) - 48) > lim
    · refine ⟨locs s b len first neg lim i (acc * 10 + ((d : Int) - 48)), ?_⟩
      have : ¬ (48 ≤ d ∧ d ≤ 57 ∧ ((acc * 10 + (d - 48) : Nat) : Int) ≤ lim) := by omega
      simp only [c2, ↓reduceIte, this]
      simp [pure, Except.pure, locs]
    · refine ⟨[], ?_⟩
      simp only [c2, ↓reduceIte]
      have e5 := lift10 14 (assign_i (p := p) (path := path) (h := h) (s := s) (b := b) (len := len) (first := first)
        (neg := neg) (lim := lim) (i := i) (v := acc * 10 + ((d : Int) - 48)) (x := (d : Int) - 48) hi) (by simp) (by omega)
      simp only [locsD] at e5
      have : 48 ≤ d ∧ d ≤ 57 ∧ ((acc * 10 + (d - 48) : Nat) : Int) ≤ lim := by omega
      have hv : ((acc * 10 + (d - 48) : Nat) : Int) = (acc : Int) * 10 + ((d : Int) - 48) := by omega
      simp only [e5, this, and_self, ↓reduceIte, hv]
      simp [execList, pure, Except.pure, locs]
      omega
def loopStmt : Stmt := .loop none (.bin .lt (.var "i") (.var "length")) loopBody

theorem loop_run {p : Program} {path : String} {h : Heap} {s : String} {b : Bool} {first : Int} {neg : Bool}
    {lim : Nat} (hlim : lim ≤ 4294967295) (hL : (utf16 s).length < 9007199254740992) :
    ∀ (k : Nat) (i : Int) (acc : Nat), 0 ≤ i → i + k = (utf16 s).length → acc ≤ lim → ∃ ls,
      execStmt (k + 21) p path (locs s b (utf16 s).length first neg lim i acc) h loopStmt =
        match TextParse.digitsGo lim acc ((utf16 s).drop i.toNat) with
        | some v => .ok (.next, locs s b (utf16 s).length first neg lim (utf16 s).length v, h)
        | none => .ok (.ret .undef, ls, h) := by
  intro k
  induction k with
  | zero =>
    intro i acc hi hk hacc
    have hd : (utf16 s).drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    have hi' : i = (utf16 s).length := by omega
    refine ⟨[], ?_⟩
    rw [hd, hi', show 0 + 21 = 20 + 1 from rfl, loopStmt, execStmt.eq_8]
    have hc : evalExpr 20 p path (locs s b (utf16 s).length first neg lim (utf16 s).length acc) h
        (.bin .lt (.var "i") (.var "length")) = .ok (.bool false, h) := by
      simp [evalExpr, locs, lookup, List.find?, binary, bind, Except.bind, pure, Except.pure]
    simp only [hc, bind, Except.bind, TextParse.digitsGo, pure, Except.pure]
  | succ k ih =>
    intro i acc hi hk hacc
    have hlt : i.toNat < (utf16 s).length := by omega
    obtain ⟨d, hd⟩ : ∃ d, (utf16 s)[i.toNat]? = some d := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hd65 : d < 65536 := utf16_lt s d (List.mem_of_getElem? hd)
    have hdrop : (utf16 s).drop i.toNat = d :: (utf16 s).drop (i + 1).toNat := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      · simp [List.getElem?_eq_getElem hlt] at hd; exact hd
      · congr 1; omega
    obtain ⟨lsb, hb⟩ := body_step (p := p) (path := path) (h := h) (s := s) (b := b) (len := (utf16 s).length)
      (first := first) (neg := neg) (lim := lim) (acc := acc) ⟨hi, by omega⟩ hd hd65 (by omega)
    have hb' := execStmt_lift hb (by split <;> simp) (show 20 ≤ k + 21 by omega)
    rw [hdrop]
    rw [show k + 1 + 21 = (k + 21) + 1 from rfl, loopStmt, execStmt.eq_8]
    have hc : evalExpr (k + 21) p path (locs s b (utf16 s).length first neg lim i acc) h
        (.bin .lt (.var "i") (.var "length")) = .ok (.bool true, h) := by
      simp [evalExpr, locs, lookup, List.find?, binary, bind, Except.bind, pure, Except.pure]; omega
    simp only [hc, bind, Except.bind]
    rw [hb']
    by_cases c : 48 ≤ d ∧ d ≤ 57 ∧ ((acc * 10 + (d - 48) : Nat) : Int) ≤ lim
    · have c' : 48 ≤ d ∧ d ≤ 57 ∧ acc * 10 + (d - 48) ≤ lim := by omega
      obtain ⟨ls, hl⟩ := ih (i + 1) (acc * 10 + (d - 48)) (by omega) (by omega) (by omega)
      refine ⟨ls, ?_⟩
      rw [ite_eq_left c]
      simp only [loopStmt] at hl
      simp only []
      rw [hl]
      simp [TextParse.digitsGo, c']
    · have c' : ¬ (48 ≤ d ∧ d ≤ 57 ∧ acc * 10 + (d - 48) ≤ lim) := by omega
      refine ⟨lsb, ?_⟩
      rw [ite_eq_right c]
      simp [TextParse.digitsGo, c', pure, Except.pure]
def jsParse (signed : Bool) (units : List Nat) : Value :=
  match TextParse.parse signed units with
  | some n => .num n
  | none => .undef

def parseBody : List Stmt :=
  [.decl true [("length", some (.field (.var "text") "length"))],
   .branch (.bin .strictEq (.var "length") (.lit (.num 0))) (.ret (some .undef)) none,
   .decl true [("first", some (.charCodeAt (.var "text") (.lit (.num 0))))],
   .decl true [("negative", some (.and (.var "signed") (.bin .strictEq (.var "first") (.lit (.num 45)))))],
   .decl false [("i", some (.cond (.or (.var "negative") (.bin .strictEq (.var "first") (.lit (.num 43))))
      (.lit (.num 1)) (.lit (.num 0))))],
   .branch (.bin .strictEq (.var "i") (.var "length")) (.ret (some .undef)) none,
   .decl true [("limit", some (.cond (.var "signed")
      (.cond (.var "negative") (.lit (.num 2147483648)) (.lit (.num 2147483647))) (.lit (.num 4294967295))))],
   .decl false [("value", some (.lit (.num 0)))],
   loopStmt,
   .ret (some (.cond (.var "negative") (.bin .sub (.lit (.num 0)) (.var "value")) (.var "value")))]

def ls0 (s : String) (b : Bool) : Locals := [⟨"text", false, .str s⟩, ⟨"signed", false, .bool b⟩]

theorem limit_eq (b neg : Bool) : TextParse.limit b neg =
    if b then (if neg then 2147483648 else 2147483647) else 4294967295 := rfl

theorem jsParse_cons {s : String} {x : Nat} {rest : List Nat} (b : Bool) (hu : utf16 s = x :: rest) :
    jsParse b (utf16 s) =
      if (if (b && x == 45) || x == 43 then 1 else 0) = (utf16 s).length then .undef
      else match TextParse.digitsGo (TextParse.limit b (b && x == 45)) 0
          ((utf16 s).drop (if (b && x == 45) || x == 43 then 1 else 0)) with
        | some v => .num (if (b && x == 45) then -(v : Int) else v)
        | none => .undef := by
  rw [hu]
  unfold jsParse TextParse.parse
  by_cases hc : ((b && x == 45) || x == 43) = true
  · simp only [hc, ↓reduceIte, List.drop_one, List.tail_cons, List.length_cons]
    cases rest with
    | nil => simp
    | cons y ys =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ite_eq_right (by omega)]
      cases TextParse.digitsGo _ 0 _ <;> simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.drop_zero, List.isEmpty_cons, List.length_cons]
    rw [ite_eq_right (by omega)]
    cases TextParse.digitsGo _ 0 _ <;> simp

/-- The whole body. -/
theorem body_run {p : Program} {path : String} {h : Heap} {s : String} {b : Bool}
    (hL : (utf16 s).length < 9007199254740992) : ∃ ls,
    execList ((utf16 s).length + 40) p path (ls0 s b) h parseBody = .ok (.ret (jsParse b (utf16 s)), ls, h) := by
  obtain hu | ⟨x, rest, hu⟩ : utf16 s = [] ∨ ∃ x rest, utf16 s = x :: rest := by
    cases utf16 s <;> simp
  · refine ⟨ls0 s b ++ [⟨"length", true, .num 0⟩], ?_⟩
    simp [parseBody, execList.eq_3, execStmt.eq_2, execStmt.eq_7, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      evalExpr, ls0, lookup, List.find?, List.any, getField, hu, binary, Lit.value, pure, Except.pure, bind,
      Except.bind, jsParse, TextParse.parse]
  have hx0 : (utf16 s)[0]? = some x := by rw [hu]; rfl
  have hne : (utf16 s).length ≠ 0 := by rw [hu]; simp
  have hz : ¬ ((0 : Int) = (utf16 s).length) := by omega
  have hz' : ¬ (0 = (utf16 s).length) := by omega
  have h1' : ((1 : Int) = (utf16 s).length) ↔ 1 = (utf16 s).length := by omega
  have hx45 : ((x : Int) = 45) ↔ x = 45 := by omega
  have hx43 : ((x : Int) = 43) ↔ x = 43 := by omega
  have hlim : ∀ neg, TextParse.limit b neg ≤ 4294967295 := by intro neg; cases b <;> cases neg <;> decide
  have run := fun neg (i0 : Nat) (hi0 : i0 ≤ (utf16 s).length) =>
    loop_run (p := p) (path := path) (h := h) (s := s) (b := b) (first := x) (neg := neg) (hlim neg) hL
      ((utf16 s).length - i0) i0 0 (by omega) (by omega) (Nat.zero_le _)
  obtain ⟨lsl, hl⟩ := run (b && x == 45) (if (b && x == 45) || x == 43 then 1 else 0) (by split <;> omega)
  have hl' := execStmt_lift hl (by split <;> simp)
    (show _ ≤ (utf16 s).length + 31 by split <;> omega)
  clear hl run
  have e45 : (x == 45) = decide (x = 45) := by cases h : decide (x = 45) <;> simp_all
  have e43 : (x == 43) = decide (x = 43) := by cases h : decide (x = 43) <;> simp_all
  have hdrop0 : (utf16 s).drop 0 = x :: rest := by rw [hu]; rfl
  have hdrop1 : (utf16 s).drop 1 = rest := by rw [hu]; rfl
  rw [jsParse_cons b hu]
  simp only [Int.toNat_natCast] at hl'
  cases hdg : TextParse.digitsGo (TextParse.limit b (b && x == 45)) 0
    ((utf16 s).drop (if (b && x == 45) || x == 43 then 1 else 0)) <;> rw [hdg] at hl' <;> simp only [] at hl'
  case some v =>
    have hv : v ≤ TextParse.limit b (b && x == 45) := digitsGo_le hdg (Nat.zero_le _)
    have hv' : (v : Int) ≤ 9007199254740992 := by
      have := hlim (b && x == 45); omega
    have hv'' : -9007199254740992 ≤ -(v : Int) := by omega
    cases b <;> by_cases h45 : x = 45 <;> by_cases h43 : x = 43 <;> by_cases h1 : 1 = (utf16 s).length <;>
      (try (exfalso; omega)) <;>
      simp [h45, h43, hdrop0, hdrop1, TextParse.limit, locs, e45, e43] at hl' <;>
      simp [parseBody, execList.eq_3, execStmt.eq_2, execStmt.eq_7, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
        h45, h43, hz, hz', h1, h1', hx45, hx43, hx0, hne, ls0, evalExpr, lookup, List.find?, List.any, getField, binary,
        Lit.value, pure, Except.pure, bind, Except.bind, hl', exact, exactLimit, execList.eq_2, hv', hv'']
  case none =>
  cases b <;> by_cases h45 : x = 45 <;> by_cases h43 : x = 43 <;> by_cases h1 : 1 = (utf16 s).length <;>
    (try (exfalso; omega)) <;>
    simp [h45, h43, hdrop0, hdrop1, TextParse.limit, locs, e45, e43] at hl' <;>
    simp [parseBody, execList.eq_3, execStmt.eq_2, execStmt.eq_7, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
      h45, h43, hz, hz', h1, h1', hx45, hx43, hx0, hne, ls0, evalExpr, lookup, List.find?, List.any, getField, binary,
      Lit.value, pure, Except.pure, bind, Except.bind, hl', exact, exactLimit, execList.eq_2]
set_option maxRecDepth 8000 in
/-- The `$parse_decimal` helper, by its exact text. -/
def parseHelper? (fn : Function) : Bool :=
  match fn.params, fn.body with
  | ["text", "signed"],
    [.decl true [("length", some (.field (.var "text") "length"))],
     .branch (.bin .strictEq (.var "length") (.lit (.num 0))) (.ret (some .undef)) none,
     .decl true [("first", some (.charCodeAt (.var "text") (.lit (.num 0))))],
     .decl true [("negative", some (.and (.var "signed") (.bin .strictEq (.var "first") (.lit (.num 45)))))],
     .decl false [("i", some (.cond (.or (.var "negative") (.bin .strictEq (.var "first") (.lit (.num 43))))
        (.lit (.num 1)) (.lit (.num 0))))],
     .branch (.bin .strictEq (.var "i") (.var "length")) (.ret (some .undef)) none,
     .decl true [("limit", some (.cond (.var "signed")
        (.cond (.var "negative") (.lit (.num 2147483648)) (.lit (.num 2147483647))) (.lit (.num 4294967295))))],
     .decl false [("value", some (.lit (.num 0)))],
     .loop none (.bin .lt (.var "i") (.var "length")) (.block
      [.decl true [("digit", some (.bin .sub (.charCodeAt (.var "text") (.var "i")) (.lit (.num 48))))],
       .branch (.or (.bin .lt (.var "digit") (.lit (.num 0))) (.bin .gt (.var "digit") (.lit (.num 9))))
         (.ret (some .undef)) none,
       .assign (.var "value") .set (.bin .add (.bin .mul (.var "value") (.lit (.num 10))) (.var "digit")),
       .branch (.bin .gt (.var "value") (.var "limit")) (.ret (some .undef)) none,
       .assign (.var "i") .add (.lit (.num 1))]),
     .ret (some (.cond (.var "negative") (.bin .sub (.lit (.num 0)) (.var "value")) (.var "value")))] => true
  | _, _ => false

set_option maxRecDepth 8000 in
theorem parseHelper?_spec {fn : Function} (h : parseHelper? fn = true) :
    fn.params = ["text", "signed"] ∧ fn.body = parseBody := by
  unfold parseHelper? at h
  split at h
  · rename_i hp hb; exact ⟨hp, hb⟩
  · cases h

/-- Calling `$parse_decimal` on a text of fewer than `2^53` UTF-16 units. -/
theorem parse_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : parseHelper? fn = true)
    {s : String} (b : Bool) (hL : (utf16 s).length < 9007199254740992) (h : Heap) :
    callFunction ((utf16 s).length + 41) p path g [.str s, .bool b] h = .ok (jsParse b (utf16 s), h) := by
  obtain ⟨hp, hb⟩ := parseHelper?_spec hg
  obtain ⟨ls, hrun⟩ := body_run (p := p) (path := path') (h := h) (s := s) (b := b) hL
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  rw [show ((utf16 s).length + 40) = (utf16 s).length + 40 from rfl] at hrun
  simp only [ls0] at hrun
  simp [hrun, bind, Except.bind, pure, Except.pure]

/-- The `$parsed_or` helper, by its exact text. -/
def parsedOrHelper? (fn : Function) : Bool :=
  match fn.params, fn.body with
  | ["result", "fallback"],
    [.ret (some (.cond (.bin .strictEq (.var "result") .undef) (.var "fallback") (.var "result")))] => true
  | _, _ => false

theorem parsedOr_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : parsedOrHelper? fn = true)
    (r w : Value) (h : Heap) :
    callFunction 10 p path g [r, w] h = .ok (if r = .undef then w else r, h) := by
  unfold parsedOrHelper? at hg
  split at hg
  · rename_i hp hb
    simp only [callFunction.eq_2, hr, hp, hb, bindParams]
    by_cases hu : r = .undef
    · subst hu; simp [execList, execStmt, evalExpr, lookup, List.find?, binary, bind, Except.bind, pure, Except.pure]
    · simp [execList, execStmt, evalExpr, lookup, List.find?, binary, hu, bind, Except.bind, pure, Except.pure]
  · cases hg

end JsCore.ParseHelper
