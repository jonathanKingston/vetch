import AeneasJsCoreSound

/-!
# A wider reading of Aeneas scalar trees

`AeneasJsCoreScalar.toTree` reads Aeneas locals one for one as JavaScript
locals. Emitted code does not always keep every Aeneas local: a pure step
(a cast, a slice length) is inlined where it is used. `readT` reads a tree with
an environment that maps each Aeneas local to a JsCore expression, so a pure
`let` is substituted and only effectful steps (checked arithmetic, a byte read)
become JavaScript locals. It also reads `u8` and `usize` values, casts that keep
the value (to `u32` or `usize`), byte-slice lengths and byte reads.

`readT_sound` is proved once for every tree. Values are related by `Enc`: a
number is the same JavaScript number, a byte slice is a reference to a heap
cell holding the same bytes. A failure other than `undef` and an out-of-bounds
read is a JavaScript panic. An out-of-bounds read is left without a claim:
JsCore (like JavaScript) has no checked index, so emitted code is only sound
there if it guards the read itself.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace AeneasJsCoreRead
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym

abbrev AValue := AeneasScalar.Value

/-! ## Values -/

/-- The number a `u32`, `u8` or `usize` value stands for. -/
def numOf : AValue → Option Nat
  | .uint x => some x.val
  | .byte x => some x.val
  | .usize x => some x.val
  | _ => none

/-- How an Aeneas value is seen by JavaScript. -/
def Enc (ctx : Ctx) : AValue → Value → Prop
  | .uint x, w => w = .num x.val
  | .byte x, w => w = .num x.val
  | .usize x, w => w = .num x.val ∧ (x.val : Int) ≤ u32Max
  | .boolean b, w => w = .bool b
  | .bytes s, w => ∃ a, w = .ref a ∧ ctx.heap[a]? = some (.bytes (s.val.map (·.val))) ∧
      (s.val.length : Int) ≤ u32Max
  | .optNone, w => w = .null
  | .unit _, w => w = .undef
  -- A field-less enum is its discriminant.
  | .enumeration _ x, w => w = .num x.val
  -- A `u64` is a BigInt.
  | .long x, w => w = .big x.val
  -- A `String` is a JavaScript string of the same characters.
  | .string s, w => w = .str s
  | _, _ => False

theorem enc_num {ctx : Ctx} {v : AValue} {w : Value} {n : Nat} (he : Enc ctx v w) (hn : numOf v = some n) :
    w = .num n := by
  cases v <;> simp [numOf] at hn <;> simp [Enc] at he <;> subst hn
  all_goals first | exact he | exact he.1

/-! ## Expressions -/

/-- Read an Aeneas expression; Aeneas local `i` is `env[i]`. -/
def readE (env : List SExpr) : AeneasScalar.ScalarExpr → Option SExpr
  | .param i => some (.param i)
  | .local i => env[i]?
  | .literal v => some (.lit v.val)
  | .byteLiteral v => some (.lit v.val)
  | .enumLiteral _ tag => some (.lit tag.val)
  | .boolean b => some (.boolean b)
  | .less a b => return .less (← readE env a) (← readE env b)
  | .greater a b => return .greater (← readE env a) (← readE env b)
  | .lessEqual a b => return .lessEq (← readE env a) (← readE env b)
  | .greaterEqual a b => return .greaterEq (← readE env a) (← readE env b)
  | .equal a b => return .equal (← readE env a) (← readE env b)
  | .different a b => return .different (← readE env a) (← readE env b)
  | .not a => return .not (← readE env a)
  | .cast .usize a => readE env a
  | .cast .u32 a => readE env a
  -- `x as u8` is `x % 256` in JavaScript.
  | .cast .u8 a => return .rem (← readE env a) (.lit 256)
  | .byteSliceLength (.param i) => some (.byteLen i)
  | _ => none

/-- The arguments seen from JavaScript. -/
def ArgsRel (ctx : Ctx) (P : List AValue) : Prop :=
  ∀ (i : Nat) v, P[i]? = some v → ∃ w, ctx.args[i]? = some w ∧ Enc ctx v w

/-- The Aeneas locals seen through the environment. -/
def LocalsRel (ctx : Ctx) (JL : List Value) (env : List SExpr) (L : List AValue) : Prop :=
  env.length = L.length ∧ ∀ (i : Nat) v s, L[i]? = some v → env[i]? = some s →
    ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w

-- The evaluator also orders signed inputs. This JavaScript checker has
-- only unsigned numeric encodings. Derive the exclusion from the actual
-- operand relation so that no new premise is required of the caller.
theorem excludes_signed {ctx : Ctx} {a : Option AValue} {e : Option Value}
    (h : ∀ v, a = some v → ∃ w, e = some w ∧ Enc ctx v w) :
    ∀ x : I32, a ≠ some (.signed x) := by
  intro x hx
  obtain ⟨_, _, henc⟩ := h _ hx
  exact henc

theorem less_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (ha : ∀ x : I32, AeneasScalar.evalExpr P L a ≠ some (.signed x))
    (h : AeneasScalar.evalExpr P L (.less a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n < m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy; exact (ha x hx).elim)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem greater_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.greater a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n > m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem lessEqual_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (ha : ∀ x : I32, AeneasScalar.evalExpr P L a ≠ some (.signed x))
    (h : AeneasScalar.evalExpr P L (.lessEqual a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n ≤ m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy; exact (ha x hx).elim)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem greaterEqual_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.greaterEqual a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n ≥ m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem equal_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.equal a b) = some r) :
    ∃ va vb q, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      AeneasScalar.equalValues va vb = some q ∧ r = .boolean q := by
  simp only [AeneasScalar.evalExpr] at h
  cases ha : AeneasScalar.evalExpr P L a <;> cases hb : AeneasScalar.evalExpr P L b <;>
    simp [ha, hb, Bind.bind, Option.bind] at h
  rename_i va vb
  cases hq : AeneasScalar.equalValues va vb <;> simp [hq, Pure.pure] at h
  exact ⟨va, vb, _, rfl, rfl, hq, h.symm⟩

theorem different_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.different a b) = some r) :
    ∃ va vb q, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      AeneasScalar.equalValues va vb = some q ∧ r = .boolean !q := by
  simp only [AeneasScalar.evalExpr] at h
  cases ha : AeneasScalar.evalExpr P L a <;> cases hb : AeneasScalar.evalExpr P L b <;>
    simp [ha, hb, Bind.bind, Option.bind] at h
  rename_i va vb
  cases hq : AeneasScalar.equalValues va vb <;> simp [hq, Pure.pure] at h
  exact ⟨va, vb, _, rfl, rfl, hq, h.symm⟩

theorem equal_enc {ctx : Ctx} {va vb : AValue} {wa wb : Value} {q : Bool} (ea : Enc ctx va wa) (eb : Enc ctx vb wb)
    (hq : AeneasScalar.equalValues va vb = some q) (same : Bool) :
    equalValues same (some wa) (some wb) = some (.bool (if same then q else !q)) := by
  cases va <;> cases vb <;> simp [AeneasScalar.equalValues] at hq <;> simp [Enc] at ea eb
  all_goals
    first
    | (obtain ⟨ea, -⟩ := ea; obtain ⟨eb, -⟩ := eb; subst ea eb; subst hq; cases same <;>
        simp [equalValues, UScalar.eq_equiv, Bool.beq_eq_decide_eq])
    | (subst ea eb; subst hq; cases same <;>
        simp [equalValues, UScalar.eq_equiv, Bool.beq_eq_decide_eq])

theorem cmp_enc {ctx : Ctx} {va vb : AValue} {wa wb : Value} {n m : Nat} (op : Int → Int → Bool)
    (ea : Enc ctx va wa) (eb : Enc ctx vb wb) (hn : numOf va = some n) (hm : numOf vb = some m) :
    compareNum op (some wa) (some wb) = some (.bool (op n m)) := by
  rw [enc_num ea hn, enc_num eb hm]; rfl

theorem u32_val_le (x : U32) : (x.val : Int) ≤ u32Max := by
  have := x.hBounds; unfold u32Max; simp [U32.size, UScalarTy.numBits] at this ⊢; omega

theorem cast_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  simp [UScalar.cast_val_eq]; cases System.Platform.numBits_eq <;> simp [*] <;> scalar_tac

theorem cast_u32_u8_val (x : U8) : (UScalar.cast .U32 x).val = x.val := by
  simp [UScalar.cast_val_eq]; scalar_tac

theorem cast_u32_u32_val (x : U32) : (UScalar.cast .U32 x).val = x.val := by
  simp [UScalar.cast_val_eq]

theorem cast_u32_usize_val (x : Usize) (h : (x.val : Int) ≤ u32Max) : (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq]; unfold u32Max at h
  apply Nat.mod_eq_of_lt; simp [UScalarTy.numBits]; omega

theorem cast_u8_u32_val (x : U32) : ((UScalar.cast .U8 x).val : Int) = (x.val : Int) % 256 := by
  simp [UScalar.cast_val_eq]

theorem cast_u8_u8_val (x : U8) : ((UScalar.cast .U8 x).val : Int) = (x.val : Int) % 256 := by
  simp [UScalar.cast_val_eq]; have := x.hBounds; simp at this; omega

section
variable (ctx : Ctx) (P : List AValue) (JL : List Value) (env : List SExpr) (L : List AValue)

theorem readE_sound (hP : ArgsRel ctx P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AeneasScalar.ScalarExpr) (s : SExpr), readE env e = some s → ∀ v,
      AeneasScalar.evalExpr P L e = some v → ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w
  | .param i, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    obtain ⟨w, hw, ew⟩ := hP i v hv
    exact ⟨w, by simp [evalE, hw], ew⟩
  | .local i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    exact hL.2 i v s hv hs
  | .literal n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .byteLiteral n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .boolean b, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨_, by simp [evalE], rfl⟩
  | .not a, s, hs, v, hv => by
    cases ha : readE env a <;> simp [readE, ha] at hs
    subst hs
    rename_i sa
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
      obtain ⟨wa, ewa, enc⟩ := readE_sound hP hL a sa ha va hva
      cases va <;> simp [hva] at hv
      subst hv
      simp [Enc] at enc; subst enc
      exact ⟨_, by simp [evalE, ewa], rfl⟩
  | .less a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := less_cases
      (AeneasJsCoreRead.excludes_signed (readE_sound hP hL a sa ha)) hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_5, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greater a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greater_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_6, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .lessEqual a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := lessEqual_cases
      (AeneasJsCoreRead.excludes_signed (readE_sound hP hL a sa ha)) hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_7, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greaterEqual a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greaterEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_8, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .equal a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := equal_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_9, ewa, ewb, equal_enc ea eb hq true]; simp
  | .different a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := different_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_10, ewa, ewb, equal_enc ea eb hq false]; simp
  | .cast t a, s, hs, v, hv => by
    cases t <;> try (simp [readE] at hs; done)
    case u8 =>
      simp only [readE, Bind.bind, Option.bind] at hs
      cases hsa : readE env a with
      | none => simp [hsa] at hs
      | some sa =>
      simp only [hsa, Pure.pure, Option.some.injEq] at hs; subst hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa hsa va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;> subst ea
        case uint x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          simp [evalE, ewa, u32Max, cast_u8_u32_val]
        case byte x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          have hb := x.hBounds; simp at hb
          simp [evalE, ewa, u32Max, cast_u8_u8_val]; omega
    all_goals
      simp only [readE] at hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a s hs va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;>
          (try obtain ⟨ea, hle⟩ := ea) <;> (try subst ea)
        all_goals refine ⟨_, ewa, ?_⟩
        all_goals simp [Enc, cast_u32_u32_val, cast_u32_u8_val, cast_usize_val, u32_val_le]
        all_goals (simp only [u32Max] at hle; omega)
  | .byteSliceLength x, s, hs, v, hv => by
    cases x <;> try (simp [readE] at hs; done)
    rename_i i
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : P[i]? with
    | none => simp [hpi] at hv
    | some pv =>
      obtain ⟨w, hw, ew⟩ := hP i pv hpi
      cases pv <;> simp [hpi] at hv
      subst hv
      rename_i sl
      obtain ⟨a, rfl, ha, hlen⟩ := ew
      refine ⟨.num sl.val.length, ?_, ?_⟩
      · simp [evalE, bytesOf, hw, ha, hlen]
      · simp [Enc, Slice.len_val, hlen]
  | .unit, _, hs, _, _ => by simp [readE] at hs
  | .record .., _, hs, _, _ => by simp [readE] at hs
  | .field .., _, hs, _, _ => by simp [readE] at hs
  | .checked .., _, hs, _, _
  | .wrap .., _, hs, _, _
  | .word .., _, hs, _, _ | .complement .., _, hs, _, _ => by simp [readE] at hs
  | .vectorEmpty .., _, hs, _, _ => by simp [readE] at hs
  | .enumLiteral id tag, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((tag.val : Nat) : Int) ≤ u32Max := by have := tag.isLt; unfold u32Max; omega
    exact ⟨.num (tag.val : Nat), by simp [evalE, this], by simp [Enc, U32.ofNatCore]⟩
  | .optionalU32None .., _, hs, _, _ => by simp [readE] at hs
  | .optionalU32Some .., _, hs, _, _ => by simp [readE] at hs
  | .vectorLength .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultOk .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultErr .., _, hs, _, _ => by simp [readE] at hs
  | .strLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordNone .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordSome .., _, hs, _, _ => by simp [readE] at hs
  | .enumTag .., _, hs, _, _ => by simp [readE] at hs
  | .none .., _, hs, _, _ => by simp [readE] at hs
  | .resultOk .., _, hs, _, _ => by simp [readE] at hs
  | .resultErr .., _, hs, _, _ => by simp [readE] at hs
  | .signedLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .some .., _, hs, _, _ | .narrowLong .., _, hs, _, _ => by simp [readE] at hs

end

/-! ## Locals that survive new JavaScript locals -/

theorem evalE_append (ctx : Ctx) (JL X : List Value) :
    ∀ (s : SExpr) (w : Value), evalE ctx JL s = some w → evalE ctx (JL ++ X) s = some w := by
  intro s
  induction s with
  | param i => intro w h; simpa [evalE] using h
  | «local» i =>
    intro w h
    simp only [evalE] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  | lit n => intro w h; simpa [evalE] using h
  | boolean b => intro w h; simpa [evalE] using h
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb =>
    intro w h
    simp only [evalE] at h ⊢
    cases ha : evalE ctx JL a <;> cases hb : evalE ctx JL b <;> rw [ha, hb] at h <;>
      first | (simp [compareNum] at h; done) | (rw [iha _ ha, ihb _ hb]; exact h)
  | equal a b iha ihb | different a b iha ihb =>
    intro w h
    simp only [evalE] at h ⊢
    cases ha : evalE ctx JL a <;> cases hb : evalE ctx JL b <;> rw [ha, hb] at h <;>
      first | (simp [equalValues] at h; done) | (rw [iha _ ha, ihb _ hb]; exact h)
  | plus a b iha ihb | rem a b iha ihb | bit _ a b iha ihb | sum _ a b iha ihb | shl a b iha ihb | shr a b iha ihb
  | concat a b iha ihb =>
    intro w h
    simp only [evalE] at h ⊢
    cases ha : evalE ctx JL a <;> cases hb : evalE ctx JL b <;> rw [ha, hb] at h <;>
      first | (simp at h; done) | (rw [iha _ ha, ihb _ hb]; exact h)
  | not a iha | toU32 a iha | toBig a iha | narrowBig _ a iha =>
    intro w h
    simp only [evalE] at h ⊢
    cases ha : evalE ctx JL a <;> rw [ha] at h <;>
      first | (simp at h; done) | (rw [iha _ ha]; exact h)
  | parseOr sg a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE ctx JL a with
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
  | byteLen i => intro w h; simpa [evalE] using h
  | null => intro w h; simpa [evalE] using h
  | undef => intro w h; simpa [evalE] using h
  | str _ => intro w h; simpa [evalE] using h
  | pfield _ _ => intro w h; simpa [evalE] using h
  | tagIs _ _ => intro w h; simpa [evalE] using h
  | big _ => intro w h; simpa [evalE] using h
  | byteAt i e ih =>
    intro w h
    simp only [evalE] at h ⊢
    cases he : evalE ctx JL e <;> rw [he] at h
    · cases hb : bytesOf ctx i <;> rw [hb] at h <;> simp at h
    · rw [ih _ he]; exact h
  | mapHas _ _ _ _ _ | mapGet _ _ _ _ _ | mapSize _ _ _ =>
    intro w h; exact JsCore.Scalar.evalE_append ctx JL X _ w h

theorem localsRel_pure {ctx : Ctx} {JL : List Value} {env : List SExpr} {L : List AValue}
    (h : LocalsRel ctx JL env L) {s : SExpr} {v : AValue} {w : Value}
    (hs : evalE ctx JL s = some w) (hv : Enc ctx v w) :
    LocalsRel ctx JL (env ++ [s]) (L ++ [v]) := by
  refine ⟨by simp [h.1], fun i u t hu ht => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hu
    rw [List.getElem?_append_left (by rw [h.1]; exact hi)] at ht
    exact h.2 i u t hu ht
  · have hi' : i = L.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1; simp at this; omega
    subst hi'
    simp at hu
    rw [← h.1] at ht; simp at ht
    subst hu ht
    exact ⟨w, hs, hv⟩

theorem localsRel_push {ctx : Ctx} {JL : List Value} {env : List SExpr} {L : List AValue}
    (h : LocalsRel ctx JL env L) {v : AValue} {w : Value} (hv : Enc ctx v w) :
    LocalsRel ctx (JL ++ [w]) (env ++ [.local JL.length]) (L ++ [v]) := by
  refine ⟨by simp [h.1], fun i u t hu ht => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hu
    rw [List.getElem?_append_left (by rw [h.1]; exact hi)] at ht
    obtain ⟨w', e', enc⟩ := h.2 i u t hu ht
    exact ⟨w', evalE_append ctx JL [w] t w' e', enc⟩
  · have hi' : i = L.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1; simp at this; omega
    subst hi'
    simp at hu
    rw [← h.1] at ht; simp at ht
    subst hu ht
    exact ⟨w, by simp [evalE], hv⟩

/-! ## Conditions and trees -/

def readC (env : List SExpr) : AeneasScalar.Condition → Option Cond
  | .atom e => return .atom (← readE env e)
  | .less a b => return .less (← readE env a) (← readE env b)
  | .greater a b => return .greater (← readE env a) (← readE env b)

theorem readC_expr (env : List SExpr) : ∀ (c : AeneasScalar.Condition) (c' : Cond), readC env c = some c' →
    readE env (AeneasJsCoreSound.condExpr c) = some c'.expr
  | .atom e, c', h => by
    cases he : readE env e <;> simp [readC, he] at h; subst h; simp [AeneasJsCoreSound.condExpr, Cond.expr, he]
  | .less x y, c', h => by
    cases hx : readE env x <;> cases hy : readE env y <;> simp [readC, hx, hy] at h
    subst h; simp [AeneasJsCoreSound.condExpr, Cond.expr, readE, hx, hy]
  | .greater x y, c', h => by
    cases hx : readE env x <;> cases hy : readE env y <;> simp [readC, hx, hy] at h
    subst h; simp [AeneasJsCoreSound.condExpr, Cond.expr, readE, hx, hy]

/-- Read a tree; `n` is the number of JavaScript locals in scope. -/
def readT : List SExpr → Nat → AeneasScalar.Tree → Option Tree
  | env, _, .ret e => return .ret (← readE env e)
  | env, _, .add a b => return .arith .add (← readE env a) (← readE env b)
  | env, _, .sub a b => return .arith .sub (← readE env a) (← readE env b)
  | env, n, .branch c yes no => return .branch (← readC env c) (← readT env n yes) (← readT env n no)
  | env, n, .bind _ (.ret e) body => do readT (env ++ [← readE env e]) n body
  | env, n, .bind .u32 (.add a b) body =>
    return .bind .add (← readE env a) (← readE env b) (← readT (env ++ [.local n]) (n + 1) body)
  | env, n, .bind .u32 (.sub a b) body =>
    return .bind .sub (← readE env a) (← readE env b) (← readT (env ++ [.local n]) (n + 1) body)
  | env, n, .bind .u8 (.byteSliceGet (.param p) i) body =>
    return .let_ (.byteAt p (← readE env i)) (← readT (env ++ [.local n]) (n + 1) body)
  | _, _, .panic => some .panic
  | _, _, _ => none

/-- The Aeneas tree of a checked operation. -/
def opTree : Op → AeneasScalar.ScalarExpr → AeneasScalar.ScalarExpr → AeneasScalar.Tree
  | .add, a, b => .add a b
  | .sub, a, b => .sub a b
  | .div, a, b => .div a b
  | .rem, a, b => .rem a b
  | .mul, a, b => .mul a b

/-- How an Aeneas result and a JsCore outcome correspond. -/
def Rel (ctx : Ctx) (r : Result AValue) (o : Outcome) : Prop :=
  (∀ v, r = .ok v → ∃ w, o = .ok w ∧ Enc ctx v w) ∧
  (∀ e, r = .fail e → e ≠ .undef → e ≠ .arrayOutOfBounds → o = .panic)

theorem rel_undef (ctx : Ctx) (o : Outcome) : Rel ctx (.fail .undef) o :=
  ⟨fun v e => by simp at e, fun e h ne => by simp at h; exact absurd h.symm ne⟩

section
variable (ctx : Ctx) (P : List AValue) (JL : List Value) (env : List SExpr) (L : List AValue)

theorem readC_sound (hP : ArgsRel ctx P) (hL : LocalsRel ctx JL env L) (c : AeneasScalar.Condition)
    (c' : Cond) (hc : readC env c = some c') (b : Bool)
    (hb : AeneasScalar.evalCondition P L c = some b) :
    evalE ctx JL c'.expr = some (.bool b) := by
  obtain ⟨w, ew, enc⟩ := readE_sound ctx P JL env L hP hL _ _ (readC_expr env c c' hc) _
    (AeneasJsCoreSound.condExpr_eval P L c b hb)
  simp [Enc] at enc; subst enc; exact ew

theorem arith_rel (hP : ArgsRel ctx P) (hL : LocalsRel ctx JL env L) (op : Op)
    (a b : AeneasScalar.ScalarExpr) (sa sb : SExpr) (ha : readE env a = some sa) (hb : readE env b = some sb) :
    Rel ctx (AeneasScalar.evalWith P L (opTree op a b))
      (checked op (evalE ctx JL sa) (evalE ctx JL sb)) := by
  cases hva : AeneasScalar.evalExpr P L a with
  | none => cases op <;> simp only [opTree, AeneasScalar.evalWith, hva] <;> exact rel_undef _ _
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none => cases op <;> simp only [opTree, AeneasScalar.evalWith, hva, hvb] <;>
      exact rel_undef _ _
  | some vb =>
  obtain ⟨wa, ea, enca⟩ := readE_sound ctx P JL env L hP hL a sa ha va hva
  obtain ⟨wb, eb, encb⟩ := readE_sound ctx P JL env L hP hL b sb hb vb hvb
  cases va <;> cases vb <;>
    (try (cases op <;> simp only [opTree, AeneasScalar.evalWith, hva, hvb] <;>
      exact rel_undef _ _))
  all_goals try exact False.elim enca
  rename_i x y
  simp [Enc] at enca encb; subst enca encb
  rw [ea, eb]
  have hb : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u32Max :=
    ⟨by omega, u32_val_le x, by omega, u32_val_le y⟩
  cases op with
  | add =>
    simp only [opTree, AeneasScalar.evalWith, hva, hvb]
    by_cases room : x.val + y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.add_ok x y room
      have c : 0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => ?_, fun e he _ _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, hzv]⟩
    · have c : ¬ (0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.add_fail x y (by omega), Functor.map] at hv,
        fun e _ _ _ => AeneasJsCoreSound.checked_panic _ _ _ hb c⟩
  | sub =>
    simp only [opTree, AeneasScalar.evalWith, hva, hvb]
    by_cases room : y.val ≤ x.val
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.sub_ok x y room
      have c : 0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; have := u32_val_le x; omega
      refine ⟨fun v hv => ?_, fun e he _ _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply]; omega⟩
    · have c : ¬ (0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.sub_fail x y (by omega), Functor.map] at hv,
        fun e _ _ _ => AeneasJsCoreSound.checked_panic _ _ _ hb c⟩
  | div =>
    simp only [opTree, AeneasScalar.evalWith, hva, hvb]
    by_cases room : y.val = 0
    · have c : ¬ (0 ≤ Op.div.apply x.val y.val ∧ Op.div.apply x.val y.val ≤ u32Max) := by
        simp [Op.apply, room]
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.div_fail x y room, Functor.map] at hv,
        fun e _ _ _ => AeneasJsCoreSound.checked_panic _ _ _ hb c⟩
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.div_ok x y room
      have hy0 : (y.val : Int) ≠ 0 := by omega
      have c : 0 ≤ Op.div.apply x.val y.val ∧ Op.div.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply, hy0, ite_false]
        exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.le_trans (Int.ediv_le_self _ (by omega)) (u32_val_le x)⟩
      refine ⟨fun v hv => ?_, fun e he _ _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, room, hzv]⟩
  | rem =>
    simp only [opTree, AeneasScalar.evalWith, hva, hvb]
    by_cases room : y.val = 0
    · have c : ¬ (0 ≤ Op.rem.apply x.val y.val ∧ Op.rem.apply x.val y.val ≤ u32Max) := by
        simp [Op.apply, room]
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.rem_fail x y room, Functor.map] at hv,
        fun e _ _ _ => AeneasJsCoreSound.checked_panic _ _ _ hb c⟩
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.rem_ok x y room
      have hy0 : (y.val : Int) ≠ 0 := by omega
      have c : 0 ≤ Op.rem.apply x.val y.val ∧ Op.rem.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply, hy0, ite_false]
        have := Int.emod_nonneg (x.val : Int) hy0
        have := Int.emod_lt_of_pos (x.val : Int) (by omega : (0 : Int) < y.val)
        have := u32_val_le y
        omega
      refine ⟨fun v hv => ?_, fun e he _ _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, room, hzv]⟩
  | mul =>
    simp only [opTree, AeneasScalar.evalWith, hva, hvb]
    by_cases room : x.val * y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.mul_ok x y room
      have c : 0 ≤ Op.mul.apply x.val y.val ∧ Op.mul.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room
        exact ⟨Int.mul_nonneg (by omega) (by omega), by exact_mod_cast room⟩
      refine ⟨fun v hv => ?_, fun e he _ _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, hzv]⟩
    · have c : ¬ (0 ≤ Op.mul.apply x.val y.val ∧ Op.mul.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room
        intro ⟨_, h⟩; exact room (by exact_mod_cast h)
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.mul_fail x y (by omega), Functor.map] at hv,
        fun e _ _ _ => AeneasJsCoreSound.checked_panic _ _ _ hb c⟩

end

/-! ## Binding -/

theorem bind_rel (ctx : Ctx) (op : Op) (sa sb : SExpr) (body : Tree) (JL : List Value)
    (x : Result AValue) (f : AValue → Result AValue)
    (R : Rel ctx x (checked op (evalE ctx JL sa) (evalE ctx JL sb)))
    (IH : ∀ y w, Enc ctx y w → Rel ctx (f y) (evalT ctx (JL ++ [w]) body)) :
    Rel ctx (do let y ← x; f y) (evalT ctx JL (.bind op sa sb body)) := by
  rw [evalT.eq_4]
  generalize checked op (evalE ctx JL sa) (evalE ctx JL sb) = o at R ⊢
  constructor
  · intro v hv
    obtain ⟨y, hx, hf⟩ := AeneasJsCoreSound.bind_eq_ok x f v hv
    obtain ⟨w, ho, enc⟩ := R.1 y hx
    subst ho
    exact (IH y w enc).1 v hf
  · intro e he ne nb
    rcases AeneasJsCoreSound.bind_eq_fail x f e he with hx | ⟨y, hx, hf⟩
    · rw [R.2 e hx ne nb]
    · obtain ⟨w, ho, enc⟩ := R.1 y hx
      subst ho
      exact (IH y w enc).2 e hf ne nb

theorem byteGet_rel (ctx : Ctx) (P : List AValue) (JL : List Value) (env : List SExpr) (L : List AValue)
    (hP : ArgsRel ctx P) (hL : LocalsRel ctx JL env L) (p : Nat) (i : AeneasScalar.ScalarExpr) (si : SExpr)
    (hi : readE env i = some si) (body : Tree) (f : AValue → Result AValue)
    (IH : ∀ y w, Enc ctx y w → Rel ctx (f y) (evalT ctx (JL ++ [w]) body)) :
    Rel ctx (do let y ← AeneasScalar.evalWith P L (.byteSliceGet (.param p) i); f y)
      (evalT ctx JL (.let_ (.byteAt p si) body)) := by
  simp only [AeneasScalar.evalWith, AeneasScalar.evalExpr]
  cases hpp : P[p]? with
  | none => simp only [bind_tc_fail]; exact rel_undef _ _
  | some pv =>
  cases hvi : AeneasScalar.evalExpr P L i with
  | none => cases pv <;> simp only [bind_tc_fail] <;> exact rel_undef _ _
  | some vi =>
  cases pv <;> cases vi <;> (try (simp only [bind_tc_fail]; exact rel_undef _ _))
  rename_i sl ix
  obtain ⟨w, hw, a, rfl, ha, hlen⟩ := hP p _ hpp
  obtain ⟨wi, ewi, enci⟩ := readE_sound ctx P JL env L hP hL i si hi _ hvi
  simp [Enc] at enci
  obtain ⟨rfl, -⟩ := enci
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
  cases hx : sl.val[ix.val]? with
  | none =>
    simp only [bind_tc_fail]
    exact ⟨fun v hv => by simp at hv, fun e he _ nb => by simp at he; exact absurd he.symm nb⟩
  | some x =>
    simp only [bind_tc_ok, Functor.map, pure_tc_eq]
    have hb : (List.map (·.val) sl.val)[ix.val]? = some x.val := by simp [hx]
    have hx255 : x.val ≤ 255 := by have := x.hBounds; simp [U8.size] at this; omega
    have ev : evalE ctx JL (.byteAt p si) = some (.num x.val) := by
      rw [evalE.eq_14]
      simp [bytesOf, hw, ha, ewi, hb, hx255]
    rw [evalT.eq_10, ev]
    simp only [bind_tc_ok]
    exact IH (.byte x) (.num x.val) rfl

/-! ## Trees -/

/-- **The wider reading preserves meaning**, for every tree. -/
theorem readT_sound (ctx : Ctx) (P : List AValue) (hP : ArgsRel ctx P) :
    ∀ (t : AeneasScalar.Tree) (env : List SExpr) (JL : List Value) (L : List AValue) (t' : Tree),
      readT env JL.length t = some t' → LocalsRel ctx JL env L →
      Rel ctx (AeneasScalar.evalWith P L t) (evalT ctx JL t')
  | .ret e, env, JL, L, t', h, hL => by
    cases he : readE env e <;> simp [readT, he] at h
    subst h; rename_i se
    cases hv : AeneasScalar.evalExpr P L e with
    | none => simp only [AeneasScalar.evalWith, hv]; exact rel_undef _ _
    | some v =>
      obtain ⟨w, ew, enc⟩ := readE_sound ctx P JL env L hP hL e se he v hv
      simp only [AeneasScalar.evalWith, hv, evalT.eq_1, ew]
      exact ⟨fun u hu => by simp at hu; subst hu; exact ⟨w, rfl, enc⟩, fun e' he' _ _ => by simp at he'⟩
  | .add a b, env, JL, L, t', h, hL => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readT, ha, hb] at h
    subst h; rename_i sa sb
    rw [evalT.eq_2]
    have := arith_rel ctx P JL env L hP hL .add a b sa sb ha hb
    simpa only [opTree] using this
  | .sub a b, env, JL, L, t', h, hL => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readT, ha, hb] at h
    subst h; rename_i sa sb
    rw [evalT.eq_2]
    have := arith_rel ctx P JL env L hP hL .sub a b sa sb ha hb
    simpa only [opTree] using this
  | .branch c yes no, env, JL, L, t', h, hL => by
    cases hc : readC env c <;> cases hy : readT env JL.length yes <;> cases hn : readT env JL.length no <;>
      simp [readT, hc, hy, hn] at h
    subst h; rename_i c' y' n'
    cases hb : AeneasScalar.evalCondition P L c with
    | none => simp only [AeneasScalar.evalWith, hb]; exact rel_undef _ _
    | some bb =>
      have ec := readC_sound ctx P JL env L hP hL c c' hc bb hb
      rw [evalT.eq_3, ec]
      cases bb
      · simp only [AeneasScalar.evalWith, hb, Bool.false_eq_true, ↓reduceIte]
        exact readT_sound ctx P hP no env JL L n' hn hL
      · simp only [AeneasScalar.evalWith, hb, ↓reduceIte]
        exact readT_sound ctx P hP yes env JL L y' hy hL
  | .bind ty value body, env, JL, L, t', h, hL => by
    cases value
    case ret e =>
      cases he : readE env e <;> simp [readT, he] at h
      rename_i se
      cases hv : AeneasScalar.evalExpr P L e with
      | none =>
        simp only [AeneasScalar.evalWith, hv, bind_tc_fail]; exact rel_undef _ _
      | some v =>
        obtain ⟨w, ew, enc⟩ := readE_sound ctx P JL env L hP hL e se he v hv
        simp only [AeneasScalar.evalWith, hv, bind_tc_ok]
        exact readT_sound ctx P hP body (env ++ [se]) JL (L ++ [v]) t' h (localsRel_pure hL ew enc)
    case add a b =>
      cases ty <;> try (simp [readT] at h; done)
      cases ha : readE env a <;> cases hb : readE env b <;> cases hbody : readT (env ++ [.local JL.length]) (JL.length + 1) body <;>
        simp [readT, ha, hb, hbody] at h
      subst h; rename_i sa sb body'
      have R := arith_rel ctx P JL env L hP hL .add a b sa sb ha hb
      simp only [opTree] at R
      exact bind_rel ctx .add sa sb body' JL _ _ R (fun y w enc =>
        readT_sound ctx P hP body _ (JL ++ [w]) (L ++ [y]) body' (by simpa using hbody) (localsRel_push hL enc))
    case sub a b =>
      cases ty <;> try (simp [readT] at h; done)
      cases ha : readE env a <;> cases hb : readE env b <;> cases hbody : readT (env ++ [.local JL.length]) (JL.length + 1) body <;>
        simp [readT, ha, hb, hbody] at h
      subst h; rename_i sa sb body'
      have R := arith_rel ctx P JL env L hP hL .sub a b sa sb ha hb
      simp only [opTree] at R
      exact bind_rel ctx .sub sa sb body' JL _ _ R (fun y w enc =>
        readT_sound ctx P hP body _ (JL ++ [w]) (L ++ [y]) body' (by simpa using hbody) (localsRel_push hL enc))
    case byteSliceGet sl i =>
      cases ty <;> try (simp [readT] at h; done)
      cases sl <;> try (simp [readT] at h; done)
      rename_i p
      cases hi : readE env i <;> cases hbody : readT (env ++ [.local JL.length]) (JL.length + 1) body <;>
        simp [readT, hi, hbody] at h
      subst h; rename_i si body'
      exact byteGet_rel ctx P JL env L hP hL p i si hi body' _ (fun y w enc =>
        readT_sound ctx P hP body _ (JL ++ [w]) (L ++ [y]) body' (by simpa using hbody) (localsRel_push hL enc))
    all_goals (cases ty <;> simp [readT] at h)
  | .panic, env, JL, L, t', h, _ => by
    simp [readT] at h; subst h
    refine ⟨fun v hv => by simp [AeneasScalar.evalWith] at hv, fun e _ _ _ => ?_⟩
    rw [evalT.eq_5]
  | .matchEnum .., _, _, _, _, h, _ => by simp [readT] at h
  | .matchEnumResult .., _, _, _, _, h, _ => by simp [readT] at h
  | .matchOptionalU32 .., _, _, _, _, h, _ => by simp [readT] at h
  | .matchOptionalRecord .., _, _, _, _, h, _ => by simp [readT] at h
  | .assertFail .., _, _, _, _, h, _ => by simp [readT] at h
  | .call .., _, _, _, _, h, _ => by simp [readT] at h
  | .byteSliceGet .., _, _, _, _, h, _ => by simp [readT] at h
  | .wordArrayGet .., _, _, _, _, h, _ => by simp [readT] at h
  | .vectorIndex .., _, _, _, _, h, _ => by simp [readT] at h
  | .signedRem .., _, _, _, _, h, _ => by simp [readT] at h
  | .trySignedRem .., _, _, _, _, h, _ => by simp [readT] at h
  | .arithmetic .., _, _, _, _, h, _ => by simp [readT] at h
  | .negate .., _, _, _, _, h, _ => by simp [readT] at h
  | .shift .., _, _, _, _, h, _ => by simp [readT] at h
  | .vectorRemoveFront .., _, _, _, _, h, _ => by simp [readT] at h
  | .vectorAppend .., _, _, _, _, h, _ => by simp [readT] at h
  | .text .., _, _, _, _, h, _ => by simp [readT] at h
  | .loop .., _, _, _, _, h, _ => by simp [readT] at h
  | .matchOption .., _, _, _, _, h, _ => by simp [readT] at h
  | .matchResult .., _, _, _, _, h, _ => by simp [readT] at h

/-! ## Exports -/

/-- Argument kinds a JavaScript export takes. -/
def Good : AValue → Prop
  | .uint _ => True
  | .boolean _ => True
  | .byte _ => True
  | .bytes s => (s.val.length : Int) ≤ u32Max
  | .long _ => True
  | _ => False

def input : AValue → Input
  | .uint x => .num x.val
  | .boolean b => .bool b
  | .byte x => .num x.val
  | .bytes s => .bytes (s.val.map (·.val))
  | .long x => .big x.val
  | _ => .undef

def tyOf : AValue → Ty
  | .uint _ => .u32
  | .boolean _ => .bool
  | .byte _ => .u8
  | .long _ => .u64
  | _ => .bytes

/-- `Enc` depends only on the heap, and only on cells already there. -/
theorem enc_mono {c c' : Ctx} (hh : ∀ (a : Nat) x, c.heap[a]? = some x → c'.heap[a]? = some x)
    {v : AValue} {w : Value} (he : Enc c v w) : Enc c' v w := by
  cases v <;> simp [Enc] at he ⊢ <;> try exact he
  obtain ⟨a, rfl, ha, hl⟩ := he
  exact ⟨a, rfl, hh a _ ha, hl⟩

theorem alloc_rel : ∀ (args : List AValue) (h : Heap), (∀ v ∈ args, Good v) →
    ∃ ws h', allocateAll h (args.map input) = (ws, h ++ h') ∧ ws.length = args.length ∧
      ∀ (i : Nat) v, args[i]? = some v → ∃ w, ws[i]? = some w ∧
        ∀ c : Ctx, (∀ (a : Nat) x, (h ++ h')[a]? = some x → c.heap[a]? = some x) → Enc c v w
  | [], h, _ => ⟨[], [], by simp [allocateAll], rfl, fun i v hv => by simp at hv⟩
  | v :: rest, h, good => by
    have gv := good v (by simp)
    have grest : ∀ u ∈ rest, Good u := fun u hu => good u (by simp [hu])
    cases v <;> simp [Good] at gv
    case uint x =>
      obtain ⟨ws, h', ha, hlen, hr⟩ := alloc_rel rest h grest
      refine ⟨.num x.val :: ws, h', by simp [allocateAll, allocate, input, ha], by simp [hlen], ?_⟩
      intro i u hu
      cases i with
      | zero => simp at hu; subst hu; exact ⟨_, rfl, fun c _ => by simp [Enc]⟩
      | succ i => simpa using hr i u (by simpa using hu)
    case boolean b =>
      obtain ⟨ws, h', ha, hlen, hr⟩ := alloc_rel rest h grest
      refine ⟨.bool b :: ws, h', by simp [allocateAll, allocate, input, ha], by simp [hlen], ?_⟩
      intro i u hu
      cases i with
      | zero => simp at hu; subst hu; exact ⟨_, rfl, fun c _ => by simp [Enc]⟩
      | succ i => simpa using hr i u (by simpa using hu)
    case byte x =>
      obtain ⟨ws, h', ha, hlen, hr⟩ := alloc_rel rest h grest
      refine ⟨.num x.val :: ws, h', by simp [allocateAll, allocate, input, ha], by simp [hlen], ?_⟩
      intro i u hu
      cases i with
      | zero => simp at hu; subst hu; exact ⟨_, rfl, fun c _ => by simp [Enc]⟩
      | succ i => simpa using hr i u (by simpa using hu)
    case long x =>
      obtain ⟨ws, h', ha, hlen, hr⟩ := alloc_rel rest h grest
      refine ⟨.big x.val :: ws, h', by simp [allocateAll, allocate, input, ha], by simp [hlen], ?_⟩
      intro i u hu
      cases i with
      | zero => simp at hu; subst hu; exact ⟨_, rfl, fun c _ => by simp [Enc]⟩
      | succ i => simpa using hr i u (by simpa using hu)
    case bytes sl =>
      obtain ⟨ws, h', ha, hlen, hr⟩ := alloc_rel rest (h ++ [.bytes (sl.val.map (·.val))]) grest
      refine ⟨.ref h.length :: ws, [.bytes (sl.val.map (·.val))] ++ h',
        by simp [allocateAll, allocate, input, ha], by simp [hlen], ?_⟩
      intro i u hu
      cases i with
      | zero =>
        simp at hu; subst hu
        refine ⟨_, rfl, fun c hc => ?_⟩
        exact ⟨h.length, rfl, hc _ _ (by simp), gv⟩
      | succ i =>
        obtain ⟨w, hw, he⟩ := hr i u (by simpa using hu)
        exact ⟨w, by simpa using hw, fun c hc => he c (fun a x hx => hc a x (by simpa using hx))⟩

theorem okTy_tyOf (c : Ctx) (v : AValue) (w : Value) (g : Good v) (e : Enc c v w) :
    okTy c.heap w (tyOf v) = true := by
  cases v <;> simp [Good] at g <;> simp [Enc] at e
  case uint => subst e; simp [okTy, tyOf, u32_val_le]
  case byte x => subst e; simp [okTy, tyOf]; have := x.hBounds; simp at this; omega
  case boolean => subst e; simp [okTy, tyOf]
  case bytes => obtain ⟨a, rfl, ha, -⟩ := e; simp [okTy, tyOf, ha, g]
  case long x =>
    subst e; simp only [okTy, tyOf, u64Max]
    have := x.hBounds; simp at this
    exact decide_eq_true (by omega)

theorem allOk_of (c : Ctx) : ∀ (args : List AValue) (ws : List Value), ws.length = args.length →
    (∀ v ∈ args, Good v) → (∀ (i : Nat) v, args[i]? = some v → ∃ w, ws[i]? = some w ∧ Enc c v w) →
    allOk c.heap ws (args.map tyOf) = true
  | [], [], _, _, _ => rfl
  | v :: vs, w :: ws, hl, g, hr => by
    obtain ⟨w', hw, e⟩ := hr 0 v rfl
    simp at hw; subst hw
    simp only [List.map_cons, allOk, okTy_tyOf c v _ (g v (by simp)) e, Bool.true_and]
    exact allOk_of c vs ws (by simpa using hl) (fun u hu => g u (by simp [hu]))
      (fun i u hu => by simpa using hr (i + 1) u (by simpa using hu))
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- **Generic export theorem for the wider reading.** If the executor computes
the reading of an Aeneas tree from an export, then on every argument list of
`u32`, Boolean and byte-slice arguments (of at most `u32::MAX` bytes), calling
the export returns what the tree returns, and throws where the tree panics,
except at an out-of-bounds read. -/
theorem export_sound {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    {src : AeneasScalar.Tree} (ht : readT [] 0 src = some target)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys) :
    (∀ v, AeneasScalar.eval src args = .ok v →
      ∃ w fuel h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧
        ∀ x : Nat, numOf v = some x → w = .num x) ∧
    (∀ e, AeneasScalar.eval src args = .fail e → e ≠ .undef → e ≠ .arrayOutOfBounds →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  subst htys
  obtain ⟨t, hts, he⟩ := AeneasJsCoreScalar.computes hc
  obtain ⟨ws, h', hal, hlen, hr⟩ := alloc_rel args [] good
  let ctx : Ctx := ⟨ws, [] ++ h', 0⟩
  have hP : ArgsRel ctx args := fun i v hv => by
    obtain ⟨w, hw, e⟩ := hr i v hv
    exact ⟨w, hw, e ctx (fun a x hx => hx)⟩
  have typed : allOk (allocateAll [] (args.map input)).2
      (pad (args.map tyOf).length (allocateAll [] (args.map input)).1) (args.map tyOf) = true := by
    rw [hal]
    simp only [List.length_map]
    rw [← hlen, AeneasJsCoreSound.pad_length]
    exact allOk_of ctx args ws hlen good hP
  have hres := (symExport_sound hts (args.map input)).1 typed 0
  rw [he, hal] at hres
  have R := readT_sound ctx args hP src [] [] [] target (by simpa using ht) ⟨rfl, fun i v s hv => by simp at hv⟩
  refine ⟨fun v hv => ?_, fun e hf ne nb => ?_⟩
  · obtain ⟨w, hw, enc⟩ := R.1 v hv
    rw [hw] at hres
    obtain ⟨f, hh, hcall⟩ := hres
    exact ⟨w, f, hh, hcall, fun x hx => enc_num enc hx⟩
  · rw [R.2 e hf ne nb] at hres
    exact hres

/-- With the unit's `source_eq` (the tree computes the Aeneas model), the export
agrees with a Rust function that returns a `u32`. -/
theorem export_agrees_u32 {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    {src : AeneasScalar.Tree} (ht : readT [] 0 src = some target)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {model : Result U32} (source : AeneasScalar.eval src args = (do return .uint (← model))) :
    (∀ n, model = .ok n →
      ∃ fuel h, callExport fuel prog path exported (args.map input) = .ok (.num n.val, h)) ∧
    (∀ e, model = .fail e → e ≠ .undef → e ≠ .arrayOutOfBounds →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  obtain ⟨hok, hfail⟩ := export_sound hc ht args good htys
  refine ⟨fun n hn => ?_, fun e he ne nb => hfail e (by rw [source, he]; simp [Functor.map]) ne nb⟩
  obtain ⟨w, fuel, h, hcall, hw⟩ := hok (.uint n) (by rw [source, hn]; simp [Functor.map])
  rw [hw n.val rfl] at hcall
  exact ⟨fuel, h, hcall⟩

end AeneasJsCoreRead
