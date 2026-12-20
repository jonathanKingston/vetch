import AeneasJsCoreScalar

/-!
# The Lean reading of an Aeneas scalar tree evaluates like the tree

`AeneasJsCoreScalar.toTree` reads the scalar subset of an `AeneasScalar.Tree`
as a `JsCore.Scalar.Tree`. This file proves, once and for every tree, that
the reading preserves meaning: when the Aeneas tree returns a `u32` or a
Boolean, the read tree returns the same JavaScript value, and when the Aeneas
tree panics (an explicit panic or a checked `u32` overflow), the read tree
panics.

Composed with a build's `source_eq` certificate (the Aeneas tree computes the
Aeneas model of the Rust function) and the symbolic executor's soundness
theorem, this gives `export_implements`: if the executor computes the read tree
from a JavaScript export, calling the export returns what the Rust model
returns, and throws where the model panics. Nothing in it is specific to one
program.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace AeneasJsCoreSound
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym AeneasJsCoreScalar

/-- The JavaScript value of a `u32` or a Boolean. -/
def encode : AeneasScalar.Value → Value
  | .uint x => .num x.val
  | .boolean b => .bool b
  | _ => .undef

/-- The values the scalar subset works with. -/
def Good : AeneasScalar.Value → Prop
  | .uint _ => True
  | .boolean _ => True
  | _ => False

/-- The JavaScript argument a caller passes for a `u32` or a Boolean. -/
def input : AeneasScalar.Value → Input
  | .uint x => .num x.val
  | .boolean b => .bool b
  | _ => .undef

/-- The parameter type of a `u32` or a Boolean argument. -/
def tyOf : AeneasScalar.Value → Ty
  | .uint _ => .u32
  | .boolean _ => .bool
  | _ => .bytes

/-! ## Checked `u32` arithmetic -/

theorem add_ok (x y : U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z : U32, (x + y : Result U32) = .ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  revert e
  cases hr : (x + y : Result U32) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem add_fail (x y : U32) (h : U32.max < x.val + y.val) :
    (x + y : Result U32) = .fail .integerOverflow := by
  show UScalar.add x y = _
  have : ¬ (x.val + y.val < 4294967296) := by scalar_tac
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, this]

theorem sub_ok (x y : U32) (h : y.val ≤ x.val) :
    ∃ z : U32, (x - y : Result U32) = .ok z ∧ z.val + y.val = x.val := by
  have e := UScalar.sub_equiv x y
  revert e
  cases hr : (x - y : Result U32) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp at e; omega
  | div => intro e; simp at e

theorem sub_fail (x y : U32) (h : x.val < y.val) :
    (x - y : Result U32) = .fail .integerOverflow := by
  show UScalar.sub x y = _
  simp [UScalar.sub, h]

theorem div_ok (x y : U32) (h : y.val ≠ 0) :
    ∃ z : U32, (x / y : Result U32) = .ok z ∧ z.val = x.val / y.val :=
  UScalar.div_spec x h

theorem div_fail (x y : U32) (h : y.val = 0) : (x / y : Result U32) = .fail .divisionByZero := by
  have hz : y.bv = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simpa using h
  simp only [HDiv.hDiv, UScalar.div, hz]; rfl

theorem rem_ok (x y : U32) (h : y.val ≠ 0) :
    ∃ z : U32, (x % y : Result U32) = .ok z ∧ z.val = x.val % y.val := by
  refine ⟨⟨BitVec.umod x.bv y.bv⟩, ?_, ?_⟩
  · simp [HMod.hMod, UScalar.rem, h]
  · simp only [UScalar.val]; simp

theorem rem_fail (x y : U32) (h : y.val = 0) : (x % y : Result U32) = .fail .divisionByZero := by
  simp [HMod.hMod, UScalar.rem, h]

theorem mul_ok (x y : U32) (h : x.val * y.val ≤ U32.max) :
    ∃ z : U32, (x * y : Result U32) = .ok z ∧ z.val = x.val * y.val := by
  show ∃ z : U32, UScalar.mul x y = .ok z ∧ _
  have e := UScalar.mul_equiv x y
  revert e
  cases hr : UScalar.mul x y with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem mul_fail (x y : U32) (h : U32.max < x.val * y.val) :
    (x * y : Result U32) = .fail .integerOverflow := by
  show UScalar.mul x y = _
  have : ¬ (x.val * y.val < 4294967296) := by scalar_tac
  simp [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, this]

/-! ## Expressions -/

section
variable (ctx : Ctx) (P L : List AeneasScalar.Value)

def Env : Prop := ctx.args = P.map encode ∧ ∀ v ∈ P, Good v

theorem good_encode : ∀ {v : AeneasScalar.Value}, Good v →
    (∃ x : U32, v = .uint x ∧ encode v = .num x.val) ∨ (∃ b, v = .boolean b ∧ encode v = .bool b)
  | .uint x, _ => .inl ⟨x, rfl, rfl⟩
  | .boolean b, _ => .inr ⟨b, rfl, rfl⟩

theorem getElem_map_encode : ∀ (xs : List AeneasScalar.Value) (i : Nat),
    (xs.map encode)[i]? = (xs[i]?).map encode := by
  intro xs i; simp

theorem expr_sound (henv : Env ctx P) (hL : ∀ v ∈ L, Good v) :
    ∀ (e : AeneasScalar.ScalarExpr) (s : SExpr), toExpr e = some s → ∀ v,
      AeneasScalar.evalExpr P L e = some v → Good v ∧ evalE ctx (L.map encode) s = some (encode v)
  | .param i, s, hs, v, hv => by
    simp only [toExpr, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    exact ⟨henv.2 v (List.mem_of_getElem? hv), by simp [evalE, henv.1, hv]⟩
  | .local i, s, hs, v, hv => by
    simp only [toExpr, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    exact ⟨hL v (List.mem_of_getElem? hv), by simp [evalE, hv]⟩
  | .literal n, s, hs, v, hv => by
    simp only [toExpr, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : (n.val : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    refine ⟨trivial, ?_⟩
    simp [evalE, this, encode]
  | .boolean b, s, hs, v, hv => by
    simp only [toExpr, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨trivial, rfl⟩
  | .less a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .greater a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .lessEqual a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .greaterEqual a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .equal a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .different a b, s, hs, v, hv => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toExpr, ha, hb] at hs
    subst hs
    rename_i sa sb
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => simp [AeneasScalar.evalExpr, hva, hvb] at hv
    | some vb =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    obtain ⟨gb, eb⟩ := expr_sound henv hL b sb hb vb hvb
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, AeneasScalar.equalValues, hva, hvb] at hv <;> subst hv <;>
      refine ⟨trivial, ?_⟩ <;>
      simp [evalE, ea, eb, encode, compareNum, equalValues, UScalar.lt_equiv, UScalar.le_equiv,
        UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  | .not a, s, hs, v, hv => by
    cases ha : toExpr a <;> simp [toExpr, ha] at hs
    subst hs
    rename_i sa
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [AeneasScalar.evalExpr, hva] at hv
    | some va =>
    obtain ⟨ga, ea⟩ := expr_sound henv hL a sa ha va hva
    rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
      simp [AeneasScalar.evalExpr, hva] at hv
    subst hv
    exact ⟨trivial, by simp [evalE, ea, encode]⟩
  | .unit, _, hs, _, _ | .record _ _, _, hs, _, _ | .field _ _ _, _, hs, _, _
  | .byteLiteral _, _, hs, _, _ | .cast _ _, _, hs, _, _ | .byteSliceLength _, _, hs, _, _
  | .checked .., _, hs, _, _
  | .wrap .., _, hs, _, _
  | .word .., _, hs, _, _ | .complement .., _, hs, _, _
  | .vectorEmpty _, _, hs, _, _ | .enumLiteral _ _, _, hs, _, _ | .optionalU32None, _, hs, _, _
  | .optionalU32Some _, _, hs, _, _ | .vectorLength _ _, _, hs, _, _ | .enumResultOk _ _, _, hs, _, _
  | .enumResultErr _, _, hs, _, _ | .strLiteral _ _, _, hs, _, _ | .optionalRecordNone _, _, hs, _, _
  | .optionalRecordSome _ _ _, _, hs, _, _ | .enumTag _ _, _, hs, _, _ | .none _, _, hs, _, _
  | .resultOk .., _, hs, _, _ | .resultErr .., _, hs, _, _
  | .signedLiteral .., _, hs, _, _
  | .some _, _, hs, _, _ => by simp [toExpr] at hs

/-- The Aeneas expression a condition reads as. -/
def condExpr : AeneasScalar.Condition → AeneasScalar.ScalarExpr
  | .atom e => e
  | .less a b => .less a b
  | .greater a b => .greater a b

theorem condExpr_eval : ∀ (c : AeneasScalar.Condition) (b : Bool),
    AeneasScalar.evalCondition P L c = some b →
      AeneasScalar.evalExpr P L (condExpr c) = some (.boolean b)
  | .atom e, b, h => by
    simp only [AeneasScalar.evalCondition] at h
    split at h <;> simp_all [condExpr]
  | .less x y, b, h => by
    simp only [AeneasScalar.evalCondition] at h
    simp only [condExpr, AeneasScalar.evalExpr]
    split at h <;> simp_all
  | .greater x y, b, h => by
    simp only [AeneasScalar.evalCondition] at h
    simp only [condExpr, AeneasScalar.evalExpr]
    split at h <;> simp_all

theorem toCond_expr : ∀ (c : AeneasScalar.Condition) (c' : Cond), toCond c = some c' →
    toExpr (condExpr c) = some c'.expr
  | .atom e, c', h => by
    cases he : toExpr e <;> simp [toCond, he] at h; subst h; simp [condExpr, Cond.expr, he]
  | .less x y, c', h => by
    cases hx : toExpr x <;> cases hy : toExpr y <;> simp [toCond, hx, hy] at h
    subst h; simp [condExpr, Cond.expr, toExpr, hx, hy]
  | .greater x y, c', h => by
    cases hx : toExpr x <;> cases hy : toExpr y <;> simp [toCond, hx, hy] at h
    subst h; simp [condExpr, Cond.expr, toExpr, hx, hy]

theorem cond_sound (henv : Env ctx P) (hL : ∀ v ∈ L, Good v) (c : AeneasScalar.Condition)
    (c' : Cond) (hc : toCond c = some c') (b : Bool)
    (hb : AeneasScalar.evalCondition P L c = some b) :
    evalE ctx (L.map encode) c'.expr = some (.bool b) :=
  (expr_sound ctx P L henv hL _ _ (toCond_expr c c' hc) _ (condExpr_eval P L c b hb)).2

/-! ## Trees -/

/-- How an Aeneas result and a JsCore outcome correspond: a value is a `u32`
or a Boolean that JavaScript returns too, and a failure other than an undefined
step (which the reading never produces from a well-typed tree) is a panic. -/
def Rel (r : Result AeneasScalar.Value) (o : Outcome) : Prop :=
  (∀ v, r = .ok v → Good v ∧ o = .ok (encode v)) ∧
  (∀ e, r = .fail e → e ≠ .undef → o = .panic)

theorem rel_undef (o : Outcome) : Rel (.fail .undef) o :=
  ⟨fun v e => by simp at e, fun e h ne => by simp at h; exact absurd h.symm ne⟩

theorem u32_max : U32.max = 4294967295 := by scalar_tac

theorem u32_bounds (x : U32) : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max := by
  have := x.hBounds; unfold u32Max; simp [U32.size, UScalarTy.numBits] at this ⊢; omega

theorem checked_ok (op : Op) (x y : Int) (hb : 0 ≤ x ∧ x ≤ u32Max ∧ 0 ≤ y ∧ y ≤ u32Max)
    (c : 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max) :
    checked op (some (.num x)) (some (.num y)) = .ok (.num (op.apply x y)) := by
  simp only [checked]; rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true c)]

theorem checked_panic (op : Op) (x y : Int) (hb : 0 ≤ x ∧ x ≤ u32Max ∧ 0 ≤ y ∧ y ≤ u32Max)
    (c : ¬ (0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max)) :
    checked op (some (.num x)) (some (.num y)) = .panic := by
  simp only [checked]; rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_right_of_eq_false _ _ (eq_false c)]

theorem add_rel (henv : Env ctx P) (hL : ∀ v ∈ L, Good v) (a b : AeneasScalar.ScalarExpr)
    (sa sb : SExpr) (ha : toExpr a = some sa) (hb : toExpr b = some sb) :
    Rel (AeneasScalar.evalWith P L (.add a b))
      (checked .add (evalE ctx (L.map encode) sa) (evalE ctx (L.map encode) sb)) := by
  cases hva : AeneasScalar.evalExpr P L a with
  | none => simp only [AeneasScalar.evalWith, hva]; exact rel_undef _
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none => simp only [AeneasScalar.evalWith, hva, hvb]; exact rel_undef _
  | some vb =>
  obtain ⟨ga, ea⟩ := expr_sound ctx P L henv hL a sa ha va hva
  obtain ⟨gb, eb⟩ := expr_sound ctx P L henv hL b sb hb vb hvb
  rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
    rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩
  case inl.inl =>
    obtain ⟨b0x, b1x⟩ := u32_bounds x
    obtain ⟨b0y, b1y⟩ := u32_bounds y
    simp only [AeneasScalar.evalWith, hva, hvb, ea, eb, encode]
    by_cases room : x.val + y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := add_ok x y room
      have c : 0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]
        unfold u32Max; rw [u32_max] at room; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      refine ⟨trivial, ?_⟩
      rw [checked_ok _ _ _ ⟨b0x, b1x, b0y, b1y⟩ c]; simp [encode, Op.apply, hzv]
    · have c : ¬ (0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]
        unfold u32Max; rw [u32_max] at room; omega
      refine ⟨fun v hv => by simp [add_fail x y (by omega), Functor.map] at hv, fun e _ _ => ?_⟩
      exact checked_panic _ _ _ ⟨b0x, b1x, b0y, b1y⟩ c
  all_goals simp only [AeneasScalar.evalWith, hva, hvb]; exact rel_undef _

theorem sub_rel (henv : Env ctx P) (hL : ∀ v ∈ L, Good v) (a b : AeneasScalar.ScalarExpr)
    (sa sb : SExpr) (ha : toExpr a = some sa) (hb : toExpr b = some sb) :
    Rel (AeneasScalar.evalWith P L (.sub a b))
      (checked .sub (evalE ctx (L.map encode) sa) (evalE ctx (L.map encode) sb)) := by
  cases hva : AeneasScalar.evalExpr P L a with
  | none => simp only [AeneasScalar.evalWith, hva]; exact rel_undef _
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none => simp only [AeneasScalar.evalWith, hva, hvb]; exact rel_undef _
  | some vb =>
  obtain ⟨ga, ea⟩ := expr_sound ctx P L henv hL a sa ha va hva
  obtain ⟨gb, eb⟩ := expr_sound ctx P L henv hL b sb hb vb hvb
  rcases good_encode ga with ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ <;>
    rcases good_encode gb with ⟨y, rfl, -⟩ | ⟨y, rfl, -⟩
  case inl.inl =>
    obtain ⟨b0x, b1x⟩ := u32_bounds x
    obtain ⟨b0y, b1y⟩ := u32_bounds y
    simp only [AeneasScalar.evalWith, hva, hvb, ea, eb, encode]
    by_cases room : y.val ≤ x.val
    · obtain ⟨z, hz, hzv⟩ := sub_ok x y room
      have c : 0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      refine ⟨trivial, ?_⟩
      rw [checked_ok _ _ _ ⟨b0x, b1x, b0y, b1y⟩ c]; simp [encode, Op.apply]; omega
    · have c : ¬ (0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; omega
      refine ⟨fun v hv => by simp [sub_fail x y (by omega), Functor.map] at hv, fun e _ _ => ?_⟩
      exact checked_panic _ _ _ ⟨b0x, b1x, b0y, b1y⟩ c
  all_goals simp only [AeneasScalar.evalWith, hva, hvb]; exact rel_undef _

end

/-! ## Binding a checked result -/

theorem bind_eq_ok {α β : Type} (x : Result α) (f : α → Result β) (v : β)
    (h : (do let y ← x; f y) = .ok v) : ∃ y, x = .ok y ∧ f y = .ok v := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => rw [bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_tc_div] at h; exact absurd h div_not_ok

theorem bind_eq_fail {α β : Type} (x : Result α) (f : α → Result β) (e : Error)
    (h : (do let y ← x; f y) = .fail e) : x = .fail e ∨ ∃ y, x = .ok y ∧ f y = .fail e := by
  cases x with
  | ret r => exact .inr ⟨r, rfl, by simpa using h⟩
  | vis i k =>
    rw [bind_tc_vis, Result.fail_eq_vis] at h
    have hi := Result.vis.injEq h
    subst hi
    refine .inl ?_
    rw [Result.fail_eq_vis]
    congr
    funext z
    exact z.elim
  | div => rw [bind_tc_div] at h; exact absurd h div_not_fail

theorem bind_rel (ctx : Ctx) (op : Op) (sa sb : SExpr) (body : Tree) (Lm : List Value)
    (x : Result AeneasScalar.Value) (f : AeneasScalar.Value → Result AeneasScalar.Value)
    (R : Rel x (checked op (evalE ctx Lm sa) (evalE ctx Lm sb)))
    (IH : ∀ y, Good y → Rel (f y) (evalT ctx (Lm ++ [encode y]) body)) :
    Rel (do let y ← x; f y) (evalT ctx Lm (.bind op sa sb body)) := by
  rw [evalT.eq_4]
  generalize checked op (evalE ctx Lm sa) (evalE ctx Lm sb) = o at R ⊢
  constructor
  · intro w hw
    obtain ⟨y, hx, hf⟩ := bind_eq_ok x f w hw
    obtain ⟨g, ho⟩ := R.1 y hx
    subst ho
    exact (IH y g).1 w hf
  · intro e he ne
    rcases bind_eq_fail x f e he with hx | ⟨y, hx, hf⟩
    · rw [R.2 e hx ne]
    · obtain ⟨g, ho⟩ := R.1 y hx
      subst ho
      exact (IH y g).2 e hf ne

theorem good_append {L : List AeneasScalar.Value} {y : AeneasScalar.Value}
    (hL : ∀ v ∈ L, Good v) (g : Good y) : ∀ v ∈ L ++ [y], Good v := by
  intro v hv
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hL v hv
  · exact g

/-! ## Trees -/

/-- **The reading preserves meaning**, for every scalar tree. -/
theorem tree_sound (ctx : Ctx) (P : List AeneasScalar.Value) (henv : Env ctx P) :
    ∀ (t : AeneasScalar.Tree) (t' : Tree) (L : List AeneasScalar.Value), toTree t = some t' →
      (∀ v ∈ L, Good v) → Rel (AeneasScalar.evalWith P L t) (evalT ctx (L.map encode) t')
  | .ret e, t', L, h, hL => by
    cases he : toExpr e <;> simp [toTree, he] at h
    subst h
    rename_i se
    cases hv : AeneasScalar.evalExpr P L e with
    | none => simp only [AeneasScalar.evalWith, hv]; exact rel_undef _
    | some v =>
      obtain ⟨g, ev⟩ := expr_sound ctx P L henv hL e se he v hv
      simp only [AeneasScalar.evalWith, hv, evalT.eq_1, ev]
      exact ⟨fun w hw => by simp at hw; subst hw; exact ⟨g, rfl⟩, fun e' he' _ => by simp at he'⟩
  | .add a b, t', L, h, hL => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toTree, ha, hb] at h
    subst h
    rename_i sa sb
    rw [evalT.eq_2]
    exact add_rel ctx P L henv hL a b sa sb ha hb
  | .sub a b, t', L, h, hL => by
    cases ha : toExpr a <;> cases hb : toExpr b <;> simp [toTree, ha, hb] at h
    subst h
    rename_i sa sb
    rw [evalT.eq_2]
    exact sub_rel ctx P L henv hL a b sa sb ha hb
  | .branch c yes no, t', L, h, hL => by
    cases hc : toCond c <;> cases hy : toTree yes <;> cases hn : toTree no <;>
      simp [toTree, hc, hy, hn] at h
    subst h
    rename_i c' y' n'
    cases hb : AeneasScalar.evalCondition P L c with
    | none => simp only [AeneasScalar.evalWith, hb]; exact rel_undef _
    | some bb =>
      have ec := cond_sound ctx P L henv hL c c' hc bb hb
      rw [evalT.eq_3, ec]
      cases bb
      · simp only [AeneasScalar.evalWith, hb, Bool.false_eq_true, ↓reduceIte]
        exact tree_sound ctx P henv no n' L hn hL
      · simp only [AeneasScalar.evalWith, hb, ↓reduceIte]
        exact tree_sound ctx P henv yes y' L hy hL
  | .bind ty value body, t', L, h, hL => by
    cases ty <;> try (simp [toTree] at h; done)
    cases value <;> try (simp [toTree] at h; done)
    · rename_i a b
      cases ha : toExpr a <;> cases hb : toExpr b <;> cases hbody : toTree body <;>
        simp [toTree, ha, hb, hbody] at h
      subst h
      rename_i sa sb body'
      exact bind_rel ctx .add sa sb body' _ _ _ (add_rel ctx P L henv hL a b sa sb ha hb)
        (fun y g => by
          have := tree_sound ctx P henv body body' (L ++ [y]) hbody (good_append hL g)
          simpa using this)
    · rename_i a b
      cases ha : toExpr a <;> cases hb : toExpr b <;> cases hbody : toTree body <;>
        simp [toTree, ha, hb, hbody] at h
      subst h
      rename_i sa sb body'
      exact bind_rel ctx .sub sa sb body' _ _ _ (sub_rel ctx P L henv hL a b sa sb ha hb)
        (fun y g => by
          have := tree_sound ctx P henv body body' (L ++ [y]) hbody (good_append hL g)
          simpa using this)
  | .panic, t', L, h, _ => by
    simp [toTree] at h
    subst h
    refine ⟨fun v hv => by simp [AeneasScalar.evalWith] at hv, fun e _ _ => ?_⟩
    rw [evalT.eq_5]
  | .matchEnum .., _, _, h, _ => by simp [toTree] at h
  | .matchEnumResult .., _, _, h, _ => by simp [toTree] at h
  | .matchOptionalU32 .., _, _, h, _ => by simp [toTree] at h
  | .matchOptionalRecord .., _, _, h, _ => by simp [toTree] at h
  | .assertFail, _, _, h, _ => by simp [toTree] at h
  | .call .., _, _, h, _ => by simp [toTree] at h
  | .byteSliceGet .., _, _, h, _ => by simp [toTree] at h
  | .wordArrayGet .., _, _, h, _ => by simp [toTree] at h
  | .vectorIndex .., _, _, h, _ => by simp [toTree] at h
  | .signedRem .., _, _, h, _ => by simp [toTree] at h
  | .trySignedRem .., _, _, h, _ => by simp [toTree] at h
  | .vectorRemoveFront .., _, _, h, _ => by simp [toTree] at h
  | .vectorAppend .., _, _, h, _ => by simp [toTree] at h
  | .text .., _, _, h, _ => by simp [toTree] at h
  | .loop .., _, _, h, _ => by simp [toTree] at h
  | .matchOption .., _, _, h, _ => by simp [toTree] at h
  | .matchResult .., _, _, h, _ => by simp [toTree] at h

/-! ## Exports -/

theorem allocateAll_input : ∀ (args : List AeneasScalar.Value), (∀ v ∈ args, Good v) →
    allocateAll [] (args.map input) = (args.map encode, [])
  | [], _ => rfl
  | v :: rest, good => by
    have ih := allocateAll_input rest (fun w hw => good w (by simp [hw]))
    rcases good_encode (good v (by simp)) with ⟨x, rfl, -⟩ | ⟨b, rfl, -⟩ <;>
      simp [allocateAll, allocate, input, encode, ih]

theorem pad_length : ∀ (vs : List Value), pad vs.length vs = vs
  | [] => rfl
  | v :: vs => by simp [pad, pad_length vs]

theorem allOk_encode : ∀ (args : List AeneasScalar.Value), (∀ v ∈ args, Good v) →
    allOk [] (args.map encode) (args.map tyOf) = true
  | [], _ => rfl
  | v :: rest, good => by
    have ih := allOk_encode rest (fun w hw => good w (by simp [hw]))
    rcases good_encode (good v (by simp)) with ⟨x, rfl, -⟩ | ⟨b, rfl, -⟩
    · obtain ⟨b0, b1⟩ := u32_bounds x
      simp [allOk, okTy, encode, tyOf, ih, b0, b1]
    · simp [allOk, okTy, encode, tyOf, ih]

/-- **Generic export theorem.** If the symbolic executor computes, from a
JavaScript export, the Lean reading of an Aeneas scalar tree, then on every
`u32`/Boolean argument list of the right types, calling the export returns what
the tree returns, and throws where the tree panics. -/
theorem export_sound {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    {src : AeneasScalar.Tree} (ht : toTree src = some target)
    (args : List AeneasScalar.Value) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys) :
    (∀ v, AeneasScalar.eval src args = .ok v →
      ∃ fuel h, callExport fuel prog path exported (args.map input) = .ok (encode v, h)) ∧
    (∀ e, AeneasScalar.eval src args = .fail e → e ≠ .undef →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  subst htys
  obtain ⟨t, hts, he⟩ := computes hc
  have hal := allocateAll_input args good
  have typed : allOk (allocateAll [] (args.map input)).2
      (pad (args.map tyOf).length (allocateAll [] (args.map input)).1) (args.map tyOf) = true := by
    rw [hal]
    simp only [List.length_map]
    rw [← List.length_map (f := encode), pad_length]
    exact allOk_encode args good
  have hr := (symExport_sound hts (args.map input)).1 typed 0
  rw [he, hal] at hr
  have R := tree_sound ⟨args.map encode, [], 0⟩ args ⟨rfl, good⟩ src target [] ht (by simp)
  simp only [List.map_nil] at R
  refine ⟨fun v hv => ?_, fun e hf ne => ?_⟩
  · rw [(R.1 v hv).2] at hr
    exact hr
  · rw [R.2 e hf ne] at hr
    exact hr

/-- The same, for a Rust function that returns a `u32`: with the build's
`source_eq` (the tree computes the Aeneas model), the export agrees with the
model of the Rust function on every argument. -/
theorem export_agrees_u32 {k : Nat} {prog : Program} {path : String} {exported : Name}
    {tys : List Ty} {target : Tree}
    (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    {src : AeneasScalar.Tree} (ht : toTree src = some target)
    (args : List AeneasScalar.Value) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {model : Result U32} (source : AeneasScalar.eval src args = (do return .uint (← model))) :
    (∀ n, model = .ok n →
      ∃ fuel h, callExport fuel prog path exported (args.map input) = .ok (.num n.val, h)) ∧
    (∀ e, model = .fail e → e ≠ .undef →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  obtain ⟨hok, hfail⟩ := export_sound hc ht args good htys
  refine ⟨fun n hn => ?_, fun e he ne => ?_⟩
  · exact hok (.uint n) (by rw [source, hn]; simp [Functor.map])
  · exact hfail e (by rw [source, he]; simp [Functor.map]) ne

/-- With any total-correctness fact about the model (for example a bound),
the export returns a value satisfying it. -/
theorem export_spec_u32 {k : Nat} {prog : Program} {path : String} {exported : Name}
    {tys : List Ty} {target : Tree}
    (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    {src : AeneasScalar.Tree} (ht : toTree src = some target)
    (args : List AeneasScalar.Value) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {model : Result U32} (source : AeneasScalar.eval src args = (do return .uint (← model)))
    {Q : U32 → Prop} (spec : model ⦃ Q ⦄) :
    model ⦃ n => Q n ∧ ∃ fuel h, callExport fuel prog path exported (args.map input) = .ok (.num n.val, h) ⦄ := by
  have hok := (export_agrees_u32 hc ht args good htys source).1
  revert spec
  cases hm : model with
  | ret n => intro spec; simp only [WP.spec_ok] at spec ⊢; exact ⟨spec, hok n hm⟩
  | vis i k => intro spec; exact absurd spec (by rw [WP.spec_vis]; exact id)
  | div => intro spec; exact absurd spec (by rw [WP.spec_div]; exact id)

end AeneasJsCoreSound
