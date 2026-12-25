import JsCoreSymSound
import AeneasCalls
import AeneasJsCoreScalar
import AeneasLiveCopy

/-!
# Exports that edit a `&mut String`

JavaScript callers pass a `&mut String` as a record whose `value` field holds
the string (a cell). The emitted function writes `cell.value` in place and
returns `undefined`; Aeneas returns the edited `String` instead.

`chk` relates the tree Aeneas exported (string edits from `AeneasMutString`,
branches on a `bool`, bindings) to the tree the symbolic executor reads from
the export: branches on the same condition, each ending with the cell written
(`Tree.cell`) and `undefined` returned. Each Aeneas `String` is a JavaScript
string expression: the cell's `value` field, a literal, or a `+` of them.

`cell_export_agrees` turns a passing check into a statement about the call:
the model returns `s`, and calling the export on arguments that pass its
guards returns `undefined`, leaves `s` in the cell's `value` field and keeps
every other object of the caller's heap.
-/
set_option Aeneas.customDoElab false

namespace AeneasJsCoreCells
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym

abbrev AValue := AeneasScalar.Value
abbrev AExpr := AeneasScalar.ScalarExpr
abbrev ATree := AeneasScalar.Tree

/-- The Rust type of a value JavaScript holds in an expression. -/
inductive CTy where
  | bool | str | string
  deriving DecidableEq, Repr

/-- An Aeneas value as a JavaScript expression of a Rust type. -/
structure CEnt where
  e : SExpr
  ty : CTy
  deriving DecidableEq, Repr

section
variable (penv : List CEnt)

def readC (env : List CEnt) : AExpr → Option CEnt
  | .param i => penv[i]?
  | .local i => env[i]?
  | .boolean b => some ⟨.boolean b, .bool⟩
  | .strLiteral text bound =>
    if AeneasBorrowedText.decode (toStr text bound) = some text then some ⟨.str text, .str⟩ else none
  | _ => none

/-- One Rust step; `K` checks what follows with its meaning. A branch is a
JavaScript branch on the same condition, with what follows in each arm. -/
def step (env : List CEnt) : ATree → Tree → (CEnt → Tree → Bool) → Bool
  | .ret a, T, K => match readC penv env a with
    | some c => K c T
    | none => false
  | .stringEdit .clear t _, T, K => match readC penv env t with
    | some ⟨_, .string⟩ => K ⟨.str "", .string⟩ T
    | _ => false
  | .stringEdit .pushStr t o, T, K => match readC penv env t, readC penv env o with
    | some ⟨a, .string⟩, some ⟨b, .str⟩ => K ⟨.concat a b, .string⟩ T
    | _, _ => false
  | .stringEdit (.pushChar c) t _, T, K => match readC penv env t with
    | some ⟨a, .string⟩ => K ⟨.concat a (.str (String.singleton c)), .string⟩ T
    | _ => false
  | .branch (.atom c) y n, .branch (.atom c') Y N, K =>
    readC penv env c == some ⟨c', .bool⟩ && step env y Y K && step env n N K
  | _, _, _ => false

/-- The returned `String` is what JavaScript leaves in cell argument `I`. -/
def leaf (I : Nat) : CEnt → Tree → Bool
  | ⟨e, .string⟩, .cell i e' (.ret .undef) => i == I && e == e'
  | _, _ => false

def chk (I : Nat) : List CEnt → ATree → Tree → Bool
  | env, .bind _ v body, T => step penv env v T fun c T' => chk I (env ++ [c]) body T'
  | env, .ret a, T => step penv env (.ret a) T (leaf I)
  | env, .stringEdit op t o, T => step penv env (.stringEdit op t o) T (leaf I)
  | env, .branch c y n, T => step penv env (.branch c y n) T (leaf I)
  | _, _, _ => false

/-- The arguments of a call, as entries. -/
def readCs (env : List CEnt) : List AExpr → Option (List CEnt)
  | [] => some []
  | a :: rest => do return (← readC penv env a) :: (← readCs env rest)

end

/-- A JavaScript branch on an atom: its condition and arms. -/
def jsBranch : Tree → Option (SExpr × Tree × Tree)
  | .branch (.atom c) Y N => some (c, Y, N)
  | _ => none

/-- Functions a call may inline: the trees of their bodies. -/
abbrev Fns := String → Option ATree

/-- Checks a call of `f` on these entries against JavaScript, passing the call's value on. -/
abbrev CallChk := String → List CEnt → Tree → (CEnt → Tree → Bool) → Bool

/-- `chk` for code that calls functions editing a `String` (inlined by `sub`)
and returns its `String`: the caller lends the callee a string as a fresh cell
and copies the result back, so the callee's returned `String` is the
JavaScript string the caller goes on with. Each step's meaning goes to `K`
with what JavaScript has left to run. -/
def chkI (sub : CallChk) : List CEnt → List CEnt → ATree → Tree → (CEnt → Tree → Bool) → Bool
  | penv, env, .bind _ v body, T, K =>
    chkI sub penv env v T fun c T' => chkI sub penv (env ++ [c]) body T' K
  | penv, env, .call f args, T, K => match readCs penv env args with
    | some penv' => sub f penv' T K
    | none => false
  -- `&*s`: a `String`'s text as a `&str`.
  | penv, env, .text .asStr a, T, K => match readC penv env a with
    | some ⟨e, .string⟩ => K ⟨e, .str⟩ T
    | _ => false
  | penv, env, .branch (.atom c) y n, T, K =>
    (match jsBranch T with
      | some (c', Y, N) =>
        readC penv env c == some ⟨c', .bool⟩ && chkI sub penv env y Y K && chkI sub penv env n N K
      | none => false) ||
    -- A condition the caller passed as a literal: JavaScript already took its arm.
    (match readC penv env c with
      | some ⟨.boolean true, .bool⟩ => chkI sub penv env y T K
      | some ⟨.boolean false, .bool⟩ => chkI sub penv env n T K
      | _ => false)
  | penv, env, .ret a, T, K => step penv env (.ret a) T K
  | penv, env, .stringEdit op t o, T, K => step penv env (.stringEdit op t o) T K
  | _, _, _, _, _ => false

/-- Calls inlined from `fns`, at most `d` deep. -/
def chkAt (fns : Fns) : Nat → CallChk
  | 0 => fun _ _ _ _ => false
  | d + 1 => fun f penv' T K => match fns f with
    | some t => chkI (chkAt fns d) penv' [] t T K
    | none => false

def chkK (fns : Fns) (d : Nat) : List CEnt → List CEnt → ATree → Tree → (CEnt → Tree → Bool) → Bool :=
  chkI (chkAt fns d)

/-- The returned `String` is what JavaScript returns. -/
def leafRet : CEnt → Tree → Bool
  | ⟨e, .string⟩, .ret e' => e == e'
  | _, _ => false

/-! ## What the checker's entries mean -/

section
variable (ctx : Ctx) (lv : List Value)

def Rel : CEnt → AValue → Prop
  | ⟨e, .bool⟩, .boolean b => evalE ctx lv e = some (.bool b)
  | ⟨e, .str⟩, .str v => ∃ s, evalE ctx lv e = some (.str s) ∧ AeneasBorrowedText.decode v = some s
  | ⟨e, .string⟩, .string s => evalE ctx lv e = some (.str s)
  | _, _ => False

def Agree (env : List CEnt) (L : List AValue) : Prop := List.Forall₂ (Rel ctx lv) env L

theorem agree_get {env : List CEnt} {L : List AValue} (h : Agree ctx lv env L) {i : Nat} {c : CEnt}
    (hc : env[i]? = some c) : ∃ v, L[i]? = some v ∧ Rel ctx lv c v := by
  induction h generalizing i with
  | nil => simp at hc
  | cons hr _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ⊢; subst hc; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hc)

theorem agree_snoc {env : List CEnt} {L : List AValue} (h : Agree ctx lv env L) {c : CEnt} {v : AValue}
    (hr : Rel ctx lv c v) : Agree ctx lv (env ++ [c]) (L ++ [v]) :=
  List.rel_append h (.cons hr .nil)

theorem readC_sound {penv env : List CEnt} {P L : List AValue} (hP : Agree ctx lv penv P)
    (hL : Agree ctx lv env L) {a : AExpr} {c : CEnt} (h : readC penv env a = some c) :
    ∃ v, AeneasScalar.evalExpr P L a = some v ∧ Rel ctx lv c v := by
  cases a <;> simp only [readC] at h <;> try (cases h)
  case param i => obtain ⟨v, hv, hr⟩ := agree_get ctx lv hP h; exact ⟨v, by simpa [AeneasScalar.evalExpr] using hv, hr⟩
  case «local» i => obtain ⟨v, hv, hr⟩ := agree_get ctx lv hL h; exact ⟨v, by simpa [AeneasScalar.evalExpr] using hv, hr⟩
  case boolean b => exact ⟨.boolean b, by simp [AeneasScalar.evalExpr], by simp [Rel, evalE]⟩
  case strLiteral text bound =>
    split at h
    · rename_i hd
      cases h
      exact ⟨.str (toStr text bound), by simp [AeneasScalar.evalExpr], text, by simp [evalE], hd⟩
    · cases h

theorem concat_str {e1 e2 : SExpr} {a b : String} (h1 : evalE ctx lv e1 = some (.str a))
    (h2 : evalE ctx lv e2 = some (.str b)) : evalE ctx lv (.concat e1 e2) = some (.str (a ++ b)) := by
  simp [evalE, h1, h2, JsCore.binary]

end

theorem leaf_sound (ctx : Ctx) (lv : List Value) {I : Nat} {c : CEnt} {v : AValue} {T : Tree}
    (hr : Rel ctx lv c v) (h : leaf I c T = true) :
    ∃ s, v = .string s ∧ evalT ctx lv T = .cell I s (.ok .undef) := by
  unfold leaf at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases v <;> simp only [Rel] at hr
    exact ⟨_, rfl, by simp [evalT, hr, evalE]⟩
  · cases h

section
variable (ctx : Ctx) (lv : List Value) (calls : AeneasScalar.CallResolver) (P : List AValue)
  (penv : List CEnt) (hP : Agree ctx lv penv P)
include hP

theorem step_sound (Φ : AValue → Outcome → Prop) (K : CEnt → Tree → Bool) {env : List CEnt} {L : List AValue}
    (hL : Agree ctx lv env L)
    (hK : ∀ c v T', Rel ctx lv c v → K c T' = true → Φ v (evalT ctx lv T')) :
    ∀ (A : ATree) (T : Tree), step penv env A T K = true →
      ∃ v, AeneasScalar.evalCalls calls P L A = .ok v ∧ Φ v (evalT ctx lv T) := by
  intro A
  induction A using AeneasScalar.Tree.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True) with
  | ret a =>
    intro T h
    simp only [step] at h
    cases hc : readC penv env a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      obtain ⟨v, hv, hr⟩ := readC_sound ctx lv hP hL hc
      exact ⟨v, by simp [AeneasScalar.evalCalls, hv], hK c v T hr h⟩
  | stringEdit op t o =>
    intro T h
    cases op with
    | clear =>
      simp only [step] at h
      cases hc : readC penv env t with
      | none => simp [hc] at h
      | some c =>
        obtain ⟨e, ty⟩ := c
        cases ty <;> simp only [hc] at h <;> try (cases h)
        obtain ⟨v, hv, hr⟩ := readC_sound ctx lv hP hL hc
        cases v <;> simp only [Rel] at hr
        refine ⟨.string "", ?_, hK _ _ T (by simp [Rel, evalE]) h⟩
        simp [AeneasScalar.evalCalls, AeneasScalar.evalStringEdit, hv, AeneasMutString.clear, Functor.map]
    | pushStr =>
      simp only [step] at h
      cases hc : readC penv env t with
      | none => simp [hc] at h
      | some c =>
      cases ho : readC penv env o with
      | none => obtain ⟨_, ty⟩ := c; cases ty <;> simp [hc, ho] at h
      | some d =>
        obtain ⟨e, ty⟩ := c
        obtain ⟨e', ty'⟩ := d
        cases ty <;> cases ty' <;> simp only [hc, ho] at h <;> try (cases h)
        obtain ⟨v, hv, hr⟩ := readC_sound ctx lv hP hL hc
        obtain ⟨w, hw, hr'⟩ := readC_sound ctx lv hP hL ho
        cases v <;> simp only [Rel] at hr
        cases w <;> simp only [Rel] at hr'
        rename_i s view
        obtain ⟨u, hu, hd⟩ := hr'
        refine ⟨.string (s ++ u), ?_, hK _ _ T (by simp only [Rel]; exact concat_str ctx lv hr hu) h⟩
        simp [AeneasScalar.evalCalls, AeneasScalar.evalStringEdit, hv, hw, AeneasMutString.pushStr, hd, Functor.map]
    | pushChar ch =>
      simp only [step] at h
      cases hc : readC penv env t with
      | none => simp [hc] at h
      | some c =>
        obtain ⟨e, ty⟩ := c
        cases ty <;> simp only [hc] at h <;> try (cases h)
        obtain ⟨v, hv, hr⟩ := readC_sound ctx lv hP hL hc
        cases v <;> simp only [Rel] at hr
        rename_i s
        refine ⟨.string (s.push ch), ?_, hK _ _ T ?_ h⟩
        · simp [AeneasScalar.evalCalls, AeneasScalar.evalStringEdit, hv, AeneasMutString.push, Functor.map]
        · simp only [Rel]
          rw [← String.append_singleton]
          exact concat_str ctx lv hr (by simp [evalE])
  | branch c y n ihy ihn =>
    intro T h
    cases c with
    | atom c =>
      cases T with
      | branch c' Y N =>
        cases c' with
        | atom c' =>
          simp only [step, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hc, hy⟩, hn⟩ := h
          obtain ⟨v, hv, hr⟩ := readC_sound ctx lv hP hL hc
          cases v <;> simp only [Rel] at hr
          rename_i b
          cases b with
          | true =>
            obtain ⟨w, hw, hΦ⟩ := ihy Y hy
            refine ⟨w, ?_, ?_⟩
            · simp [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hv, hw]
            · simpa [evalT, Cond.expr, hr] using hΦ
          | false =>
            obtain ⟨w, hw, hΦ⟩ := ihn N hn
            refine ⟨w, ?_, ?_⟩
            · simp [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hv, hw]
            · simpa [evalT, Cond.expr, hr] using hΦ
        | _ => simp [step] at h
      | _ => simp [step] at h
    | _ => simp [step] at h
  | _ => first | trivial | (intro T h; simp [step] at h)

theorem chk_sound (I : Nat) : ∀ (A : ATree) {env : List CEnt} {L : List AValue} (T : Tree),
    Agree ctx lv env L → chk penv I env A T = true →
      ∃ s, AeneasScalar.evalCalls calls P L A = .ok (.string s) ∧ evalT ctx lv T = .cell I s (.ok .undef) := by
  intro A
  induction A using AeneasScalar.Tree.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True) with
  | bind ty v body _ ih =>
    intro env L T hL h
    simp only [chk] at h
    obtain ⟨w, hw, s, hs, ho⟩ := step_sound ctx lv calls P penv hP
      (fun w O => ∃ s, AeneasScalar.evalCalls calls P (L ++ [w]) body = .ok (.string s) ∧ O = .cell I s (.ok .undef))
      _ hL (fun c w T' hr hk => ih T' (agree_snoc ctx lv hL hr) hk) v T h
    exact ⟨s, by simp [AeneasScalar.evalCalls, hw, hs], ho⟩
  | ret a =>
    intro env L T hL h
    simp only [chk] at h
    obtain ⟨v, hv, s, rfl, ho⟩ := step_sound ctx lv calls P penv hP
      (fun v O => ∃ s, v = .string s ∧ O = .cell I s (.ok .undef)) (leaf I) hL
      (fun c v T' hr hk => leaf_sound ctx lv hr hk) _ T h
    exact ⟨s, hv, ho⟩
  | stringEdit op t o =>
    intro env L T hL h
    simp only [chk] at h
    obtain ⟨v, hv, s, rfl, ho⟩ := step_sound ctx lv calls P penv hP
      (fun v O => ∃ s, v = .string s ∧ O = .cell I s (.ok .undef)) (leaf I) hL
      (fun c v T' hr hk => leaf_sound ctx lv hr hk) _ T h
    exact ⟨s, hv, ho⟩
  | branch c y n _ _ =>
    intro env L T hL h
    simp only [chk] at h
    obtain ⟨v, hv, s, rfl, ho⟩ := step_sound ctx lv calls P penv hP
      (fun v O => ∃ s, v = .string s ∧ O = .cell I s (.ok .undef)) (leaf I) hL
      (fun c v T' hr hk => leaf_sound ctx lv hr hk) _ T h
    exact ⟨s, hv, ho⟩
  | _ => first | trivial | (intro env L T hL h; simp [chk] at h)

end

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {w : β} (h : (x >>= f) = .ok w) :
    ∃ a, x = .ok a ∧ f a = .ok w := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem decode_borrowOwned {text : String} {view : Aeneas.Std.Str}
    (ok : AeneasBorrowedText.borrowOwned text = .ok view) : AeneasBorrowedText.decode view = some text := by
  have h := AeneasLiveCopy.copy_text ok
  unfold AeneasBorrowedText.toOwned at h
  split at h
  · rename_i t ht
    have := Result.ok_injective h; subst this; exact ht
  · exact absurd h fail_not_ok

theorem readCs_sound (ctx : Ctx) (lv : List Value) {penv env : List CEnt} {P L : List AValue}
    (hP : Agree ctx lv penv P) (hL : Agree ctx lv env L) :
    ∀ {xs : List AExpr} {cs : List CEnt}, readCs penv env xs = some cs →
      ∃ vs, AeneasScalar.evalArguments P L xs = some vs ∧ Agree ctx lv cs vs
  | [], cs, h => by simp only [readCs, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: rest, cs, h => by
    cases ha : readC penv env a with
    | none => simp [readCs, ha] at h
    | some c =>
    cases hr : readCs penv env rest with
    | none => simp [readCs, ha, hr] at h
    | some cs' =>
    simp [readCs, ha, hr] at h; subst h
    obtain ⟨v, hv, hrv⟩ := readC_sound ctx lv hP hL ha
    obtain ⟨vs, hvs, hag⟩ := readCs_sound ctx lv hP hL hr
    exact ⟨v :: vs, by simp [AeneasScalar.evalArguments, hv, hvs], .cons hrv hag⟩

/-- Each function `fns` may inline is what `calls` runs, where `calls` does not
fail outright. -/
def FnsOk (fns : Fns) (calls : AeneasScalar.CallResolver) : Prop :=
  ∀ f t, fns f = some t → ∀ vs, calls f vs = .fail .undef ∨ calls f vs = AeneasScalar.evalCalls calls vs [] t

section
variable (ctx : Ctx) (lv : List Value) (calls : AeneasScalar.CallResolver) (fns : Fns) (hF : FnsOk fns calls)
include hF

/-- What `chkK` claims of a step: where Rust's step returns `v`, JavaScript goes
on as `K` checked, and `Φ` holds of `v` and JavaScript's outcome. -/
def ChkClaim (d : Nat) (A : ATree) : Prop :=
  ∀ (Φ : AValue → Outcome → Prop) (penv env : List CEnt) (P L : List AValue) (T : Tree)
    (K : CEnt → Tree → Bool), Agree ctx lv penv P → Agree ctx lv env L →
    (∀ c v T', Rel ctx lv c v → K c T' = true → Φ v (evalT ctx lv T')) →
    chkK fns d penv env A T K = true →
    ∀ v, AeneasScalar.evalCalls calls P L A = .ok v → Φ v (evalT ctx lv T)

omit hF in
/-- `chkK_sound` at one depth, given its calls. -/
theorem chkK_go (d : Nat) (hcall : ∀ f args, ChkClaim ctx lv calls fns d (.call f args)) :
    ∀ A, ChkClaim ctx lv calls fns d A := by
  intro A
  induction A using AeneasScalar.Tree.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True) with
  | bind ty v body ihv ihb =>
    intro Φ penv env P L T K hP hL hK h w hw
    simp only [chkK, chkI] at h
    obtain ⟨x, hv, hb⟩ := bind_ok_inv (by simpa only [AeneasScalar.evalCalls] using hw)
    exact ihv (fun x' O => AeneasScalar.evalCalls calls P (L ++ [x']) body = .ok w → Φ w O)
      penv env P L T _ hP hL
      (fun c x' T' hr hk hx => ihb Φ penv (env ++ [c]) P (L ++ [x']) T' K hP (agree_snoc ctx lv hL hr) hK hk w hx)
      h x hv hb
  | call f args => exact hcall f args
  | text op a =>
    intro Φ penv env P L T K hP hL hK h w hw
    cases op <;> simp only [chkK, chkI] at h <;> try (cases h)
    cases hc : readC penv env a with
    | none => simp [hc] at h
    | some c =>
      obtain ⟨e, ty⟩ := c
      cases ty <;> simp only [hc] at h <;> try (cases h)
      obtain ⟨x, hx, hr⟩ := readC_sound ctx lv hP hL hc
      cases x <;> simp only [Rel] at hr
      rename_i s
      simp only [AeneasScalar.evalCalls, hx, AeneasScalar.evalText] at hw
      obtain ⟨view, hb, hw'⟩ := bind_ok_inv hw
      have : w = .str view := (Result.ok_injective hw').symm
      subst this
      exact hK _ _ T (show Rel ctx lv ⟨e, .str⟩ (.str view) from ⟨s, hr, decode_borrowOwned hb⟩) h
  | branch c y n ihy ihn =>
    intro Φ penv env P L T K hP hL hK h w hw
    cases c with
    | atom c =>
      simp only [chkK, chkI, Bool.or_eq_true] at h
      rcases h with h | h
      · cases hj : jsBranch T with
        | none => simp [hj] at h
        | some cYN =>
          obtain ⟨c', Y, N⟩ := cYN
          have hT : T = .branch (.atom c') Y N := by
            unfold jsBranch at hj; split at hj
            · cases hj; rfl
            · cases hj
          subst hT
          simp only [hj, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hc, hy⟩, hn⟩ := h
          obtain ⟨x, hx, hr⟩ := readC_sound ctx lv hP hL hc
          cases x <;> simp only [Rel] at hr
          rename_i b
          cases b with
          | true =>
            simp only [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hx, ite_true] at hw
            simpa [evalT, Cond.expr, hr] using ihy Φ penv env P L Y K hP hL hK hy w hw
          | false =>
            simp only [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hx] at hw
            simpa [evalT, Cond.expr, hr] using ihn Φ penv env P L N K hP hL hK hn w (by simpa using hw)
      · cases hc : readC penv env c with
        | none => simp [hc] at h
        | some ce =>
          obtain ⟨e, ty⟩ := ce
          obtain ⟨x, hx, hr⟩ := readC_sound ctx lv hP hL hc
          cases ty <;> simp only [hc] at h <;> try (cases h)
          cases e <;> try simp at h
          rename_i b
          cases x <;> simp only [Rel, evalE, Option.some.injEq, Value.bool.injEq] at hr
          subst hr
          cases b with
          | true =>
            simp only [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hx, ite_true] at hw
            exact ihy Φ penv env P L T K hP hL hK (by simpa [chkK] using h) w hw
          | false =>
            simp only [AeneasScalar.evalCalls, AeneasScalar.evalCondition, hx] at hw
            exact ihn Φ penv env P L T K hP hL hK (by simpa [chkK] using h) w (by simpa using hw)
    | _ => simp [chkK, chkI] at h
  | ret a =>
    intro Φ penv env P L T K hP hL hK h w hw
    simp only [chkK, chkI] at h
    obtain ⟨v, hv, hΦ⟩ := step_sound ctx lv calls P penv hP Φ K hL hK _ T h
    rw [hv] at hw; cases Result.ok_injective hw; exact hΦ
  | stringEdit op t o =>
    intro Φ penv env P L T K hP hL hK h w hw
    simp only [chkK, chkI] at h
    obtain ⟨v, hv, hΦ⟩ := step_sound ctx lv calls P penv hP Φ K hL hK _ T h
    rw [hv] at hw; cases Result.ok_injective hw; exact hΦ
  | _ => first | trivial | (intro Φ penv env P L T K hP hL hK h; simp [chkK, chkI] at h)

theorem chkK_sound : ∀ d A, ChkClaim ctx lv calls fns d A := by
  intro d
  induction d with
  | zero => exact chkK_go ctx lv calls fns 0 (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp only [chkK, chkI] at h; split at h <;> simp [chkAt] at h)
  | succ d ihd =>
    refine chkK_go ctx lv calls fns (d + 1) ?_
    intro f args Φ penv env P L T K hP hL hK h w hw
    simp only [chkK, chkI] at h
    cases hr : readCs penv env args with
    | none => simp [hr] at h
    | some penv' =>
    cases ht : fns f with
    | none => simp [hr, chkAt, ht] at h
    | some t =>
    simp only [hr, chkAt, ht] at h
    obtain ⟨vs, hvs, hag⟩ := readCs_sound ctx lv hP hL hr
    simp only [AeneasScalar.evalCalls, hvs] at hw
    rcases hF f t ht vs with hf | hf
    · rw [hf] at hw; exact absurd hw fail_not_ok
    · rw [hf] at hw
      exact ihd t Φ penv' [] vs [] T K hag .nil hK h w hw
end

/-- An export taking a `&mut String` cell as argument `I` (the record at `a`):
where the checker relates the Rust function's tree to the export's, calling
it on arguments that pass its guards (and describe the Rust arguments, `hp`)
returns `undefined`, leaves the string the Rust function returns in the cell's
`value` field, and keeps every other object of the caller's heap. -/
theorem cell_export_agrees {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (I : Nat) (penv : List CEnt) {src : ATree} (hck : chk penv I [] src target = true)
    (calls : AeneasScalar.CallResolver) (P : List AValue) {model : Result String}
    (source : AeneasScalar.evalCalls calls P [] src = (do return .string (← model)))
    (vs : List Value) (h0 : Heap) (hok : allOk h0 (pad tys.length vs) tys = true)
    (hp : Agree ⟨vs, h0, 0⟩ [] penv P) {a : Nat} {fs : List (Name × Value)}
    (ha : vs[I]? = some (.ref a)) (hrec : h0[a]? = some (.record fs)) :
    ∃ s, model = .ok s ∧ ∃ f h, callExportWith f prog path exported vs h0 = .ok (.undef, h) ∧
      h[a]? = some (.record (setFieldIn fs "value" (.str s))) ∧
      ∀ b o, b < h0.length → b ≠ a → h0[b]? = some o → h[b]? = some o := by
  obtain ⟨t, ht, same⟩ := AeneasJsCoreScalar.computes hc
  have hl := symExport_with_sound ht vs h0 hok 0
  rw [same] at hl
  obtain ⟨s, hs, he⟩ := chk_sound ⟨vs, h0, 0⟩ [] calls P penv hp I src target List.Forall₂.nil hck
  rw [he] at hl
  have hm : model = .ok s := by
    rw [source] at hs
    cases model <;> simp [Functor.map] at hs
    subst hs; rfl
  simp only [Lands, ha] at hl
  obtain ⟨f, h, hf, hk⟩ := hl
  refine ⟨s, hm, f, h, hf, ?_, ?_⟩
  · have hlt : a < h0.length := (List.getElem?_eq_some_iff.mp hrec).1
    have hka := hk.1 a _ hlt (fun _ _ h => by cases h) hrec
    unfold CellKept at hka; dsimp only at hka
    split at hka
    · obtain ⟨fs', e, h'⟩ := hka
      cases e; exact h'
    · contradiction
  · intro b o hb hne hbo
    have hkb := hk.1 b o hb (fun _ _ h => by cases h) hbo
    unfold CellKept at hkb; dsimp only at hkb
    split at hkb
    · contradiction
    · exact hkb

theorem leafRet_sound (ctx : Ctx) (lv : List Value) {c : CEnt} {v : AValue} {T : Tree}
    (hr : Rel ctx lv c v) (h : leafRet c T = true) :
    ∃ s, v = .string s ∧ evalT ctx lv T = .ok (.str s) := by
  unfold leafRet at h
  split at h
  · simp only [beq_iff_eq] at h
    subst h
    cases v <;> simp only [Rel] at hr
    exact ⟨_, rfl, by simp [evalT, hr]⟩
  · cases h

/-- An export returning a `String`, whose body may lend its strings to functions
editing them (`chkK`, inlining `fns`): where the Rust function returns `s`,
calling the export on arguments that pass its guards (and describe the Rust
arguments, `hp`) returns `s` and keeps every object of the caller's heap. -/
theorem ret_export_agrees {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (fns : Fns) (d : Nat) (penv : List CEnt) {src : ATree} (hck : chkK fns d penv [] src target leafRet = true)
    (calls : AeneasScalar.CallResolver) (hF : FnsOk fns calls) (P : List AValue) {model : Result String}
    (source : AeneasScalar.evalCalls calls P [] src = (do return .string (← model)))
    (vs : List Value) (h0 : Heap) (hok : allOk h0 (pad tys.length vs) tys = true)
    (hp : Agree ⟨vs, h0, 0⟩ [] penv P) :
    ∀ s, model = .ok s → ∃ f h, callExportWith f prog path exported vs h0 = .ok (.str s, h) ∧
      ∀ b o, b < h0.length → h0[b]? = some o → h[b]? = some o := by
  intro s hm
  obtain ⟨t, ht, same⟩ := AeneasJsCoreScalar.computes hc
  have hl := symExport_with_sound ht vs h0 hok 0
  rw [same] at hl
  have hs : AeneasScalar.evalCalls calls P [] src = .ok (.string s) := by rw [source, hm]; simp [pure_tc_eq]
  obtain ⟨s', hs', he⟩ := chkK_sound ⟨vs, h0, 0⟩ [] calls fns hF d src
    (fun v O => ∃ s, v = .string s ∧ O = .ok (.str s)) penv [] P [] target leafRet hp .nil
    (fun c v T' hr hk => leafRet_sound _ _ hr hk) hck _ hs
  cases hs'
  rw [he] at hl
  obtain ⟨f, h, hf, hk⟩ := hl
  refine ⟨f, h, hf, fun b o hb hbo => ?_⟩
  have hkb := hk.1 b o hb (fun _ _ h => by cases h) hbo
  exact hkb

end AeneasJsCoreCells
