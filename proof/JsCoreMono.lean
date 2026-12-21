import JsCore

/-!
# More fuel never changes a JsCore answer

Every JsCore evaluator takes a fuel bound and answers `.error .fuel` when it
runs out. This file proves that any other answer is final: running with more
fuel gives exactly the same result. Proofs about JsCore can then pick any
large enough fuel instead of tracking exact amounts.
-/
namespace JsCore

/-- `a` ran out of fuel, or agrees with `b`. -/
def FuelLe (a b : Except Fault α) : Prop := a = .error .fuel ∨ a = b

theorem FuelLe.refl (a : Except Fault α) : FuelLe a a := Or.inr rfl

theorem FuelLe.trans {a b c : Except Fault α} (h₁ : FuelLe a b) (h₂ : FuelLe b c) : FuelLe a c := by
  rcases h₁ with h₁ | rfl
  · exact Or.inl h₁
  · exact h₂

theorem FuelLe.fuel (b : Except Fault α) : FuelLe (.error .fuel) b := Or.inl rfl

theorem FuelLe.bind {a a' : Except Fault α} {g g' : α → Except Fault β}
    (ha : FuelLe a a') (hg : ∀ x, FuelLe (g x) (g' x)) : FuelLe (a >>= g) (a' >>= g') := by
  rcases ha with ha | rfl
  · subst ha; exact Or.inl rfl
  · cases a with
    | error e => exact Or.inr rfl
    | ok x => exact hg x

theorem FuelLe.eq_of_ne {a b : Except Fault α} (h : FuelLe a b) (ne : a ≠ .error .fuel) : b = a := by
  rcases h with h | h
  · exact absurd h ne
  · exact h.symm

/-- Everything JsCore evaluates, one fuel step apart. -/
def Step (f : Nat) : Prop :=
  (∀ p path ls h e, FuelLe (evalExpr f p path ls h e) (evalExpr (f + 1) p path ls h e)) ∧
  (∀ p path ls h es, FuelLe (evalList f p path ls h es) (evalList (f + 1) p path ls h es)) ∧
  (∀ p path ls h fs, FuelLe (evalFields f p path ls h fs) (evalFields (f + 1) p path ls h fs)) ∧
  (∀ p path n args h, FuelLe (callFunction f p path n args h) (callFunction (f + 1) p path n args h)) ∧
  (∀ p path c ls h bs, FuelLe (execDecl f p path c ls h bs) (execDecl (f + 1) p path c ls h bs)) ∧
  (∀ p path ls h s, FuelLe (execStmt f p path ls h s) (execStmt (f + 1) p path ls h s)) ∧
  (∀ p path ls h ss, FuelLe (execList f p path ls h ss) (execList (f + 1) p path ls h ss))

macro "fuel_mono" : tactic => `(tactic| (
  repeat (first
    | exact FuelLe.refl _
    | assumption
    | apply FuelLe.bind
    | intro ⟨_, _, _⟩
    | intro ⟨_, _⟩
    | intro _
    | split
    | apply_assumption)))

/-- As `fuel_mono`, but closing a step by the induction hypothesis before
splitting: a sub-expression whose value needs a hypothesis to compute (a
module constant) is not split by constructor. -/
macro "fuel_mono_expr" : tactic => `(tactic| (
  repeat (first
    | exact FuelLe.refl _
    | assumption
    | apply FuelLe.bind
    | intro ⟨_, _, _⟩
    | intro ⟨_, _⟩
    | intro _
    | apply_assumption
    | split)))

theorem step_zero : Step 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
    | (simp only [evalExpr]; exact FuelLe.fuel _)
    | (simp only [evalList]; exact FuelLe.fuel _)
    | (simp only [evalFields]; exact FuelLe.fuel _)
    | (simp only [callFunction]; exact FuelLe.fuel _)
    | (simp only [execDecl]; exact FuelLe.fuel _)
    | (simp only [execStmt]; exact FuelLe.fuel _)
    | (simp only [execList]; exact FuelLe.fuel _)

section
variable {f : Nat} (ih : Step f)
include ih

theorem step_expr : ∀ p path ls h e, FuelLe (evalExpr (f + 1) p path ls h e) (evalExpr (f + 2) p path ls h e) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path ls h e
  cases e <;> simp only [evalExpr] <;> fuel_mono_expr

theorem step_list : ∀ p path ls h es, FuelLe (evalList (f + 1) p path ls h es) (evalList (f + 2) p path ls h es) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path ls h es
  cases es <;> simp only [evalList] <;> fuel_mono

theorem step_fields : ∀ p path ls h fs, FuelLe (evalFields (f + 1) p path ls h fs) (evalFields (f + 2) p path ls h fs) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path ls h fs
  cases fs <;> simp only [evalFields] <;> fuel_mono

theorem step_call : ∀ p path n args h, FuelLe (callFunction (f + 1) p path n args h) (callFunction (f + 2) p path n args h) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path n args h
  simp only [callFunction]; fuel_mono

theorem step_decl : ∀ p path c ls h bs, FuelLe (execDecl (f + 1) p path c ls h bs) (execDecl (f + 2) p path c ls h bs) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path c ls h bs
  cases bs <;> simp only [execDecl] <;> fuel_mono

theorem step_stmt : ∀ p path ls h s, FuelLe (execStmt (f + 1) p path ls h s) (execStmt (f + 2) p path ls h s) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path ls h s
  cases s
  case decl => simp only [execStmt]; fuel_mono
  case assign t _ _ => cases t <;> simp only [execStmt] <;> fuel_mono
  case eval => simp only [execStmt]; fuel_mono
  case block => simp only [execStmt]; fuel_mono
  case branch c yes no =>
    unfold execStmt
    apply FuelLe.bind (hE _ _ _ _ _)
    intro ⟨v, h'⟩
    rcases v with _ | ⟨_ | _⟩ | _ | _ | _ | _ <;> rcases no with _ | no <;>
      first | exact FuelLe.refl _ | exact hS _ _ _ _ _
  case loop label c body =>
    unfold execStmt
    apply FuelLe.bind (hE _ _ _ _ _)
    intro ⟨v, h'⟩
    rcases v with _ | ⟨_ | _⟩ | _ | _ | _ | _ <;> try exact FuelLe.refl _
    apply FuelLe.bind (hS _ _ _ _ _)
    intro ⟨fl, ls', h''⟩
    dsimp only
    repeat' split
    all_goals
      first | exact FuelLe.refl _ | exact hS _ _ _ _ _
  case switch => simp only [execStmt]; fuel_mono
  case brk => simp only [execStmt]; fuel_mono
  case cont => simp only [execStmt]; fuel_mono
  case ret v => cases v <;> simp only [execStmt] <;> fuel_mono
  case throw => simp only [execStmt]; fuel_mono
  case labeled l body =>
    unfold execStmt
    apply FuelLe.bind (hS _ _ _ _ _)
    intro ⟨fl, ls', h''⟩
    dsimp only
    repeat' split
    all_goals exact FuelLe.refl _

theorem step_stmts : ∀ p path ls h ss, FuelLe (execList (f + 1) p path ls h ss) (execList (f + 2) p path ls h ss) := by
  obtain ⟨hE, hL, hF, hC, hD, hS, hX⟩ := ih
  intro p path ls h ss
  cases ss <;> simp only [execList] <;> fuel_mono

end

theorem step : ∀ f, Step f
  | 0 => step_zero
  | _ + 1 => let ih := step _
    ⟨step_expr ih, step_list ih, step_fields ih, step_call ih, step_decl ih, step_stmt ih, step_stmts ih⟩

theorem FuelLe.chain {F : Nat → Except Fault α} (h : ∀ f, FuelLe (F f) (F (f + 1))) :
    ∀ {f g}, f ≤ g → FuelLe (F f) (F g) := by
  intro f g le
  induction le with
  | refl => exact FuelLe.refl _
  | step _ ih => exact ih.trans (h _)

theorem FuelLe.lift {F : Nat → Except Fault α} (h : ∀ f, FuelLe (F f) (F (f + 1)))
    {f g : Nat} {r : Except Fault α} (run : F f = r) (ne : r ≠ .error .fuel) (le : f ≤ g) : F g = r := by
  subst run; exact (FuelLe.chain h le).eq_of_ne ne

theorem evalExpr_lift (run : evalExpr f p path ls h e = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    evalExpr g p path ls h e = r := FuelLe.lift (F := fun f => evalExpr f p path ls h e) (fun f => (step f).1 _ _ _ _ _) run ne le

theorem evalList_lift (run : evalList f p path ls h es = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    evalList g p path ls h es = r :=
  FuelLe.lift (F := fun f => evalList f p path ls h es) (fun f => (step f).2.1 _ _ _ _ _) run ne le

theorem evalFields_lift (run : evalFields f p path ls h fs = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    evalFields g p path ls h fs = r :=
  FuelLe.lift (F := fun f => evalFields f p path ls h fs) (fun f => (step f).2.2.1 _ _ _ _ _) run ne le

theorem callFunction_lift (run : callFunction f p path n args h = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    callFunction g p path n args h = r :=
  FuelLe.lift (F := fun f => callFunction f p path n args h) (fun f => (step f).2.2.2.1 _ _ _ _ _) run ne le

theorem execDecl_lift (run : execDecl f p path c ls h bs = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    execDecl g p path c ls h bs = r :=
  FuelLe.lift (F := fun f => execDecl f p path c ls h bs) (fun f => (step f).2.2.2.2.1 _ _ _ _ _ _) run ne le

theorem execStmt_lift (run : execStmt f p path ls h s = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    execStmt g p path ls h s = r :=
  FuelLe.lift (F := fun f => execStmt f p path ls h s) (fun f => (step f).2.2.2.2.2.1 _ _ _ _ _) run ne le

theorem execList_lift (run : execList f p path ls h ss = r) (ne : r ≠ .error .fuel) (le : f ≤ g) :
    execList g p path ls h ss = r :=
  FuelLe.lift (F := fun f => execList f p path ls h ss) (fun f => (step f).2.2.2.2.2.2 _ _ _ _ _) run ne le

end JsCore
