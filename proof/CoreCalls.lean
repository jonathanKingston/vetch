import CoreScalar

/- Initial models for closed typed calls and caller-frame restoration. They do
not prove the Rust validator, frame machine, Oxc lowering or recursive termination. -/
namespace CoreCalls
open CoreScalar (Trap)
inductive Ty where | u32 | bool | unit

def Denote : Ty → Type
  | .u32 => Fin 4294967296
  | .bool => Bool
  | .unit => Unit

def Args : List Ty → Type
  | [] => Unit
  | t :: ts => Denote t × Args ts

abbrev Outcome (α : Type) := Except Trap α
structure Function (parameters : List Ty) (result : Ty) where
  body : Args parameters → Outcome (Denote result)
structure Entry where
  parameters : List Ty
  result : Ty
  definition : Function parameters result

def callAt {n : Nat} (table : Fin n → Entry) (index : Fin n)
    (arguments : Args (table index).parameters) : Outcome (Denote (table index).result) :=
  (table index).definition.body arguments

theorem call_uses_selected_signature_and_body {n : Nat} (table : Fin n → Entry)
    (index : Fin n) (arguments : Args (table index).parameters) :
    callAt table index arguments = (table index).definition.body arguments := rfl

theorem successful_u32_call_is_bounded (f : Function parameters .u32)
    (arguments : Args parameters) :
    match f.body arguments with
    | .ok value => value.val < 4294967296
    | .error _ => True := by
  generalize f.body arguments = result
  cases result with
  | ok value => exact value.isLt
  | error _ => trivial

/- SSA operands are read from one saved caller environment before the call. -/
def prepare {α : Type} (saved : Nat → α) (operands : List Nat) : List α := operands.map saved

def restoreValue {α : Type} (saved : Nat → α) (target : Nat) (result : α) (id : Nat) : α :=
  if id = target then result else saved id

theorem arguments_are_read_simultaneously {α : Type} (saved : Nat → α) (a b : Nat) :
    prepare saved [b, a] = [saved b, saved a] := rfl

theorem return_sets_only_result {α : Type} (saved : Nat → α) (target : Nat) (result : α) :
    restoreValue saved target result target = result := by simp [restoreValue]

theorem return_preserves_other_values {α : Type} (saved : Nat → α) (target other : Nat)
    (result : α) (h : other ≠ target) :
    restoreValue saved target result other = saved other := by simp [restoreValue, h]

theorem return_preserves_saved_operands {α : Type} (saved : Nat → α) (target : Nat)
    (result : α) (operands : List Nat) (h : target ∉ operands) :
    prepare (restoreValue saved target result) operands = prepare saved operands := by
  unfold prepare
  apply List.map_congr_left
  intro id member
  have distinct : id ≠ target := by
    intro equal
    subst id
    exact h member
  exact return_preserves_other_values saved target id result distinct

/- Exceptions abort the pending continuation, including Unit-returning calls. -/
def resumeCall {α β : Type} (outcome : Outcome α) (later : α → Outcome β) : Outcome β :=
  outcome >>= later

theorem return_resumes_continuation {α β : Type} (value : α) (later : α → Outcome β) :
    resumeCall (.ok value) later = later value := rfl

theorem call_error_unwinds {α β : Type} (error : Trap) (later : α → Outcome β) :
    resumeCall (.error error) later = .error error := rfl

/- A forward edge with one incoming transfer and no implicit payload
   only reads saved SSA values. A separate function would first gather
   those values into a fresh argument list. Inlining instead uses the
   corresponding saved name at each use. Both interpretations preserve
   repeated or permuted operands. The continuation includes all later
   effects, including any recursive call. -/
def captured {α : Type} (saved : Nat → α) (args : List Nat) (i : Fin args.length) : α :=
  (prepare saved args)[i.val]'(by simp [prepare])

theorem forward_transfer {α β : Type} {args : List Nat}
    (before : Outcome (Nat → α)) (next : (Fin args.length → α) → Outcome β) :
    resumeCall before (fun saved => next (captured saved args)) =
    resumeCall before (fun saved => next (fun i => saved (args.get i))) := by
  cases before with
  | error _ => rfl
  | ok saved =>
    apply congrArg next
    funext i
    simp [captured, prepare, List.get_eq_getElem]

#print axioms forward_transfer

#print axioms call_uses_selected_signature_and_body
#print axioms successful_u32_call_is_bounded
#print axioms arguments_are_read_simultaneously
#print axioms return_sets_only_result
#print axioms return_preserves_other_values
#print axioms return_preserves_saved_operands
#print axioms return_resumes_continuation
#print axioms call_error_unwinds
end CoreCalls
