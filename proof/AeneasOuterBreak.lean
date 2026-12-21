/- Per-step control proof for an inner loop with three possible normal exits.
   The state may contain an observable trace. The premises about the fresh
   slot and the actual LLBC branch and cleanup encoding are checked separately. -/
namespace AeneasOuterBreak

inductive Exit (σ : Type) where
  | again (s : σ)
  | localBreak (s : σ)
  | outerContinue (s : σ)
  | outerBreak (s : σ)
  | stopped (s : σ) (errorId : Nat)

inductive Step (σ : Type) where
  | nextInner (s : σ)
  | nextOuter (s : σ)
  | afterOuter (s : σ)
  | failed (s : σ) (errorId : Nat)

inductive Edge (σ : Type) where
  | repeat (s : σ)
  | dispatch (s : σ) (tag : UInt32)
  | failed (s : σ) (errorId : Nat)

variable {σ : Type}

def source (rest : σ → Step σ) : Exit σ → Step σ
  | .again s => .nextInner s
  | .localBreak s => rest s
  | .outerContinue s => .nextOuter s
  | .outerBreak s => .afterOuter s
  | .stopped s e => .failed s e

def project : Exit σ → Edge σ
  | .again s => .repeat s
  | .localBreak s => .dispatch s 0
  | .outerContinue s => .dispatch s 1
  | .outerBreak s => .dispatch s 2
  | .stopped s e => .failed s e

def route (rest : σ → Step σ) : Edge σ → Step σ
  | .repeat s => .nextInner s
  | .dispatch s tag => if tag = 1 then .nextOuter s else if tag = 2 then .afterOuter s else rest s
  | .failed s e => .failed s e

theorem exitLaw (rest : σ → Step σ) (x : Exit σ) :
    route rest (project x) = source rest x := by
  cases x <;> rfl

def observe (step : σ → Step σ) : Nat → σ → Option (Step σ)
  | 0, _ => none
  | n + 1, s =>
    match step s with
    | .nextInner t => observe step n t
    | other => some other

theorem prefixLaw (rest : σ → Step σ) (body : σ → Exit σ) (n : Nat) (s : σ) :
    observe (fun x => route rest (project (body x))) n s =
      observe (fun x => source rest (body x)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe, observe, exitLaw]
    cases source rest (body s) with
    | nextInner t => exact ih t
    | _ => rfl

#print axioms exitLaw
#print axioms prefixLaw
end AeneasOuterBreak
