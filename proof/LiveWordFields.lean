import Std

/- State is external. A setter can change the next getter and can write
before throwing. A failure stops the sequence without undoing its prefix.
This model assumes the checked field and call schedule. -/
namespace LiveWordFields

abbrev Action (S E A : Type) := S → S × Except E A

variable {S E A B : Type}

def bind (act : Action S E A) (next : A → Action S E B) : Action S E B :=
  fun s =>
    match act s with
    | (s', .ok a) => next a s'
    | (s', .error e) => (s', .error e)

def update (store : UInt32 → Action S E Unit) (load : Action S E UInt32)
    (x : UInt32) : Action S E UInt32 :=
  bind (store x) (fun _ => load)

theorem stop_on_error (act : Action S E A) (next : A → Action S E B)
    (s after : S) (e : E) (fail : act s = (after, .error e)) :
    bind act next s = (after, .error e) := by
  simp [bind, fail]

theorem after_store (store : UInt32 → Action S E Unit) (load : Action S E UInt32)
    (s after : S) (x : UInt32) (wrote : store x s = (after, .ok ())) :
    update store load x s = load after := by
  simp [update, bind, wrote]

theorem getter_failure (store : UInt32 → Action S E Unit) (load : Action S E UInt32)
    (s after last : S) (x : UInt32) (e : E)
    (wrote : store x s = (after, .ok ())) (failed : load after = (last, .error e)) :
    update store load x s = (last, .error e) := by
  rw [after_store store load s after x wrote, failed]

def checkedAdd (panic : E) (x y : UInt32) : Action S E UInt32 :=
  fun s => if x.toNat + y.toNat < 2^32 then (s, .ok (x+y)) else (s, .error panic)

theorem overflow_after_store (first : Action S E Unit) (rest : UInt32 → Action S E B)
    (s after : S) (x y : UInt32) (panic : E)
    (ok : first s = (after, .ok ())) (overflow : 2^32 ≤ x.toNat + y.toNat) :
    bind first (fun _ => bind (checkedAdd panic x y) rest) s = (after, .error panic) := by
  simp [bind, ok, checkedAdd, Nat.not_lt.mpr overflow]

-- On stable plain data the owned source can simplify the result to
-- its input word. The second component of the record is untouched.
theorem stable_reload (x old sibling : UInt32) :
    update (S := UInt32 × UInt32) (E := E)
      (fun n s => ((n, s.2), .ok ())) (fun s => (s, .ok s.1))
      x (old, sibling) = ((x, sibling), .ok x) := by rfl

#print axioms stable_reload

theorem live_result :
    let setter : UInt32 → Action UInt32 Unit Unit := fun n _ => (n+4, .ok ())
    let getter : Action UInt32 Unit UInt32 := fun s => (s, .ok (s+4))
    update setter getter 7 3 = (11, .ok 15) := by rfl

#print axioms stop_on_error
#print axioms after_store
#print axioms getter_failure
#print axioms overflow_after_store
#print axioms live_result
end LiveWordFields
