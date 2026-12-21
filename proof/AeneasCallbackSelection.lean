/- A finite call trace in a declaration graph. This models the projection
   premise, not the implementation of the Charon decoder or dynamic dispatch.
   Bodies and IDs stay fixed. Only traversal through hidden vertices is lost. -/
namespace AeneasCallbackSelection

variable {α : Type}

def trace (edge : α → α → Prop) (x : α) : List α → Prop
  | [] => True
  | y :: rest => edge x y ∧ trace edge y rest

def visible (keep : α → Prop) (edge : α → α → Prop) (x y : α) : Prop :=
  keep x ∧ keep y ∧ edge x y

theorem preserve (keep : α → Prop) (edge : α → α → Prop)
    (closed : ∀ x y, keep x → edge x y → keep y)
    (x : α) (selected : keep x) (path : List α) :
    trace (visible keep edge) x path ↔ trace edge x path := by
  induction path generalizing x with
  | nil => exact Iff.rfl
  | cons y rest ih =>
    constructor
    · rintro ⟨⟨_, hy, step⟩, tail⟩
      exact ⟨step, (ih y hy).mp tail⟩
    · rintro ⟨step, tail⟩
      have hy := closed x y selected step
      exact ⟨⟨selected, hy, step⟩, (ih y hy).mpr tail⟩

theorem lostEdge (keep : α → Prop) (edge : α → α → Prop)
    (x y : α) (step : edge x y) (hidden : ¬ keep y) :
    trace edge x [y] ∧ ¬ trace (visible keep edge) x [y] :=
  ⟨⟨step, trivial⟩, fun h => hidden h.1.2.1⟩

#print axioms preserve
#print axioms lostEdge
end AeneasCallbackSelection
