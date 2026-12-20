import Std

namespace CoreDispatchPrefix

/- Model of the pure constructor and immediate conversion match after public
   arguments have been admitted. The table and closed bodies are checked by
   the executable source witness. No successful handler behavior is assumed. -/
structure Event where
  raw : UInt32

def decode (selection : UInt32 → Option α) (code : UInt32) : Except Unit α :=
  match selection code with
  | none => .error ()
  | some tag => .ok tag

def source (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) : σ :=
  let event := Event.mk handle
  match decode selection code with
  | .error _ => initial
  | .ok tag => run tag event initial

def direct (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) : σ :=
  match selection code with
  | none => initial
  | some tag => run tag ⟨handle⟩ initial

theorem immediate_match_preserves_dispatch
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) :
    source selection run code handle initial = direct selection run code handle initial := by
  unfold source decode direct
  cases selection code <;> rfl

theorem unknown_action_leaves_state
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) (unknown : selection code = none) :
    direct selection run code handle initial = initial := by
  unfold direct
  rw [unknown]

theorem selected_action_receives_original_handle
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (tag : α) (code handle : UInt32) (initial : σ) (known : selection code = some tag) :
    direct selection run code handle initial = run tag ⟨handle⟩ initial := by
  unfold direct
  rw [known]

#print axioms immediate_match_preserves_dispatch
#print axioms unknown_action_leaves_state
#print axioms selected_action_receives_original_handle

-- A successful arm either stores a literal or copies the fresh event
-- handle. A store can include an observable write, a throw or both.
inductive Write where
  | literal (field : Nat) (value : UInt32)
  | handle (field : Nat)

def applyWrite (store : Nat → UInt32 → σ → σ) (write : Write) (event : Event) (s : σ) : σ :=
  match write with
  | .literal field value => store field value s
  | .handle field => store field event.raw s

def lookup : List (UInt32 × Write) → UInt32 → Option Write
  | [], _ => none
  | (tag, action) :: rest, code => if code = tag then some action else lookup rest code

def chain (store : Nat → UInt32 → σ → σ) (code raw : UInt32) (s : σ) :
    List (UInt32 × Write) → σ
  | [] => s
  | (tag, action) :: rest =>
    if code = tag then
      match action with
      | .literal field value => store field value s
      | .handle field => store field raw s
    else chain store code raw s rest

theorem scalar_write_dispatch (cases : List (UInt32 × Write))
    (store : Nat → UInt32 → σ → σ) (code raw : UInt32) (s : σ) :
    source (lookup cases) (applyWrite store) code raw s = chain store code raw s cases := by
  induction cases with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨tag, action⟩ := pair
    by_cases h : code = tag
    · cases action <;> simp [source, decode, lookup, chain, applyWrite, h]
    · simpa only [source, decode, lookup, chain, ite_eq_right h] using ih

#print axioms scalar_write_dispatch

-- The functional match and the original writable sites can enumerate
-- tags in different orders. Uniqueness rules out shadowed writes.
private theorem lookup_iff (rows : List (UInt32 × Write)) (code : UInt32) (action : Write)
    (distinct : (rows.map Prod.fst).Nodup) :
    lookup rows code = some action ↔ (code, action) ∈ rows := by
  induction rows with
  | nil => simp [lookup]
  | cons pair rest ih =>
    obtain ⟨tag, item⟩ := pair
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases eq : code = tag
    · subst tag
      have absent : (code, action) ∉ rest := fun m => distinct.1 (List.mem_map.mpr ⟨_, m, rfl⟩)
      simp [lookup, absent, eq_comm]
    · simp [lookup, eq, ih distinct.2]

theorem reconciled_scalar_dispatch (functional writable : List (UInt32 × Write))
    (left : (functional.map Prod.fst).Nodup) (right : (writable.map Prod.fst).Nodup)
    (same : ∀ tag action, (tag, action) ∈ functional ↔ (tag, action) ∈ writable)
    (store : Nat → UInt32 → σ → σ) (code raw : UInt32) (s : σ) :
    source (lookup functional) (applyWrite store) code raw s =
      chain store code raw s writable := by
  have agree : lookup functional = lookup writable := by
    funext k
    have h : ∀ a, lookup functional k = some a ↔ lookup writable k = some a := by
      intro a
      rw [lookup_iff _ _ _ left, lookup_iff _ _ _ right, same]
    cases l : lookup functional k with
    | some a => exact ((h a).mp l).symm
    | none =>
      cases r : lookup writable k with
      | none => rfl
      | some a => exact absurd ((h a).mpr r) (by simp [l])
  rw [agree, scalar_write_dispatch]

#print axioms reconciled_scalar_dispatch

end CoreDispatchPrefix
