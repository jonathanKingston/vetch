import JsCoreScalar

/-!
# Loop fuel in scalar trees

`evalT` runs every loop for at most `ctx.fuel` rounds and reports `stuck` when
the fuel runs out. More fuel never changes an outcome that is not `stuck`, so a
proof can pick enough fuel for each loop separately and then take the largest.
-/

namespace JsCore.Scalar

def Outcome.stuck? : Outcome → Bool
  | .stuck => true
  | .wrote _ _ _ o => o.stuck?
  | .cell _ _ o => o.stuck?
  | _ => false

theorem evalE_fuel (ps : Ctx) (g : Nat) (ls : List Value) (e : SExpr) :
    evalE { ps with fuel := g } ls e = evalE ps ls e := by
  induction e <;> simp_all [evalE, bytesOf, fieldOf, mapAfter, mapEntries, mapRef]

theorem evalAll_fuel (ps : Ctx) (g : Nat) (ls : List Value) :
    ∀ es, evalAll { ps with fuel := g } ls es = evalAll ps ls es
  | [] => rfl
  | e :: es => by simp [evalAll, evalE_fuel, evalAll_fuel ps g ls es]

theorem evalFieldsE_fuel (ps : Ctx) (g : Nat) (ls : List Value) :
    ∀ fs, evalFieldsE { ps with fuel := g } ls fs = evalFieldsE ps ls fs
  | [] => rfl
  | (k, e) :: fs => by simp [evalFieldsE, evalE_fuel, evalFieldsE_fuel ps g ls fs]

mutual
theorem evalRE_fuel (ps : Ctx) (g : Nat) (ls : List Value) :
    ∀ e, evalRE { ps with fuel := g } ls e = evalRE ps ls e
  | .val e => by simp only [evalRE, evalE_fuel]
  | .obj fs => by simp only [evalRE, evalRF_fuel ps g ls fs]
theorem evalRF_fuel (ps : Ctx) (g : Nat) (ls : List Value) :
    ∀ fs, evalRF { ps with fuel := g } ls fs = evalRF ps ls fs
  | .nil => rfl
  | .cons k e rest => by simp only [evalRF, evalRE_fuel ps g ls e, evalRF_fuel ps g ls rest]
end

/-- `iterate` with more rounds and steps that agree wherever the old ones are not stuck. -/
theorem iterate_mono {s s' a a' : List Value → Outcome}
    (hs : ∀ vs, (s vs).stuck? = false → s' vs = s vs)
    (ha : ∀ vs, (a vs).stuck? = false → a' vs = a vs) :
    ∀ n m vs, n ≤ m → (iterate s a n vs).stuck? = false → iterate s' a' m vs = iterate s a n vs
  | 0, _, _, _, h => by simp [iterate, Outcome.stuck?] at h
  | n + 1, m, vs, le, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [iterate] at h ⊢
    cases hv : s vs with
    | stuck => simp [hv, Outcome.stuck?] at h
    | ok _ => simp [hv, Outcome.stuck?] at h
    | record _ => simp [hv, Outcome.stuck?] at h
    | obj _ => simp [hv, Outcome.stuck?] at h
    | wrote _ _ _ _ => simp [hv, Outcome.stuck?] at h
    | dense _ => simp [hv, Outcome.stuck?] at h
    | cell _ _ _ => simp [hv, Outcome.stuck?] at h
    | panic => rw [hs vs (by simp [hv, Outcome.stuck?]), hv]
    | next vs' =>
      rw [hs vs (by simp [hv, Outcome.stuck?]), hv]
      rw [hv] at h
      exact iterate_mono hs ha n m vs' (by omega) h
    | exit vs' =>
      rw [hs vs (by simp [hv, Outcome.stuck?]), hv]
      rw [hv] at h
      exact ha vs' h

/-- More fuel keeps every outcome that is not `stuck`. -/
theorem evalT_fuel (ps : Ctx) (g : Nat) (le : ps.fuel ≤ g) :
    ∀ (t : Tree) (ls : List Value), (evalT ps ls t).stuck? = false →
      evalT { ps with fuel := g } ls t = evalT ps ls t := by
  intro t
  induction t with
  | ret e => intro ls _; simp only [evalT, evalE_fuel]
  | arith op a b => intro ls _; simp only [evalT, evalE_fuel]
  | branch c y n ihy ihn =>
    intro ls h
    simp only [evalT, evalE_fuel] at h ⊢
    split at h
    · exact ihy ls h
    · exact ihn ls h
    · simp [Outcome.stuck?] at h
  | bind op a b body ih =>
    intro ls h
    simp only [evalT, evalE_fuel] at h ⊢
    split at h
    · exact ih _ h
    · rfl
    · simp [Outcome.stuck?] at h
  | panic => intro ls _; rfl
  | loop init body after ihb iha =>
    intro ls h
    simp only [evalT, evalAll_fuel] at h ⊢
    split at h
    · next vs _ =>
      exact iterate_mono (fun vs h => ihb _ h) (fun vs h => iha _ h) _ _ vs le h
    · simp [Outcome.stuck?] at h
  | next es => intro ls _; simp only [evalT, evalAll_fuel]
  | exit es => intro ls _; simp only [evalT, evalAll_fuel]
  | record fs => intro ls _; simp only [evalT, evalFieldsE_fuel]
  | obj fs => intro ls _; simp only [evalT, evalRF_fuel]
  | wrote s i w body ih =>
    intro ls h
    have hm : mapAfter { ps with fuel := g } ls s i w = mapAfter ps ls s i w := by
      simp [mapAfter, mapEntries, mapRef]
    simp only [evalT, hm] at h ⊢
    split at h
    · simp only [Outcome.stuck?] at h; rw [ih ls h]
    · simp [Outcome.stuck?] at h
  | dense fs => intro ls _; simp only [evalT, evalFieldsE_fuel]
  | fill e n => intro ls _; simp only [evalT, evalE_fuel]
  | let_ e body ih =>
    intro ls h
    simp only [evalT, evalE_fuel] at h ⊢
    split at h
    · exact ih _ h
    · simp [Outcome.stuck?] at h
  | cell i e body ih =>
    intro ls h
    simp only [evalT, evalE_fuel] at h ⊢
    split at h
    · simp only [Outcome.stuck?] at h; rw [ih ls h]
    · simp [Outcome.stuck?] at h

end JsCore.Scalar
