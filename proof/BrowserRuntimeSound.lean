import BrowserRuntime

/-!
What `stop` guarantees, proved over the runtime model in `BrowserRuntime.lean`.

`Inv` says the runtime's own lists cover the host: every listener on a host
target has an entry in `scope.listeners` that `dispose` removes, and every
pending host timer and fetch has its key in `scope.timers`. Every runtime
operation keeps it. So `dispose` leaves the host with no listener, timer or
pending fetch from the app (`dispose_run`), `stop` and a failed `start` end in
that state (`stop_step_clean`, `startFailed_clean`), and from then on no host
step, including a fetch settling, runs a callback or logs anything
(`clean_step`, `quiet_after_stop`).
-/

namespace BrowserRuntime

def Result.st : EStateM.Result Err St α → St
  | .ok _ s => s
  | .error _ s => s

/-- `m` keeps `P` whether it returns or throws. -/
@[irreducible] def Pres (P : St → Prop) (m : M α) : Prop := ∀ s, P s → P (Result.st (m s))

theorem Pres.def {P : St → Prop} {m : M α} : Pres P m ↔ ∀ s, P s → P (Result.st (m s)) := by
  unfold Pres; rfl

section Combinators
variable {P : St → Prop}

theorem pres_bind {x : M α} {f : α → M β} (hx : Pres P x) (hf : ∀ a, Pres P (f a)) :
    Pres P (x >>= f) := by
  rw [Pres.def] at *
  intro s hs
  have h1 := hx s hs
  show P (Result.st (EStateM.bind x f s))
  unfold EStateM.bind
  cases h : x s with
  | ok a s' => rw [h] at h1; exact (Pres.def.mp (hf a)) s' h1
  | error e s' => rw [h] at h1; exact h1

theorem pres_seq {x : M Unit} {y : M β} (hx : Pres P x) (hy : Pres P y) : Pres P (x *> y) :=
  pres_bind hx fun _ => hy

theorem pres_pure (a : α) : Pres P (pure a : M α) := Pres.def.mpr fun _ hs => hs

theorem pres_throw (e : Err) : Pres P (throw e : M α) := Pres.def.mpr fun _ hs => hs

theorem pres_get : Pres P (get : M St) := Pres.def.mpr fun _ hs => hs

theorem pres_modify (f : St → St) (h : ∀ s, P s → P (f s)) : Pres P (modify f : M Unit) :=
  Pres.def.mpr fun s hs => h s hs

theorem pres_modifyGet (f : St → α × St) (h : ∀ s, P s → P (f s).2) :
    Pres P (modifyGet f : M α) := Pres.def.mpr fun s hs => h s hs

theorem pres_map {x : M α} (f : α → β) (hx : Pres P x) : Pres P (f <$> x) := by
  rw [Pres.def] at *
  intro s hs
  have h1 := hx s hs
  show P (Result.st (EStateM.map f x s))
  unfold EStateM.map
  cases h : x s with
  | ok a s' => rw [h] at h1; exact h1
  | error e s' => rw [h] at h1; exact h1

theorem pres_ite {c : Prop} [Decidable c] {x y : M α} (hx : Pres P x) (hy : Pres P y) :
    Pres P (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem pres_tryCatch {x : M α} {h : Err → M α} (hx : Pres P x) (hh : ∀ e, Pres P (h e)) :
    Pres P (tryCatch x h) := by
  rw [Pres.def] at *
  intro s hs
  have h1 := hx s hs
  show P (Result.st (EStateM.tryCatch x h s))
  unfold EStateM.tryCatch
  cases hr : x s with
  | ok a s' => rw [hr] at h1; exact h1
  | error e s' =>
    rw [hr] at h1
    simp only [EStateM.Backtrackable.restore, EStateM.dummyRestore]
    exact Pres.def.mp (hh e) s' h1

theorem pres_forM {l : List β} {f : β → M Unit} (hf : ∀ b, Pres P (f b)) :
    Pres P (l.forM f) := by
  induction l with
  | nil => exact pres_pure ()
  | cons b rest ih => exact pres_bind (hf b) fun _ => ih

theorem pres_tryFinally' {x : M α} {c : M Unit} (hx : Pres P x) (hc : Pres P c) :
    Pres P (tryFinally' x c) :=
  pres_tryCatch (pres_bind hx fun _ => pres_bind hc fun _ => pres_pure _)
    fun _ => pres_bind hc fun _ => pres_throw _

end Combinators

/-! ## The invariant -/

def Inv (s : St) : Prop :=
  (∀ r ∈ s.dom, ∃ e ∈ s.listeners, e.matches r = true) ∧
  (∀ p ∈ s.hostTimers, (p.raf, p.handle) ∈ s.timers) ∧
  (∀ f ∈ s.hostFetches, f.id ∈ s.fetchKeys)

/-- A step that changes none of the six lists keeps `Inv`. -/
theorem inv_of_lists {s s' : St} (h : Inv s) (hd : s'.dom = s.dom) (hl : s'.listeners = s.listeners)
    (ht : s'.timers = s.timers) (hh : s'.hostTimers = s.hostTimers)
    (hf : s'.hostFetches = s.hostFetches) (hk : s'.fetchKeys = s.fetchKeys) : Inv s' := by
  unfold Inv at *
  rw [hd, hl, ht, hh, hf, hk]
  exact h

/-- Closes the goal for a `modify` that keeps the lists (for `Inv`) or
    `stopped` (for `Live`). -/
macro "lists" : tactic =>
  `(tactic| (intro s hs; first
    | exact inv_of_lists hs rfl rfl rfl rfl rfl rfl
    | exact hs
    | (split <;> exact hs)
    | (simp only []; split <;> exact hs)))

/-- One step of taking a `Pres` goal apart. Rules declared later are tried
    first, so a proved lemma about a definition wins over unfolding it. -/
syntax "pres_step" : tactic
macro_rules | `(tactic| pres_step) => `(tactic| split)
macro_rules | `(tactic| pres_step) => `(tactic| intro _)
macro_rules | `(tactic| pres_step) => `(tactic| apply pres_forM)
macro_rules | `(tactic| pres_step) => `(tactic| apply pres_tryFinally')
macro_rules | `(tactic| pres_step) => `(tactic| apply pres_tryCatch)
macro_rules | `(tactic| pres_step) => `(tactic| apply pres_ite)
macro_rules | `(tactic| pres_step) => `(tactic| apply pres_bind)
macro_rules | `(tactic| pres_step) => `(tactic| (apply pres_map))
macro_rules | `(tactic| pres_step) => `(tactic| (apply pres_modifyGet; lists))
macro_rules | `(tactic| pres_step) => `(tactic| (apply pres_modify; lists))
macro_rules | `(tactic| pres_step) => `(tactic| exact pres_get)
macro_rules | `(tactic| pres_step) => `(tactic| exact pres_throw _)
macro_rules | `(tactic| pres_step) => `(tactic| exact pres_pure _)

macro "pres" : tactic => `(tactic| repeat pres_step)

theorem emit_pres (o : Out) : Pres Inv (emit o) := by unfold emit; pres

theorem put_pres (o : Obj) : Pres Inv (put o) := by unfold put; pres

theorem getHandle_pres (id : Nat) (k : Kind) : Pres Inv (getHandle id k) := by unfold getHandle; pres

theorem hostFunction_pres (k : Key) : Pres Inv (hostFunction k) := by unfold hostFunction; pres

theorem callback_pres (id : Nat) (kinds : List CbKind) : Pres Inv (callback id kinds) := by
  unfold callback; pres

theorem eventTarget_pres (id : Nat) : Pres Inv (eventTarget id) := by
  unfold eventTarget; pres

theorem spend_pres : Pres Inv spend := by unfold spend; pres

theorem freshEvent_pres : Pres Inv freshEvent := by unfold freshEvent; pres

theorem dispatchQueued_pres (r : Run) : Pres Inv (dispatchQueued r) := by
  unfold dispatchQueued
  apply pres_modify
  intro s hs
  split
  · exact hs
  · exact inv_of_lists hs rfl rfl rfl rfl rfl rfl

/-! ### The four operations that change the lists -/

theorem addListener_pres (t : Obj) (type : String) (n : Nat) (cap : Bool) :
    Pres Inv (addListener t type n cap) := by
  unfold addListener
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  simp only []
  split
  · refine ⟨fun r hr => ?_, ht, hf⟩
    obtain ⟨e, he, hm⟩ := hl r hr
    exact ⟨e, List.mem_append_left _ he, hm⟩
  · refine ⟨fun r hr => ?_, ht, hf⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨e, he, hm⟩ := hl r hr
      exact ⟨e, List.mem_append_left _ he, hm⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [Entry.matches]⟩

theorem removeListener_pres (t : Obj) (type : String) (n : Nat) (cap : Bool) :
    Pres Inv (removeListener t type n cap) := by
  unfold removeListener
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  refine ⟨fun r hr => ?_, ht, hf⟩
  simp only [List.mem_filter, Bool.not_eq_true'] at hr
  obtain ⟨e, he, hm⟩ := hl r hr.1
  refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, hm⟩
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  rw [hm] at hr
  exact Bool.false_ne_true hr.2.symm

theorem addTimer_pres (raf : Bool) (n : Nat) : Pres Inv (addTimer raf n) := by
  unfold addTimer
  apply pres_modifyGet
  intro s ⟨hl, ht, hf⟩
  refine ⟨hl, fun p hp => ?_, hf⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append_left _ (ht p hp)
  · simp only [List.mem_singleton] at hp
    subst hp
    exact List.mem_append_right _ (List.mem_singleton_self _)

theorem clearTimer_pres (raf : Bool) (h : Nat) : Pres Inv (clearTimer raf h) := by
  unfold clearTimer
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  refine ⟨hl, fun p hp => ?_, hf⟩
  simp only [List.mem_filter] at hp
  refine List.mem_filter.mpr ⟨ht p hp.1, ?_⟩
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hp
  simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
  intro h1 h2
  rcases hp.2 with h3 | h3 <;> contradiction

theorem hostRemove_pres (t : Obj) (type : String) (n : Nat) (cap : Bool) :
    Pres Inv (hostRemove t type n cap) := by
  unfold hostRemove
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  exact ⟨fun r hr => hl r (List.mem_filter.mp hr).1, ht, hf⟩

theorem hostClear_pres (raf : Bool) (h : Nat) : Pres Inv (hostClear raf h) := by
  unfold hostClear
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  exact ⟨hl, fun p hp => ht p (List.mem_filter.mp hp).1, hf⟩

theorem addFetch_pres (n : Nat) : Pres Inv (addFetch n) := by
  unfold addFetch
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  refine ⟨hl, ht, fun f hf' => ?_⟩
  rcases List.mem_append.mp hf' with hf' | hf'
  · exact List.mem_append_left _ (hf f hf')
  · simp only [List.mem_singleton] at hf'
    subst hf'
    exact List.mem_append_right _ (List.mem_singleton_self _)

theorem hostAbort_pres (id : Nat) : Pres Inv (hostAbort id) := by
  unfold hostAbort
  apply pres_modify
  intro s ⟨hl, ht, hf⟩
  exact ⟨hl, ht, fun f hf' => hf f (List.mem_filter.mp hf').1⟩

theorem settleFetch_pres (id : Nat) : Pres Inv (settleFetch id) := by
  unfold settleFetch
  apply pres_modifyGet
  intro s ⟨hl, ht, hf⟩
  refine ⟨hl, ht, fun f hf' => ?_⟩
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hf' ⊢
  exact ⟨hf f hf'.1, hf'.2⟩

/-! ### Everything else keeps `Inv` -/

macro_rules | `(tactic| pres_step) => `(tactic| exact addFetch_pres _)
macro_rules | `(tactic| pres_step) => `(tactic| exact hostAbort_pres _)
macro_rules | `(tactic| pres_step) => `(tactic| exact settleFetch_pres _)

macro_rules | `(tactic| pres_step) => `(tactic| exact addListener_pres _ _ _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact removeListener_pres _ _ _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact addTimer_pres _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact clearTimer_pres _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact hostRemove_pres _ _ _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact hostClear_pres _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact dispatchQueued_pres _)

theorem fireQueued_pres (t : Obj) (type : String) : Pres Inv (fireQueued t type) := by
  unfold fireQueued; pres

theorem execAct_pres (a : Act) : Pres Inv (execAct a) := by
  cases a <;> simp only [execAct, create, focus, listen] <;> pres

theorem execScript_pres (acts : List Act) : Pres Inv (execScript acts) :=
  pres_forM execAct_pres

theorem scopeCall_pres {P : St → Prop} (event : Option Obj) (body : Option Nat → M Unit)
    (hput : ∀ o, Pres P (put o))
    (hframe : ∀ (f : Option Frame) s, P s → P { s with frame := f })
    (hb : ∀ h, Pres P (body h)) : Pres P (scopeCall event body) := by
  unfold scopeCall
  refine pres_bind pres_get fun s => pres_bind (pres_modify _ fun t ht => hframe _ t ht) fun _ => ?_
  refine pres_tryFinally' ?_ (pres_modify _ fun t ht => hframe _ t ht)
  cases event with
  | some o => exact pres_bind (pres_map _ (hput o)) hb
  | none => exact pres_bind (pres_pure _) hb

theorem inv_frame (f : Option Frame) (s : St) (h : Inv s) : Inv { s with frame := f } :=
  inv_of_lists h rfl rfl rfl rfl rfl rfl

theorem runQueued_pres (app : App) (r : Run) : Pres Inv (runQueued app r) := by
  unfold runQueued
  refine scopeCall_pres _ _ put_pres inv_frame fun h => ?_
  refine pres_bind pres_get fun s => ?_
  split
  · exact pres_throw _
  · exact pres_bind spend_pres fun _ => pres_bind (emit_pres _) fun _ => execScript_pres _

theorem drainLoop_pres (app : App) (fuel : Nat) : Pres Inv (drainLoop app fuel) := by
  induction fuel with
  | zero => exact pres_pure _
  | succ fuel ih =>
    unfold drainLoop
    refine pres_bind pres_get fun s => ?_
    split
    · exact pres_pure _
    · exact pres_bind (pres_modify _ (by lists)) fun _ => pres_bind (runQueued_pres _ _) fun _ => ih

macro_rules | `(tactic| pres_step) => `(tactic| exact execScript_pres _)
macro_rules | `(tactic| pres_step) => `(tactic| exact runQueued_pres _ _)
macro_rules | `(tactic| pres_step) => `(tactic| exact drainLoop_pres _ _)

theorem drain_pres (app : App) : Pres Inv (drain app) := by
  unfold drain
  pres

macro_rules | `(tactic| pres_step) => `(tactic| exact drain_pres _)

theorem dispatch_pres (app : App) (r : Run) : Pres Inv (dispatch app r) := by unfold dispatch; pres

macro_rules | `(tactic| pres_step) => `(tactic| exact dispatch_pres _ _)

theorem hostEvent_pres (app : App) (t : Obj) (type : String) : Pres Inv (hostEvent app t type) := by
  unfold hostEvent report; pres

theorem hostTimer_pres (app : App) (i : Nat) : Pres Inv (hostTimer app i) := by
  unfold hostTimer report; pres

theorem hostSettle_pres (app : App) (i : Nat) (ok : Bool) : Pres Inv (hostSettle app i ok) := by
  unfold hostSettle report; pres

/-! ### Callbacks never change `stopped` -/

def Stays (b : Bool) (s : St) : Prop := s.stopped = b

theorem execAct_stays (b : Bool) (a : Act) : Pres (Stays b) (execAct a) := by
  cases a <;> simp only [execAct, create, focus, listen] <;> pres

theorem execScript_stays (b : Bool) (acts : List Act) : Pres (Stays b) (execScript acts) :=
  pres_forM (execAct_stays b)

theorem scopeCall_stays (b : Bool) (event : Option Obj) (body : Option Nat → M Unit)
    (hb : ∀ h, Pres (Stays b) (body h)) : Pres (Stays b) (scopeCall event body) :=
  scopeCall_pres _ _ (fun _ => by unfold put; pres) (fun _ _ h => h) hb

theorem runQueued_stays (b : Bool) (app : App) (r : Run) : Pres (Stays b) (runQueued app r) := by
  unfold runQueued
  refine scopeCall_stays b _ _ fun h => ?_
  refine pres_bind pres_get fun s => ?_
  split
  · exact pres_throw _
  · exact pres_bind (by unfold spend; pres) fun _ => pres_bind (by unfold emit; pres) fun _ =>
      execScript_stays b _

theorem drainLoop_stays (b : Bool) (app : App) (fuel : Nat) : Pres (Stays b) (drainLoop app fuel) := by
  induction fuel with
  | zero => exact pres_pure _
  | succ fuel ih =>
    unfold drainLoop
    refine pres_bind pres_get fun s => ?_
    split
    · exact pres_pure _
    · exact pres_bind (pres_modify _ fun _ h => h) fun _ =>
        pres_bind (runQueued_stays b _ _) fun _ => ih

macro_rules | `(tactic| pres_step) => `(tactic| exact drainLoop_stays _ _ _)

theorem dispatch_stays (b : Bool) (app : App) (r : Run) : Pres (Stays b) (dispatch app r) := by
  unfold dispatch drain; pres

macro_rules | `(tactic| pres_step) => `(tactic| exact dispatch_stays _ _ _)

theorem hostEvent_stays (b : Bool) (app : App) (t : Obj) (type : String) :
    Pres (Stays b) (hostEvent app t type) := by
  unfold hostEvent report; pres

theorem hostTimer_stays (b : Bool) (app : App) (i : Nat) : Pres (Stays b) (hostTimer app i) := by
  unfold hostTimer report; pres

theorem hostSettle_stays (b : Bool) (app : App) (i : Nat) (ok : Bool) :
    Pres (Stays b) (hostSettle app i ok) := by
  unfold hostSettle report; pres

/-! ### `dispose` -/

theorem forM_hostRemove (L : List Entry) : ∀ s : St, (∀ r ∈ s.dom, ∃ e ∈ L, e.matches r = true) →
    ∃ s', (L.forM fun e => hostRemove e.target e.type e.native e.capture) s = .ok () s' ∧
      s'.dom = [] ∧ s'.listeners = s.listeners ∧ s'.timers = s.timers ∧
      s'.hostTimers = s.hostTimers ∧ s'.hostFetches = s.hostFetches ∧ s'.fetchKeys = s.fetchKeys ∧
      s'.stopped = s.stopped ∧ s'.log = s.log := by
  induction L with
  | nil =>
    intro s h
    refine ⟨s, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hd : s.dom with
    | nil => rfl
    | cons r _ =>
      obtain ⟨e, he, _⟩ := h r (by rw [hd]; exact List.mem_cons_self ..)
      cases he
  | cons e l ih =>
    intro s h
    obtain ⟨s', h1, h2⟩ := ih { s with dom := s.dom.filter fun r => !e.matches r } (by
      intro r hr
      simp only [List.mem_filter, Bool.not_eq_true'] at hr
      obtain ⟨e', he', hm⟩ := h r hr.1
      rcases List.mem_cons.mp he' with rfl | he'
      · simp [hm] at hr
      · exact ⟨e', he', hm⟩)
    exact ⟨s', h1, h2⟩

theorem forM_hostClear (L : List (Bool × Nat)) : ∀ s : St,
    (∀ p ∈ s.hostTimers, (p.raf, p.handle) ∈ L) →
    ∃ s', (L.forM fun k => hostClear k.1 k.2) s = .ok () s' ∧
      s'.hostTimers = [] ∧ s'.dom = s.dom ∧ s'.listeners = s.listeners ∧ s'.timers = s.timers ∧
      s'.hostFetches = s.hostFetches ∧ s'.fetchKeys = s.fetchKeys ∧
      s'.stopped = s.stopped ∧ s'.log = s.log := by
  induction L with
  | nil =>
    intro s h
    refine ⟨s, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hd : s.hostTimers with
    | nil => rfl
    | cons p _ =>
      have := h p (by rw [hd]; exact List.mem_cons_self ..)
      cases this
  | cons k l ih =>
    intro s h
    obtain ⟨s', h1, h2⟩ := ih
      { s with hostTimers := s.hostTimers.filter fun p => !(p.raf == k.1 && p.handle == k.2) } (by
      intro p hp
      simp only [List.mem_filter, Bool.not_eq_true'] at hp
      rcases List.mem_cons.mp (h p hp.1) with hk | hk
      · subst hk; simp at hp
      · exact hk)
    exact ⟨s', h1, h2⟩

theorem forM_hostAbort (L : List Nat) : ∀ s : St, (∀ f ∈ s.hostFetches, f.id ∈ L) →
    ∃ s', (L.forM hostAbort) s = .ok () s' ∧
      s'.hostFetches = [] ∧ s'.dom = s.dom ∧ s'.listeners = s.listeners ∧ s'.timers = s.timers ∧
      s'.hostTimers = s.hostTimers ∧ s'.fetchKeys = s.fetchKeys ∧
      s'.stopped = s.stopped ∧ s'.log = s.log := by
  induction L with
  | nil =>
    intro s h
    refine ⟨s, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hd : s.hostFetches with
    | nil => rfl
    | cons f _ =>
      have := h f (by rw [hd]; exact List.mem_cons_self ..)
      cases this
  | cons k l ih =>
    intro s h
    obtain ⟨s', h1, h2⟩ := ih { s with hostFetches := s.hostFetches.filter (·.id != k) } (by
      intro f hf
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hf
      rcases List.mem_cons.mp (h f hf.1) with hk | hk
      · exact absurd hk hf.2
      · exact hk)
    exact ⟨s', h1, h2⟩

theorem dispose_run (s : St) (h : Inv s) :
    ∃ s', dispose s = .ok () s' ∧ s'.dom = [] ∧ s'.hostTimers = [] ∧ s'.hostFetches = [] ∧
      s'.listeners = [] ∧ s'.timers = [] ∧ s'.fetchKeys = [] ∧ s'.stopped = s.stopped ∧
      s'.log = s.log := by
  obtain ⟨hl, ht, hf⟩ := h
  obtain ⟨s1, h1, d1, l1, t1, ht1, f1, k1, st1, lg1⟩ := forM_hostRemove s.listeners s hl
  obtain ⟨s3, h3, ht3, d3, l3, t3, f3, k3, st3, lg3⟩ := forM_hostClear s1.timers { s1 with listeners := [] }
    (by intro p hp; rw [t1]; exact ht p (ht1 ▸ hp))
  obtain ⟨s5, h5, f5, d5, l5, t5, ht5, k5, st5, lg5⟩ := forM_hostAbort s3.fetchKeys { s3 with timers := [] }
    (by intro f hf'; rw [k3, k1]; exact hf f (by rw [← f1, ← f3]; exact hf'))
  refine ⟨{ s5 with fetchKeys := [] }, ?_, by simp [d5, d3, d1], by simp [ht5, ht3], f5,
    by simp [l5, l3], t5, rfl, by simp [st5, st3, st1], by simp [lg5, lg3, lg1]⟩
  unfold dispose
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rw [h1]
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  rw [h3]
  simp only []
  rw [h5]

/-! ## What `stop` guarantees -/

/-- Stopped, with no listener, timer or fetch from the app on the host. -/
def Clean (s : St) : Prop := s.stopped = true ∧ s.dom = [] ∧ s.hostTimers = [] ∧ s.hostFetches = []

/-- `Inv`, and a stopped app has left the host clean. -/
def Good (s : St) : Prop :=
  Inv s ∧ (s.stopped = true → s.dom = [] ∧ s.hostTimers = [] ∧ s.hostFetches = [])

theorem Clean.inv {s : St} (h : Clean s) : Inv s := by
  refine ⟨fun r hr => ?_, fun p hp => ?_, fun f hf => ?_⟩
  · rw [h.2.1] at hr; cases hr
  · rw [h.2.2.1] at hp; cases hp
  · rw [h.2.2.2] at hf; cases hf

theorem Clean.good {s : St} (h : Clean s) : Good s := ⟨h.inv, fun _ => h.2⟩

theorem good_of_live {s : St} (hi : Inv s) (hl : Stays false s) : Good s :=
  ⟨hi, fun h => by unfold Stays at hl; rw [hl] at h; cases h⟩

theorem pres_and {P Q : St → Prop} {m : M α} (hp : Pres P m) (hq : Pres Q m) :
    Pres (fun s => P s ∧ Q s) m :=
  Pres.def.mpr fun s h => ⟨Pres.def.mp hp s h.1, Pres.def.mp hq s h.2⟩

/-- Once clean, a host step changes nothing that matters: it runs no
    callback, logs nothing and leaves the host clean. -/
theorem clean_step (app : App) (st : Step) (s : St) (h : Clean s) :
    ∃ s', step app st s = .ok () s' ∧ Clean s' ∧ s'.log = s.log := by
  obtain ⟨hs, hd, ht, hf⟩ := h
  cases st with
  | event target type =>
    refine ⟨{ s with nextObj := s.nextObj + 1 }, ?_, ⟨hs, hd, ht, hf⟩, rfl⟩
    cases target <;>
    simp [step, hostEvent, freshEvent, targetRegs, hd, bind, EStateM.bind, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure]
  | timer i =>
    refine ⟨s, ?_, ⟨hs, hd, ht, hf⟩, rfl⟩
    simp [step, hostTimer, ht, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure]
  | settle i ok =>
    refine ⟨s, ?_, ⟨hs, hd, ht, hf⟩, rfl⟩
    simp [step, hostSettle, hf, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure]
  | stop =>
    refine ⟨s, ?_, ⟨hs, hd, ht, hf⟩, rfl⟩
    simp [step, report, stop, hs, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, EStateM.tryCatch]

theorem tryCatch_st {P : St → Prop} (m : M α) (h : Err → M α) (s : St)
    (hm : P (Result.st (m s))) (hh : ∀ e, Pres P (h e)) : P (Result.st (tryCatch m h s)) := by
  show P (Result.st (EStateM.tryCatch m h s))
  unfold EStateM.tryCatch
  cases hr : m s with
  | ok a s' => rw [hr] at hm; exact hm
  | error e s' =>
    rw [hr] at hm
    simp only [EStateM.Backtrackable.restore, EStateM.dummyRestore]
    exact Pres.def.mp (hh e) s' hm

theorem tryFinally'_st (x : M α) (c : M Unit) (s : St)
    (hc : ∃ t', c (Result.st (x s)) = .ok () t') :
    Result.st (tryFinally' x c s) = Result.st (c (Result.st (x s))) := by
  show Result.st (EStateM.tryCatch _ _ s) = _
  unfold EStateM.tryCatch
  simp only [bind, EStateM.bind]
  obtain ⟨t', ht⟩ := hc
  cases hr : x s with
  | ok a s' =>
    rw [hr] at ht
    simp only [Result.st] at ht
    simp [ht, Result.st, pure, EStateM.pure]
  | error e s' =>
    rw [hr] at ht
    simp only [Result.st] at ht
    simp [ht, Result.st, EStateM.Backtrackable.restore, EStateM.dummyRestore, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw]

theorem dispose_total (t : St) (h : Inv t) : ∃ t', dispose t = .ok () t' := by
  obtain ⟨t', h1, _⟩ := dispose_run t h
  exact ⟨t', h1⟩

macro_rules | `(tactic| pres_step) => `(tactic| exact execScript_pres _)
macro_rules | `(tactic| pres_step) => `(tactic| exact execScript_stays _ _)

/-- `stop` on a running app leaves the host clean, even if `unmount` panics. -/
theorem stop_clean (app : App) (s : St) (h : Inv s) (hs : s.stopped = false) :
    Clean (Result.st (stop app s)) := by
  let x := scopeCall none fun _ => do emit .unmount; execScript app.unmount
  let s1 : St := { s with stopped := true }
  have hx : Inv (Result.st (x s1)) ∧ Stays true (Result.st (x s1)) :=
    Pres.def.mp (pres_and (scopeCall_pres _ _ put_pres inv_frame fun _ => by pres)
      (scopeCall_stays true _ _ fun _ => by pres)) s1 ⟨inv_of_lists h rfl rfl rfl rfl rfl rfl, rfl⟩
  obtain ⟨s', hd, d', t', f', _, _, _, st', _⟩ := dispose_run _ hx.1
  have : Result.st (stop app s) = Result.st (tryFinally' x dispose s1) := by
    simp [stop, hs, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, x, s1]
  rw [this, tryFinally'_st x dispose s1 ⟨s', hd⟩, hd]
  exact ⟨st'.trans hx.2, d', t', f'⟩

theorem bind_st {P : St → Prop} (x : M α) (f : α → M β) (s : St)
    (hx : P (Result.st (x s))) (hf : ∀ a, Pres P (f a)) : P (Result.st ((x >>= f) s)) := by
  show P (Result.st (EStateM.bind x f s))
  unfold EStateM.bind
  cases hr : x s with
  | ok a s' => rw [hr] at hx; exact Pres.def.mp (hf a) s' hx
  | error e s' => rw [hr] at hx; exact hx

theorem emit_good (o : Out) : Pres Good (emit o) := by unfold emit; pres

theorem emit_clean (o : Out) : Pres Clean (emit o) := by unfold emit; pres

theorem report_clean (m : M Unit) (s : St) (h : Clean (Result.st (m s))) :
    Clean (Result.st (report m s)) :=
  tryCatch_st m _ s h fun _ => emit_clean _

/-- `stop` as a host step: from any good state the host ends clean. -/
theorem stop_step_clean (app : App) (s : St) (h : Good s) : Clean (Result.st (step app .stop s)) := by
  show Clean (Result.st (report (stop app) s))
  apply report_clean
  cases hs : s.stopped with
  | false => exact stop_clean app s h.1 hs
  | true =>
    have : stop app s = .ok () s := by
      simp [stop, hs, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
        EStateM.pure]
    rw [this]
    exact ⟨hs, h.2 hs⟩

theorem step_good (app : App) (st : Step) (s : St) (h : Good s) : Good (Result.st (step app st s)) := by
  cases hs : s.stopped with
  | true =>
    obtain ⟨s', h1, h2, _⟩ := clean_step app st s ⟨hs, h.2 hs⟩
    rw [h1]
    exact h2.good
  | false =>
    cases st with
    | event target type =>
      have key : ∀ t, Good (Result.st (hostEvent app t type s)) := fun t =>
        let h' := Pres.def.mp (pres_and (hostEvent_pres app t type) (hostEvent_stays false app t type))
          s ⟨h.1, hs⟩
        good_of_live h'.1 h'.2
      cases target with
      | zero => exact key _
      | succ n => exact key _
    | timer i =>
      have h' := Pres.def.mp (pres_and (hostTimer_pres app i) (hostTimer_stays false app i)) s ⟨h.1, hs⟩
      exact good_of_live h'.1 h'.2
    | settle i ok =>
      have h' := Pres.def.mp (pres_and (hostSettle_pres app i ok) (hostSettle_stays false app i ok)) s
        ⟨h.1, hs⟩
      exact good_of_live h'.1 h'.2
    | stop => exact (stop_step_clean app s h).good

/-- A failed `start` sets `stopped` and disposes. -/
theorem startFailed_clean (e : Err) (t : St) (h : Inv t) :
    Clean (Result.st ((do modify fun s : St => { s with stopped := true }; dispose; throw e : M Unit) t)) := by
  obtain ⟨t', hd, d', ht', f', _, _, _, st', _⟩ :=
    dispose_run { t with stopped := true } (inv_of_lists h rfl rfl rfl rfl rfl rfl)
  have : (do modify fun s : St => { s with stopped := true }; dispose; throw e : M Unit) t = .error e t' := by
    simp [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, hd, throw,
      throwThe, MonadExceptOf.throw, EStateM.throw]
  rw [this]
  exact ⟨st', d', ht', f'⟩

theorem start_good (app : App) (s : St) (h : Inv s) (hs : s.stopped = false) :
    Good (Result.st (report (start app) s)) := by
  refine tryCatch_st _ _ s ?_ fun _ => emit_good _
  let body : M Unit := do
    scopeCall none fun _ => do emit .mount; execScript app.mount
    modify fun s => { s with busy := false }
    drain app
  have hb : Pres (fun s => Inv s ∧ Stays false s) body := pres_and (by pres) (by pres)
  show Good (Result.st (EStateM.tryCatch body _ s))
  unfold EStateM.tryCatch
  have h1 := Pres.def.mp hb s ⟨h, hs⟩
  cases hr : body s with
  | ok a s' => rw [hr] at h1; exact good_of_live h1.1 h1.2
  | error e s' =>
    rw [hr] at h1
    simp only [EStateM.Backtrackable.restore, EStateM.dummyRestore]
    exact (startFailed_clean e s' h1.1).good

theorem init_inv (budget : Nat) : Inv ({ budget } : St) :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem runCase_st (app : App) (steps : List Step) (budget : Nat) :
    runCase app steps budget = Result.st (runAll app steps { budget }) := by
  unfold runCase EStateM.run
  cases runAll app steps { budget } <;> rfl

/-- Every state the host sees is good: after `start` and any host steps. -/
theorem runAll_good (app : App) (steps : List Step) (budget : Nat) :
    Good (runCase app steps budget) := by
  rw [runCase_st]
  exact bind_st _ _ _ (start_good app _ (init_inv budget) rfl)
    fun _ => pres_forM fun st => Pres.def.mpr fun s hs => step_good app st s hs

theorem clean_steps (app : App) (post : List Step) (s1 : St) (hc : Clean s1) :
    ∃ s2, post.forM (step app) s1 = .ok () s2 ∧ Clean s2 ∧ s2.log = s1.log := by
  induction post generalizing s1 with
  | nil => exact ⟨s1, rfl, hc, rfl⟩
  | cons st rest ih =>
    obtain ⟨s', h1, h2, h3⟩ := clean_step app st s1 hc
    obtain ⟨s2, h4, h5, h6⟩ := ih s' h2
    refine ⟨s2, ?_, h5, h6.trans h3⟩
    show EStateM.bind _ _ s1 = _
    simp only [EStateM.bind, h1]
    exact h4

/-- After `stop`, whatever the host does, no callback runs, nothing is
    logged, and no listener or timer of the app is left on the host. -/
theorem quiet_after_stop (app : App) (s : St) (h : Good s) (post : List Step) :
    ∃ s2, post.forM (step app) (Result.st (step app .stop s)) = .ok () s2 ∧ Clean s2 ∧
      s2.log = (Result.st (step app .stop s)).log :=
  clean_steps app post _ (stop_step_clean app s h)

#print axioms runAll_good
#print axioms quiet_after_stop

end BrowserRuntime
