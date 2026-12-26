import AsyncProtocol

/-!
Two sequential one-shot receivers. The generated pure exports decide the
phase, wake and registration effects. A caller dispatching those effects with
normal callbacks owns both receivers from creation, even before first poll.
A completed frame records the two arguments of the separately checked value
export. Terminal events are inert in this model. The host declines repolls
of a terminal future. This proof does not model exceptions or scheduling.
-/

open Aeneas Aeneas.Std
set_option Aeneas.customDoElab false

namespace AsyncProtocol.Sequence

inductive Phase where
  | fresh | waiting1 | completed | cancelled | signalled1 | waiting2 | signalled2
  deriving DecidableEq

inductive Event where
  | poll | signal1 | cancel | signal2
  deriving DecidableEq

inductive Action where
  | poll | signal1 (x : U32) | cancel | signal2 (y : U32)

def Action.event : Action → Event
  | .poll => .poll
  | .signal1 _ => .signal1
  | .cancel => .cancel
  | .signal2 _ => .signal2

def Phase.code : Phase → U32
  | .fresh => 0#u32
  | .waiting1 => 1#u32
  | .completed => 2#u32
  | .cancelled => 3#u32
  | .signalled1 => 4#u32
  | .waiting2 => 5#u32
  | .signalled2 => 6#u32

def Event.code : Event → U32
  | .poll => 0#u32
  | .signal1 => 1#u32
  | .cancel => 2#u32
  | .signal2 => 3#u32

def Phase.closed : Phase → Bool
  | .completed | .cancelled => true
  | _ => false

def Phase.done : Phase → Bool
  | .completed => true
  | _ => false

def Phase.pastFirst : Phase → Bool
  | .fresh | .waiting1 | .signalled1 => false
  | _ => true

def Phase.suspended : Phase → Bool
  | .waiting1 | .signalled1 | .waiting2 | .signalled2 => true
  | _ => false

theorem code_injective : Function.Injective Phase.code := by
  intro a b
  cases a <;> cases b <;> decide +kernel

def next : Phase → Event → Phase
  | .completed, _ => .completed
  | .cancelled, _ => .cancelled
  | _, .cancel => .cancelled
  | .fresh, .poll => .waiting1
  | .waiting1, .signal1 => .signalled1
  | .signalled1, .poll => .waiting2
  | .waiting2, .signal2 => .signalled2
  | .signalled2, .poll => .completed
  | p, _ => p

def notify : Phase → Event → Bool
  | .waiting1, .signal1 | .waiting2, .signal2 => true
  | _, _ => false

def register : Phase → Event → Bool
  | .fresh, .poll | .waiting1, .poll | .signalled1, .poll | .waiting2, .poll => true
  | _, _ => false

structure Counts where
  frameDrops : Nat
  completions : Nat
  firstDrops : Nat
  secondDrops : Nat
  suspensionStarts : Nat
  suspensionDrops : Nat
  wakes : Nat

/-- The handoff ends one suspension and starts another during the same poll. -/
def Counts.advance (c : Counts) (p q : Phase) (wake : Bool) : Counts :=
  let close := !p.closed && q.closed
  let handoff := decide (p = .signalled1 ∧ q = .waiting2)
  ⟨c.frameDrops + close.toNat, c.completions + (!p.closed && q.done).toNat,
   c.firstDrops + (!p.pastFirst && (handoff || close)).toNat, c.secondDrops + close.toNat,
   c.suspensionStarts + ((!p.suspended && q.suspended) || handoff).toNat,
   c.suspensionDrops + ((p.suspended && close) || handoff).toNat, c.wakes + wake.toNat⟩

/-- One frame drop and both receiver drops on either terminal path, one
completion only on success. At most one live suspension, two starts in total. -/
def Counts.Valid (p : Phase) (c : Counts) : Prop :=
  c.frameDrops = p.closed.toNat ∧ c.completions = p.done.toNat ∧
  c.firstDrops = p.pastFirst.toNat ∧ c.secondDrops = p.closed.toNat ∧
  c.suspensionStarts = c.suspensionDrops + p.suspended.toNat ∧
  c.wakes ≤ c.suspensionStarts ∧ c.suspensionStarts ≤ 2 ∧
  match p with
  | .fresh => c.suspensionStarts = 0
  | .waiting1 => c.suspensionStarts = 1 ∧ c.wakes = 0
  | .signalled1 => c.suspensionStarts = 1 ∧ c.wakes = 1
  | .waiting2 => c.suspensionStarts = 2 ∧ c.wakes = 1
  | .signalled2 | .completed => c.suspensionStarts = 2 ∧ c.wakes = 2
  | .cancelled => True

theorem counts_preserved (p : Phase) (e : Event) (c : Counts) (h : Counts.Valid p c) :
    Counts.Valid (next p e) (c.advance p (next p e) (notify p e)) := by
  cases p <;> cases e <;>
    simp [Counts.Valid, Counts.advance, next, notify, Phase.closed, Phase.done,
      Phase.pastFirst, Phase.suspended] at h ⊢ <;> omega

/-- Registration identities are successive ordinals as in AsyncProtocol.Slot.
While waiting for the second signal the first delivered identity is strictly
older than the new active one. -/
def OwnsWaker (p : Phase) (s : Slot) : Prop :=
  match p with
  | .fresh => s.registrations = 0 ∧ s.releases = 0 ∧ s.active = 0 ∧ s.delivered = 0
  | .waiting1 => s.active = s.registrations ∧ s.registrations = s.releases + 1 ∧
      s.delivered = 0
  | .signalled1 => s.active = 0 ∧ s.registrations = s.releases ∧
      s.delivered = s.registrations ∧ 0 < s.delivered
  | .waiting2 => s.active = s.registrations ∧ s.registrations = s.releases + 1 ∧
      0 < s.delivered ∧ s.delivered < s.registrations
  | .signalled2 | .completed => s.active = 0 ∧ s.registrations = s.releases ∧
      s.delivered = s.registrations ∧ 1 < s.delivered
  | .cancelled => s.active = 0 ∧ s.registrations = s.releases ∧ s.delivered ≤ s.registrations

theorem waker_preserved (p : Phase) (e : Event) (s : Slot) (h : OwnsWaker p s) :
    OwnsWaker (next p e) (s.advance (register p e) (notify p e)
      (!p.closed && (next p e).closed)) := by
  cases p <;> cases e <;>
    simp [OwnsWaker, Slot.advance, next, notify, register, Phase.closed] at h ⊢ <;>
    first | omega | (split <;> omega)

inductive Payload where
  | empty | one (x : U32) | two (x y : U32) | result (x y : U32)

def Payload.advance (d : Payload) (p q : Phase) (a : Action) (wake : Bool) : Payload :=
  if p.closed then d else
  match q with
  | .cancelled => .empty
  | .completed => match d with
    | .two x y => .result x y
    | _ => d
  | _ => if wake then
      match a, d with
      | .signal1 x, .empty => .one x
      | .signal2 y, .one x => .two x y
      | _, _ => d
    else d

def Fits : Phase → Payload → Prop
  | .fresh, .empty | .waiting1, .empty | .cancelled, .empty
  | .signalled1, .one _ | .waiting2, .one _ | .signalled2, .two _ _
  | .completed, .result _ _ => True
  | _, _ => False

theorem payload_preserved (p : Phase) (a : Action) (d : Payload) (h : Fits p d) :
    Fits (next p a.event) (d.advance p (next p a.event) a (notify p a.event)) := by
  cases p <;> cases d <;> simp [Fits] at h
  all_goals cases a <;> trivial

structure Frame where
  phase : Phase
  counts : Counts
  slot : Slot
  payload : Payload

def initial : Frame := ⟨.fresh, ⟨0,0,0,0,0,0,0⟩, ⟨0,0,0,0⟩, .empty⟩

def Frame.advance (s : Frame) (a : Action) (p : Phase) (wake store : Bool) : Frame :=
  ⟨p, s.counts.advance s.phase p wake, s.slot.advance store wake (!s.phase.closed && p.closed),
    s.payload.advance s.phase p a wake⟩

def progress (s : Frame) (a : Action) : Frame :=
  s.advance a (next s.phase a.event) (notify s.phase a.event) (register s.phase a.event)

def replay (s : Frame) (es : List Action) : Frame := es.foldl progress s

def Safe (s : Frame) : Prop :=
  Counts.Valid s.phase s.counts ∧ OwnsWaker s.phase s.slot ∧ Fits s.phase s.payload

theorem initial_safe : Safe initial := by
  simp [Safe, Counts.Valid, OwnsWaker, Fits, initial, Phase.closed, Phase.done,
    Phase.pastFirst, Phase.suspended]

theorem preserves (s : Frame) (a : Action) (h : Safe s) : Safe (progress s a) :=
  ⟨counts_preserved _ _ _ h.1, waker_preserved _ _ _ h.2.1, payload_preserved _ _ _ h.2.2⟩

theorem replay_safe (s : Frame) (es : List Action) (h : Safe s) : Safe (replay s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons a es ih => exact ih _ (preserves s a h)

theorem closed_stays_closed (s : Frame) (es : List Action)
    (h : s.phase.closed = true) : replay s es = s := by
  have skip : ∀ a, progress s a = s := by
    intro a
    rcases s with ⟨p,c,r,d⟩
    cases p <;> simp [Phase.closed] at h
    all_goals cases a <;> rfl
  induction es with
  | nil => rfl
  | cons a es ih =>
    change replay (progress s a) es = s
    rw [skip, ih]

theorem repoll_replaces (s : Frame) (h : Safe s)
    (waiting : s.phase = .waiting1 ∨ s.phase = .waiting2) :
    let t := progress s .poll
    t.phase = s.phase ∧ t.slot.active = s.slot.registrations + 1 ∧
    t.slot.releases = s.slot.releases + 1 ∧ t.counts.wakes = s.counts.wakes ∧
    t.payload = s.payload := by
  have owns := h.2.1
  rcases waiting with w | w <;>
    simp [OwnsWaker, progress, Frame.advance, Slot.advance, Counts.advance,
      Payload.advance, w, Action.event, next, notify, register, Phase.closed] at owns ⊢ <;> omega

theorem signal_delivers_latest (s : Frame) (a : Action) (h : Safe s)
    (enabled : notify s.phase a.event = true) :
    let t := progress s a
    t.slot.delivered = s.slot.registrations ∧ t.slot.active = 0 ∧
    t.slot.releases = t.slot.registrations ∧ t.counts.wakes = s.counts.wakes + 1 ∧
    t.counts.completions = s.counts.completions := by
  have owns := h.2.1
  cases hp : s.phase <;> cases a <;> simp [hp, Action.event, notify] at enabled
  all_goals
    simp [OwnsWaker, progress, Frame.advance, Slot.advance, Counts.advance, hp,
      Action.event, next, notify, register, Phase.closed, Phase.done] at owns ⊢
    split <;> omega

/-- Cancellation balances all ownership, including a receiver never polled. -/
theorem cancel_releases (s : Frame) (h : Safe s) (live : s.phase.closed = false) :
    let t := progress s .cancel
    t.phase = .cancelled ∧ t.counts.firstDrops = 1 ∧ t.counts.secondDrops = 1 ∧
    t.counts.frameDrops = 1 ∧ t.counts.completions = 0 ∧
    t.counts.suspensionStarts = t.counts.suspensionDrops ∧
    t.slot.active = 0 ∧ t.slot.registrations = t.slot.releases ∧
    t.counts.wakes = s.counts.wakes ∧ t.payload = .empty := by
  have ht := preserves s .cancel h
  have hc : (progress s .cancel).phase = .cancelled := by
    rcases s with ⟨p,c,r,d⟩
    cases p <;> simp [Phase.closed] at live
    all_goals rfl
  have hw : (progress s .cancel).counts.wakes = s.counts.wakes ∧
      (progress s .cancel).payload = .empty := by
    rcases s with ⟨p,c,r,d⟩
    cases p <;> simp [Phase.closed] at live
    all_goals exact ⟨rfl,rfl⟩
  have counts := ht.1
  have owns := ht.2.1
  simp [hc, Counts.Valid, Phase.closed, Phase.done, Phase.pastFirst, Phase.suspended] at counts
  simp [hc, OwnsWaker] at owns
  obtain ⟨frame,done,first,second,balanced,_⟩ := counts
  exact ⟨hc,first,second,frame,done,balanced,owns.1,owns.2.1,hw⟩

def Payload.first : Payload → Option U32
  | .empty => none
  | .one x | .two x _ | .result x _ => some x

def Payload.second : Payload → Option U32
  | .empty | .one _ => none
  | .two _ y | .result _ y => some y

/-- Accepted values are never overwritten, even by later signals carrying
different values. Only cancellation can discard them. -/
theorem payload_kept (p q : Phase) (d : Payload) (a : Action) (wake : Bool)
    (live : q ≠ .cancelled) :
    let v := d.advance p q a wake
    (d.first ≠ none → v.first = d.first) ∧ (d.second ≠ none → v.second = d.second) := by
  unfold Payload.advance
  split
  · simp
  split
  · contradiction
  · cases d <;> simp [Payload.first, Payload.second]
  · split
    · cases a <;> cases d <;> simp [Payload.first, Payload.second]
    · simp

theorem replay_keeps (s : Frame) (es : List Action)
    (live : (replay s es).phase ≠ .cancelled) :
    (s.payload.first ≠ none → (replay s es).payload.first = s.payload.first) ∧
    (s.payload.second ≠ none → (replay s es).payload.second = s.payload.second) := by
  induction es generalizing s with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a es ih =>
    let t := progress s a
    change (replay t es).phase ≠ .cancelled at live
    have active : t.phase ≠ .cancelled := by
      intro hc
      rw [closed_stays_closed _ _ (by rw [hc]; rfl)] at live
      exact live hc
    have keep : (s.payload.first ≠ none → t.payload.first = s.payload.first) ∧
        (s.payload.second ≠ none → t.payload.second = s.payload.second) :=
      payload_kept s.phase t.phase s.payload a (notify s.phase a.event) active
    exact ⟨fun h => ((ih t live).1 (by rw [keep.1 h]; exact h)).trans (keep.1 h),
           fun h => ((ih t live).2 (by rw [keep.2 h]; exact h)).trans (keep.2 h)⟩

theorem first_retained (s : Frame) (x : U32) (es : List Action) (h : Safe s)
    (waiting : s.phase = .waiting1) :
    let t := replay (progress s (.signal1 x)) es
    t.phase = .cancelled ∨ t.payload.first = some x := by
  have fits := h.2.2
  rw [waiting] at fits
  have empty : s.payload = .empty := by
    cases hd : s.payload <;> simp [hd, Fits] at fits ⊢
  have accepted : (progress s (.signal1 x)).payload.first = some x := by
    simp [progress, Frame.advance, Payload.advance, waiting, empty, Action.event,
      next, notify, Phase.closed, Payload.first]
  apply or_iff_not_imp_left.mpr
  intro live
  exact ((replay_keeps _ _ live).1 (by rw [accepted]; simp)).trans accepted

theorem completion_preserves_pair (s : Frame) (x y : U32) (es : List Action) (h : Safe s)
    (waiting : s.phase = .waiting2) (saved : s.payload = .one x)
    (done : (replay (progress s (.signal2 y)) es).phase = .completed) :
    (replay (progress s (.signal2 y)) es).payload = .result x y := by
  let t := progress s (.signal2 y)
  have accepted : t.payload = .two x y := by
    simp [t, progress, Frame.advance, Payload.advance, waiting, saved, Action.event,
      next, notify, Phase.closed]
  have keep := replay_keeps t es (by rw [done]; decide)
  have first : (replay t es).payload.first = some x :=
    (keep.1 (by rw [accepted]; simp [Payload.first])).trans (by rw [accepted]; rfl)
  have second : (replay t es).payload.second = some y :=
    (keep.2 (by rw [accepted]; simp [Payload.second])).trans (by rw [accepted]; rfl)
  have fits := (replay_safe t es (preserves s _ h)).2.2
  rw [done] at fits
  change (replay t es).payload = .result x y
  cases hd : (replay t es).payload <;>
    simp [hd, Fits, Payload.first, Payload.second] at fits first second ⊢
  exact ⟨first,second⟩

/-- If both signals are accepted, no intervening or following actions can
change which values reach a successful completion. -/
theorem accepted_values (s : Frame) (x y : U32) (between after : List Action)
    (h : Safe s) (first : s.phase = .waiting1) :
    let u := replay (progress s (.signal1 x)) between
    let t := replay (progress u (.signal2 y)) after
    u.phase = .waiting2 → t.phase = .completed → t.payload = .result x y := by
  intro u t second done
  have safe : Safe u := replay_safe _ _ (preserves _ _ h)
  have saved : u.payload.first = some x :=
    (first_retained s x between h first).resolve_left (by rw [second]; decide)
  have fits := safe.2.2
  rw [second] at fits
  apply completion_preserves_pair u x y after safe second _ done
  cases hd : u.payload <;> simp [hd, Fits, Payload.first] at fits saved ⊢
  exact saved

theorem ignored_signal (s : Frame) (a : Action)
    (signal : a.event = .signal1 ∨ a.event = .signal2)
    (ignored : notify s.phase a.event = false) : progress s a = s := by
  rcases s with ⟨p,c,r,d⟩
  cases a <;> simp [Action.event] at signal
  all_goals cases p <;> simp [Action.event, notify] at ignored
  all_goals rfl

/-- A single host step observes the pure exported functions with the same
old phase and event. Counters model the host protocol for normal callbacks.
The kernel's absorbing states do not grant permission to poll a final future. -/
abbrev Machine := Phase → Event → Phase → Bool → Bool → Prop

def Correct (m : Machine) : Prop :=
  ∀ p e q w r, m p e q w r ↔ q = next p e ∧ w = notify p e ∧ r = register p e

def source (step : U32 → U32 → Result U32) (wake reg : U32 → U32 → Result Bool) :
    Machine := fun p e q w r => step p.code e.code = .ok q.code ∧
      wake p.code e.code = .ok w ∧ reg p.code e.code = .ok r

theorem source_correct {step : U32 → U32 → Result U32} {wake reg : U32 → U32 → Result Bool}
    (ok : ∀ p e, step p.code e.code = .ok (next p e).code ∧
      wake p.code e.code = .ok (notify p e) ∧ reg p.code e.code = .ok (register p e)) :
    Correct (source step wake reg) := by
  intro p e q w r
  unfold source
  rw [(ok p e).1, (ok p e).2.1, (ok p e).2.2, Result.ok.injEq, Result.ok.injEq,
    Result.ok.injEq, code_injective.eq_iff]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)

def runJs (program : JsCore.Program) (path entry : String) (p : Phase) (e : Event) : Option JsCore.Value :=
  match JsCore.callExport 200 program path entry [.num p.code.val, .num e.code.val] with
  | .ok (v, _) => some v
  | .error _ => none

def target (program : JsCore.Program) (path entry : String) : Machine := fun p e q w r =>
  runJs program path (entry ++ "_step") p e = some (.num q.code.val) ∧
  runJs program path (entry ++ "_wake") p e = some (.bool w) ∧
  runJs program path (entry ++ "_register") p e = some (.bool r)

def phases : List Phase := [.fresh, .waiting1, .completed, .cancelled, .signalled1, .waiting2, .signalled2]
def events : List Event := [.poll, .signal1, .cancel, .signal2]

/-- One phase per kernel decision bounds the peak memory of the interpreter.
Both a thrown error and a stuck evaluation fail the check. -/
def row (program : JsCore.Program) (path entry : String) (p : Phase) : Bool :=
  events.all fun e => decide (
    runJs program path (entry ++ "_step") p e = some (.num (next p e).code.val) ∧
    runJs program path (entry ++ "_wake") p e = some (.bool (notify p e)) ∧
    runJs program path (entry ++ "_register") p e = some (.bool (register p e)))

def table (program : JsCore.Program) (path entry : String) : Bool :=
  phases.all (row program path entry)

theorem target_correct {program : JsCore.Program} {path entry : String}
    (ok : table program path entry = true) : Correct (target program path entry) := by
  intro p e q w r
  have hp : p ∈ phases := by cases p <;> decide +kernel
  have he : e ∈ events := by cases e <;> decide +kernel
  have obs := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok p hp) e he)
  have inj : Function.Injective (fun s : Phase => JsCore.Value.num s.code.val) := by
    intro a b
    cases a <;> cases b <;> decide +kernel
  unfold target
  rw [obs.1, obs.2.1, obs.2.2, Option.some.injEq, Option.some.injEq, Option.some.injEq,
    JsCore.Value.bool.injEq, JsCore.Value.bool.injEq]
  exact and_congr (inj.eq_iff.trans eq_comm) (and_congr eq_comm eq_comm)

def Runs (m : Machine) : Frame → List Action → Frame → Prop
  | s, [], dst => s = dst
  | s, e :: es, dst => ∃ (p : Phase) (w r : Bool),
    m s.phase e.event p w r ∧ Runs m (s.advance e p w r) es dst

theorem run_iff {m : Machine} (ok : Correct m) (s dst : Frame)
    (es : List Action) : Runs m s es dst ↔ dst = replay s es := by
  induction es generalizing s with
  | nil => exact eq_comm
  | cons e es ih =>
    constructor
    · rintro ⟨p,w,r,obs,h⟩
      obtain ⟨rfl, rfl, rfl⟩ := (ok _ _ _ _ _).mp obs
      exact (ih _).mp h
    · intro h
      exact ⟨_, _, _, (ok _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, (ih _).mpr h⟩

def SameTraces (rust js : Machine) : Prop :=
  ∀ es, (∀ dst, (Runs rust initial es dst ↔ dst = replay initial es) ∧
                (Runs js initial es dst ↔ dst = replay initial es)) ∧ Safe (replay initial es)

theorem traces {rust js : Machine} (hr : Correct rust) (hj : Correct js) :
    SameTraces rust js := fun es =>
  ⟨fun _ => ⟨run_iff hr _ _ _, run_iff hj _ _ _⟩,
   replay_safe _ es initial_safe⟩

/-- No receiver can accept a signal before the first poll. That poll
starts exactly one suspension, leaving the second receiver untouched. -/
theorem fresh_receivers (es : List Action)
    (early : ∀ a ∈ es, a.event = .signal1 ∨ a.event = .signal2) :
    replay initial es = initial ∧
    let t := progress (replay initial es) .poll
    t.phase = .waiting1 ∧ t.payload = .empty ∧ t.slot.active = 1 ∧ t.counts.wakes = 0 ∧
    t.counts.suspensionStarts = 1 ∧ t.counts.firstDrops = 0 ∧ t.counts.secondDrops = 0 := by
  have fresh : replay initial es = initial := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      have skip := ignored_signal initial a (early a (by simp)) (by cases a <;> rfl)
      change replay (progress initial a) es = initial
      rw [skip]
      exact ih (fun b h => early b (List.mem_cons_of_mem _ h))
  refine ⟨fresh, ?_⟩
  rw [fresh]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The first signal consumes its registration. The next poll saves the
value, drops only receiver one and starts a new registration for receiver two. -/
theorem first_handoff (s : Frame) (x : U32) (h : Safe s) (waiting : s.phase = .waiting1) :
    let u := progress s (.signal1 x)
    let t := progress u .poll
    u.slot.active = 0 ∧ u.slot.delivered = s.slot.registrations ∧
    u.counts.wakes = s.counts.wakes + 1 ∧ u.payload = .one x ∧ t.phase = .waiting2 ∧
    t.payload = .one x ∧ t.slot.active = s.slot.registrations + 1 ∧
    t.counts.firstDrops = s.counts.firstDrops + 1 ∧ t.counts.secondDrops = s.counts.secondDrops ∧
    t.counts.wakes = u.counts.wakes := by
  have latest := signal_delivers_latest s (.signal1 x) h (by simp [waiting, Action.event, notify])
  have fits := h.2.2
  rcases s with ⟨p,c,r,d⟩
  change p = .waiting1 at waiting
  subst p
  cases d <;> simp [Fits] at fits
  exact ⟨latest.2.1,latest.1,latest.2.2.2.1,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A second delivery consumes its own registration. Completion uses both
inputs in order and cannot drop the first receiver again. -/
theorem second_completion (s : Frame) (y : U32) (h : Safe s) (waiting : s.phase = .waiting2) :
    let u := progress s (.signal2 y)
    let t := progress u .poll
    u.slot.active = 0 ∧ u.slot.delivered = s.slot.registrations ∧
    u.counts.wakes = s.counts.wakes + 1 ∧ t.phase = .completed ∧ t.slot.active = 0 ∧
    t.counts.firstDrops = s.counts.firstDrops ∧ t.counts.secondDrops = s.counts.secondDrops + 1 ∧
    t.counts.wakes = u.counts.wakes ∧
    ∃ x, s.payload = .one x ∧ u.payload = .two x y ∧ t.payload = .result x y := by
  have latest := signal_delivers_latest s (.signal2 y) h (by simp [waiting, Action.event, notify])
  have fits := h.2.2
  rcases s with ⟨p,c,r,d⟩
  change p = .waiting2 at waiting
  subst p
  cases d <;> simp [Fits] at fits
  exact ⟨latest.2.1,latest.1,latest.2.2.2.1,rfl,rfl,rfl,rfl,rfl,_,rfl,rfl,rfl⟩

def Cancels (rust js : Machine) : Prop :=
  ∀ (before after : List Action),
    let s := replay initial before
    s.phase.closed = false →
    let actions := before ++ (.cancel :: after)
    let t := replay initial actions
    Runs rust initial actions t ∧ Runs js initial actions t ∧ t = progress s .cancel ∧
    t.phase = .cancelled ∧ t.counts.firstDrops = 1 ∧ t.counts.secondDrops = 1 ∧
    t.counts.frameDrops = 1 ∧ t.counts.completions = 0 ∧
    t.counts.suspensionStarts = t.counts.suspensionDrops ∧
    t.slot.active = 0 ∧ t.slot.registrations = t.slot.releases ∧
    t.counts.wakes = s.counts.wakes ∧ t.payload = .empty

theorem terminal_cancel {rust js : Machine} (same : SameTraces rust js) : Cancels rust js := by
  intro before after s live actions t
  have closed := cancel_releases s (same before).2 live
  have stable : t = progress s .cancel := by
    change (before ++ (.cancel :: after)).foldl progress initial = _
    rw [List.foldl_append]
    exact closed_stays_closed (progress s .cancel) after (by rw [closed.1]; rfl)
  have runs := (same actions).1 t
  refine ⟨runs.1.mpr rfl, runs.2.mpr rfl, stable, ?_⟩
  rw [stable]
  exact closed

def Frame.output (s : Frame) (finish : U32 → U32 → Result U32) : Option (Result U32) :=
  match s.payload with
  | .result x y => some (finish x y)
  | _ => none

def Returns (rust js : Machine) (finish : U32 → U32 → Result U32) (value : U32 → U32 → Nat) : Prop :=
  ∀ (before between after : List Action) (x y : U32),
    let s := replay initial before
    let u := replay (progress s (.signal1 x)) between
    s.phase = .waiting1 → u.phase = .waiting2 →
    let actions := before ++ (.signal1 x :: (between ++ (.signal2 y :: after)))
    let t := replay initial actions
    t.phase = .completed →
      Runs rust initial actions t ∧ Runs js initial actions t ∧ t.payload = .result x y ∧
      ∃ z, t.output finish = some (.ok z) ∧ z.val = value x y

/-- Both machines reach the same completed frame. Apply the checked
continuation to the accepted values, even across intervening signals. -/
theorem ready_returns {rust js : Machine} {finish : U32 → U32 → Result U32} {value : U32 → U32 → Nat}
    (same : SameTraces rust js)
    (formula : ∀ x y, ∃ z, finish x y = .ok z ∧ z.val = value x y) :
    Returns rust js finish value := by
  intro before between after x y s u first second actions t done
  have splitTrace : t = replay (progress u (.signal2 y)) after := by
    change (before ++ (.signal1 x :: (between ++ (.signal2 y :: after)))).foldl progress initial =
      replay (progress (replay (progress (replay initial before) (.signal1 x)) between) (.signal2 y)) after
    simp only [List.foldl_append, List.foldl_cons, replay]
  have completed : (replay (progress u (.signal2 y)) after).phase = .completed := by
    rw [← splitTrace]
    exact done
  have returned : t.payload = .result x y := by
    rw [splitTrace]
    exact accepted_values s x y between after (same before).2 first second completed
  obtain ⟨z,hz,hval⟩ := formula x y
  have runs := (same actions).1 t
  refine ⟨runs.1.mpr rfl, runs.2.mpr rfl, returned, z, ?_, hval⟩
  unfold Frame.output
  rw [returned]
  exact congrArg some hz

end AsyncProtocol.Sequence
