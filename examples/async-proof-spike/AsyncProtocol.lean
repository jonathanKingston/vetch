import Aeneas
import JsCoreParse
import JsCoreDecide

/-!
tools/verify_async_proof.py specializes this specification to one compilation.
CrateModel is fresh Aeneas output from the synchronous Rust lowering. The
JsCore evaluator runs the shared emitter's actual step, wake and registration exports.

A frame counts effects of a caller dispatching the pure exports with
normal callbacks. Dropping a suspended task releases its suspension and frame
once. A terminal frame remains unchanged on further events. The public host
rejects attempts to poll such a frame. This model makes no claim about the
host's exceptions, scheduling or the extraction of native Rust coroutines.
-/

open Aeneas Aeneas.Std
set_option Aeneas.customDoElab false

namespace AsyncProtocol
inductive Kind where
  | eager | once | wakeOnce | never | controlled
  deriving DecidableEq

inductive Phase where
  | fresh | waiting | completed | cancelled | signalled
  deriving DecidableEq

inductive Event where
  | poll | signal | cancel
  deriving DecidableEq

def Phase.code : Phase → U32
  | .fresh => 0#u32
  | .waiting => 1#u32
  | .completed => 2#u32
  | .cancelled => 3#u32
  | .signalled => 4#u32

def Event.code : Event → U32
  | .poll => 0#u32
  | .signal => 1#u32
  | .cancel => 2#u32

def Phase.closed : Phase → Bool
  | .completed | .cancelled => true
  | _ => false

def Phase.done : Phase → Bool
  | .completed => true
  | _ => false

def Phase.started : Phase → Bool
  | .fresh => false
  | _ => true

def Phase.suspended : Phase → Bool
  | .waiting | .signalled => true
  | _ => false

theorem code_injective : Function.Injective Phase.code := by
  intro a b
  cases a <;> cases b <;> decide +kernel

def next : Kind → Phase → Event → Phase
  -- Eager tasks never suspend. Their kernels ignore all non-fresh phases.
  | .eager, .waiting, _ => .waiting
  | _, .fresh, .cancel | _, .waiting, .cancel => .cancelled
  | .eager, .fresh, .poll => .completed
  | _, .fresh, .poll => .waiting
  | .once, .waiting, .poll | .wakeOnce, .waiting, .poll => .completed
  | .controlled, .waiting, .signal => .signalled
  | .controlled, .signalled, .poll => .completed
  | .controlled, .signalled, .cancel => .cancelled
  | _, p, _ => p

def notify : Kind → Phase → Event → Bool
  | .wakeOnce, .fresh, .poll | .controlled, .waiting, .signal => true
  | _, _, _ => false

def register : Kind → Phase → Event → Bool
  | .controlled, .fresh, .poll | .controlled, .waiting, .poll => true
  | _, _, _ => false

/-- Wakers are named by the order of successful registration, starting at one.
Zero means no registration. Dispatch removes the active registration before
notifying it. Registering again replaces and releases its predecessor. -/
structure Slot where
  registrations : Nat
  releases : Nat
  active : Nat
  delivered : Nat

def Slot.advance (s : Slot) (store wake close : Bool) : Slot :=
  let release := wake || close
  ⟨s.registrations + store.toNat,
   s.releases + (if store || release then if 0 < s.active then 1 else 0 else 0),
   if store then s.registrations + 1 else if release then 0 else s.active,
   if wake then s.active else s.delivered⟩

structure Frame where
  phase : Phase
  drops : Nat
  completions : Nat
  wakes : Nat
  suspensionStarts : Nat
  suspensionDrops : Nat
  slot : Slot

def initial : Frame := ⟨.fresh, 0, 0, 0, 0, 0, ⟨0,0,0,0⟩⟩

def Frame.advance (s : Frame) (p : Phase) (wake store : Bool) : Frame :=
  ⟨p, s.drops + (!s.phase.closed && p.closed).toNat,
    s.completions + (!s.phase.closed && p.done).toNat, s.wakes + wake.toNat,
    s.suspensionStarts + (!s.phase.suspended && p.suspended).toNat,
    s.suspensionDrops + (s.phase.suspended && p.closed).toNat,
    s.slot.advance store wake (!s.phase.closed && p.closed)⟩

def progress (k : Kind) (s : Frame) (e : Event) : Frame :=
  s.advance (next k s.phase e) (notify k s.phase e) (register k s.phase e)

def replay (k : Kind) (s : Frame) (events : List Event) : Frame :=
  events.foldl (progress k) s

/-- The only live waker is the latest registration. A signal delivers exactly
one wake to that registration, without completing the task. Cancellation
releases a live waker without notifying it. -/
def OwnsWaker (p : Phase) (n : Nat) (s : Slot) : Prop :=
  match p with
  | .fresh => s.registrations = 0 ∧ s.releases = 0 ∧ s.active = 0 ∧ s.delivered = 0 ∧ n = 0
  | .waiting => s.active = s.registrations ∧ s.registrations = s.releases + 1 ∧
      s.delivered = 0 ∧ n = 0
  | .signalled | .completed => s.active = 0 ∧ s.registrations = s.releases ∧
      s.delivered = s.registrations ∧ 0 < s.delivered ∧ n = 1
  | .cancelled => s.active = 0 ∧ s.registrations = s.releases ∧
      ((s.delivered = 0 ∧ n = 0) ∨ (s.delivered = s.registrations ∧ 0 < s.delivered ∧ n = 1))

def Life (k : Kind) (s : Frame) : Prop :=
  match k with
  | .controlled => OwnsWaker s.phase s.wakes s.slot
  | .wakeOnce => s.wakes = s.suspensionStarts
  | .never => s.wakes = 0 ∧ s.completions = 0
  | .eager => s.wakes = 0 ∧ s.suspensionStarts = 0
  | .once => s.wakes = 0

/-- Count one frame drop at either terminal state and one completion only on
success. A suspended task has exactly one live suspension. -/
def Safe (k : Kind) (s : Frame) : Prop :=
  Life k s ∧
  s.drops = s.phase.closed.toNat ∧
  s.completions = s.phase.done.toNat ∧
  s.wakes ≤ s.suspensionStarts ∧
  s.suspensionStarts ≤ s.phase.started.toNat ∧
  s.suspensionStarts = s.suspensionDrops + s.phase.suspended.toNat

theorem preserves (k : Kind) (s : Frame) (e : Event) (h : Safe k s) :
    Safe k (progress k s e) := by
  rcases s with ⟨p,d,c,w,a,b,r⟩
  cases p <;> cases e <;> cases k <;>
    simp [Safe, Life, OwnsWaker, progress, Frame.advance, Slot.advance, next, notify,
      register, Phase.closed, Phase.done, Phase.started, Phase.suspended] at * <;> first | omega | (split <;> omega)

theorem replay_safe (k : Kind) (s : Frame) (events : List Event) (h : Safe k s) :
    Safe k (replay k s events) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (preserves k s e h)

theorem signal_preserves_completions (s : Frame) :
    (progress .controlled s .signal).completions = s.completions := by
  rcases s with ⟨p,d,c,w,a,b,r⟩
  cases p <;> rfl

theorem repoll_replaces (s : Frame) (h : Safe .controlled s) (waiting : s.phase = .waiting) :
    let t := progress .controlled s .poll
    t.phase = .waiting ∧ t.slot.active = s.slot.registrations + 1 ∧
    t.slot.releases = s.slot.releases + 1 ∧ t.wakes = s.wakes := by
  have owns := h.1
  simp [Life, OwnsWaker, progress, Frame.advance, Slot.advance, waiting,
    next, notify, register, Phase.closed] at owns ⊢
  omega

theorem signal_delivers_latest (s : Frame) (h : Safe .controlled s) (waiting : s.phase = .waiting) :
    let t := progress .controlled s .signal
    t.phase = .signalled ∧ t.slot.delivered = s.slot.registrations ∧
    t.slot.active = 0 ∧ t.slot.releases = t.slot.registrations ∧ t.wakes = s.wakes + 1 := by
  have owns := h.1
  simp [Life, OwnsWaker, progress, Frame.advance, Slot.advance, waiting,
    next, notify, register, Phase.closed] at owns ⊢
  split <;> omega

theorem closed_stays_closed (k : Kind) (s : Frame) (events : List Event)
    (h : s.phase.closed = true) : replay k s events = s := by
  have skip : ∀ e, progress k s e = s := by
    intro e
    rcases s with ⟨p,d,c,w,a,b,r⟩
    cases p <;> simp [Phase.closed] at h
    all_goals cases k <;> cases e <;> rfl
  induction events with
  | nil => rfl
  | cons e es ih =>
    change replay k (progress k s e) es = s
    rw [skip, ih]

/-- A single host step observes the pure exported functions with the same
old phase and event. Counters model the host protocol for normal callbacks.
The kernel's absorbing states do not grant permission to poll a final future. -/
abbrev Machine := Phase → Event → Phase → Bool → Bool → Prop

def Correct (k : Kind) (m : Machine) : Prop :=
  ∀ p e q w r, m p e q w r ↔ q = next k p e ∧ w = notify k p e ∧ r = register k p e

def source (step : U32 → U32 → Result U32) (wake reg : U32 → U32 → Result Bool) :
    Machine := fun p e q w r => step p.code e.code = .ok q.code ∧
      wake p.code e.code = .ok w ∧ reg p.code e.code = .ok r

theorem source_correct {k : Kind} {step : U32 → U32 → Result U32} {wake reg : U32 → U32 → Result Bool}
    (ok : ∀ p e, step p.code e.code = .ok (next k p e).code ∧
      wake p.code e.code = .ok (notify k p e) ∧ reg p.code e.code = .ok (register k p e)) :
    Correct k (source step wake reg) := by
  intro p e q w r
  unfold source
  rw [(ok p e).1, (ok p e).2.1, (ok p e).2.2, Result.ok.injEq, Result.ok.injEq,
    Result.ok.injEq, code_injective.eq_iff]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)

def runJs (program : JsCore.Program) (path entry : String) (p : Phase) (e : Event) : Option JsCore.Value :=
  match JsCore.callExport 200 program path entry [.num p.code.val, .num e.code.val] with
  | .ok (v, _) => some v
  | .error _ => none

def registration (k : Kind) (program : JsCore.Program) (path entry : String) (p : Phase) (e : Event) :=
  if k = .controlled then runJs program path (entry ++ "_register") p e
  else some (JsCore.Value.bool false)

def target (k : Kind) (program : JsCore.Program) (path entry : String) : Machine := fun p e q w r =>
  runJs program path (entry ++ "_step") p e = some (.num q.code.val) ∧
  runJs program path (entry ++ "_wake") p e = some (.bool w) ∧
  registration k program path entry p e = some (.bool r)

def phases : List Phase := [.fresh, .waiting, .completed, .cancelled, .signalled]
def events : List Event := [.poll, .signal, .cancel]

/-- Checking all phase/event pairs in one kernel decision shares the parse.
Both a thrown error and a stuck evaluation fail the check. -/
def table (k : Kind) (program : JsCore.Program) (path entry : String) : Bool :=
  phases.all fun p => events.all fun e => decide (
    runJs program path (entry ++ "_step") p e = some (.num (next k p e).code.val) ∧
    runJs program path (entry ++ "_wake") p e = some (.bool (notify k p e)) ∧
    registration k program path entry p e = some (.bool (register k p e)))

theorem target_correct {k : Kind} {program : JsCore.Program} {path entry : String}
    (ok : table k program path entry = true) : Correct k (target k program path entry) := by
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

def Runs (m : Machine) : Frame → List Event → Frame → Prop
  | s, [], dst => s = dst
  | s, e :: es, dst => ∃ (p : Phase) (w r : Bool),
    m s.phase e p w r ∧ Runs m (s.advance p w r) es dst

theorem run_iff {k : Kind} {m : Machine} (ok : Correct k m) (s dst : Frame)
    (es : List Event) : Runs m s es dst ↔ dst = replay k s es := by
  induction es generalizing s with
  | nil => exact eq_comm
  | cons e es ih =>
    constructor
    · rintro ⟨p,w,r,obs,h⟩
      obtain ⟨rfl, rfl, rfl⟩ := (ok _ _ _ _ _).mp obs
      exact (ih _).mp h
    · intro h
      exact ⟨_, _, _, (ok _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, (ih _).mpr h⟩

def SameTraces (k : Kind) (rust js : Machine) : Prop :=
  ∀ es, (∀ dst, (Runs rust initial es dst ↔ dst = replay k initial es) ∧
                (Runs js initial es dst ↔ dst = replay k initial es)) ∧ Safe k (replay k initial es)

theorem traces {k : Kind} {rust js : Machine} (hr : Correct k rust) (hj : Correct k js) :
    SameTraces k rust js := fun es =>
  ⟨fun _ => ⟨run_iff hr _ _ _, run_iff hj _ _ _⟩,
   replay_safe _ _ _ (by cases k <;> unfold Safe Life <;> simp [OwnsWaker, initial, Phase.closed, Phase.done, Phase.suspended, Phase.started])⟩

/-! A unary task holds its original input while live. On completion the host
applies the checked value function once. Signals carry no value here, and
cancelling a live frame discards its input without invoking the function.
Both machines use the Aeneas value function. Its agreement with the emitted
JavaScript continuation is the separate scalar translation obligation. -/
namespace Unary

inductive Payload where
  | held (input : U32)
  | returned (result : Result U32)
  | released

structure State where
  frame : Frame
  payload : Payload

def initial (x : U32) : State := ⟨AsyncProtocol.initial, .held x⟩

def State.advance (s : State) (finish : U32 → Result U32) (p : Phase) (wake store : Bool) : State :=
  if s.frame.phase.closed then s else
  ⟨s.frame.advance p wake store, match s.payload, p with
    | .held x, .completed => .returned (finish x)
    | .held _, .cancelled => .released
    | d, _ => d⟩

def Runs (m : Machine) (finish : U32 → Result U32) : State → List Event → State → Prop
  | s, [], dst => s = dst
  | s, e :: es, dst => ∃ (p : Phase) (w r : Bool),
    m s.frame.phase e p w r ∧ Runs m finish (s.advance finish p w r) es dst

/-- A separate description in terms of just the first one or two polls
before cancellation. No unary task ever registers a waker. -/
def waiting (k : Kind) (x : U32) : State :=
  ⟨⟨.waiting, 0, 0, if k = .wakeOnce then 1 else 0, 1, 0, ⟨0,0,0,0⟩⟩, .held x⟩

def terminal (p : Phase) (d : Payload) (suspended wakes : Nat) : State :=
  ⟨⟨p, 1, p.done.toNat, wakes, suspended, suspended, ⟨0,0,0,0⟩⟩, d⟩

def afterPending (k : Kind) (x : U32) (result : Result U32) : List Event → State
  | [] => waiting k x
  | .signal :: es => afterPending k x result es
  | .poll :: _ => terminal .completed (.returned result) 1 (if k = .wakeOnce then 1 else 0)
  | .cancel :: _ => terminal .cancelled .released 1 (if k = .wakeOnce then 1 else 0)

def expected (k : Kind) (x : U32) (result : Result U32) : List Event → State
  | [] => initial x
  | .signal :: es => expected k x result es
  | .cancel :: _ => terminal .cancelled .released 0 0
  | .poll :: es => if k = .eager then terminal .completed (.returned result) 0 0
                    else afterPending k x result es

variable {k : Kind} {m : Machine} {finish : U32 → Result U32}

private theorem step_iff (ok : Correct k m) (s dst : State) (e : Event) (es : List Event) :
    Runs m finish s (e :: es) dst ↔
    Runs m finish (s.advance finish (next k s.frame.phase e)
      (notify k s.frame.phase e) (register k s.frame.phase e)) es dst := by
  constructor
  · rintro ⟨p,w,r,obs,h⟩
    obtain ⟨rfl, rfl, rfl⟩ := (ok _ _ _ _ _).mp obs
    exact h
  · exact fun h => ⟨_, _, _, (ok _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, h⟩

private theorem closed (ok : Correct k m) (s dst : State) (es : List Event)
    (h : s.frame.phase.closed = true) : Runs m finish s es dst ↔ dst = s := by
  induction es with
  | nil => exact eq_comm
  | cons e es ih =>
    rw [step_iff ok]
    unfold State.advance
    simp only [h, ↓reduceIte, ih]

private theorem pending_iff (ok : Correct k m) (shape : k = .once ∨ k = .wakeOnce)
    (x : U32) (es : List Event) (dst : State) :
    Runs m finish (waiting k x) es dst ↔ dst = afterPending k x (finish x) es := by
  induction es with
  | nil => exact eq_comm
  | cons e es ih =>
    rw [step_iff ok]
    cases e with
    | signal => rcases shape with rfl | rfl <;> exact ih
    | poll | cancel => rcases shape with rfl | rfl <;> exact closed ok _ _ _ rfl

private theorem run_iff (ok : Correct k m) (shape : k = .eager ∨ k = .once ∨ k = .wakeOnce)
    (x : U32) (es : List Event) (dst : State) :
    Runs m finish (initial x) es dst ↔ dst = expected k x (finish x) es := by
  induction es with
  | nil => exact eq_comm
  | cons e es ih =>
    rw [step_iff ok]
    cases e with
    | signal => rcases shape with rfl | rfl | rfl <;> exact ih
    | cancel => rcases shape with rfl | rfl | rfl <;> exact closed ok _ _ _ rfl
    | poll =>
      rcases shape with rfl | rfl | rfl
      · exact closed ok _ _ _ rfl
      · exact pending_iff ok (.inl rfl) _ _ _
      · exact pending_iff ok (.inr rfl) _ _ _

def Returns (k : Kind) (rust js : Machine) (finish : U32 → Result U32) (value : U32 → Nat) : Prop :=
  ∀ x, ∃ y : U32, y.val = value x ∧ ∀ es dst,
    (Runs rust finish (initial x) es dst ↔ dst = expected k x (.ok y) es) ∧
    (Runs js finish (initial x) es dst ↔ dst = expected k x (.ok y) es)

theorem ready_returns {rust js : Machine} {value : U32 → Nat}
    (shape : k = .eager ∨ k = .once ∨ k = .wakeOnce)
    (hr : Correct k rust) (hj : Correct k js)
    (formula : ∀ x, ∃ y, finish x = .ok y ∧ y.val = value x) :
    Returns k rust js finish value := by
  intro x
  obtain ⟨y, hy, hval⟩ := formula x
  refine ⟨y, hval, fun es dst => ?_⟩
  rw [← hy]
  exact ⟨run_iff hr shape x es dst, run_iff hj shape x es dst⟩

end Unary

/-! The one-shot receiver carries a u32 from a successful signal to the
continuation. A returned input records what the continuation consumed, with
no live payload left in the released frame. -/
namespace Receiver

inductive Action where
  | poll | signal (x : U32) | cancel

def Action.event : Action → Event
  | .poll => .poll
  | .signal _ => .signal
  | .cancel => .cancel

inductive Payload where
  | empty | buffered (x : U32) | returned (x : U32)

def Payload.advance (d : Payload) (p q : Phase) (a : Action) (wake : Bool) : Payload :=
  if p.closed then d else
  match q with
  | .cancelled => .empty
  | .completed => match d with
    | .buffered x => .returned x
    | _ => d
  | _ => match a with
    | .signal x => if wake then .buffered x else d
    | _ => d

def Fits : Phase → Payload → Prop
  | .fresh, .empty | .waiting, .empty | .cancelled, .empty
  | .signalled, .buffered _ | .completed, .returned _ => True
  | _, _ => False

structure State where
  frame : Frame
  payload : Payload

def initial : State := ⟨AsyncProtocol.initial, .empty⟩

def State.advance (s : State) (a : Action) (q : Phase) (wake store : Bool) : State :=
  ⟨s.frame.advance q wake store, s.payload.advance s.frame.phase q a wake⟩

def progress (s : State) (a : Action) : State :=
  s.advance a (next .controlled s.frame.phase a.event) (notify .controlled s.frame.phase a.event)
    (register .controlled s.frame.phase a.event)

def replay (s : State) (es : List Action) : State := es.foldl progress s

def Valid (s : State) : Prop := Safe .controlled s.frame ∧ Fits s.frame.phase s.payload

theorem preserves (s : State) (a : Action) (h : Valid s) : Valid (progress s a) := by
  refine ⟨AsyncProtocol.preserves .controlled s.frame a.event h.1, ?_⟩
  have fits := h.2
  rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
  cases p <;> cases v <;> simp [Fits] at fits
  all_goals cases a <;> trivial

theorem replay_valid (s : State) (es : List Action) (h : Valid s) : Valid (replay s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons a es ih => exact ih _ (preserves s a h)

/-- An early, duplicate or late delivery leaves the entire state untouched. -/
theorem ignored_signal (s : State) (x : U32) (ignored : s.frame.phase ≠ .waiting) :
    progress s (.signal x) = s := by
  rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
  cases p <;> simp at ignored
  all_goals rfl

theorem closed_stays_closed (s : State) (es : List Action) (h : s.frame.phase.closed = true) :
    replay s es = s := by
  have skip : ∀ a, progress s a = s := by
    intro a
    rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
    cases p <;> simp [Phase.closed] at h
    all_goals cases a <;> rfl
  induction es with
  | nil => rfl
  | cons a es ih =>
    change replay (progress s a) es = s
    rw [skip, ih]

/-- Even after delivery, cancellation releases the registration, suspension
and frame. No suffix can wake, register or complete the cancelled task. -/
theorem cancel_releases (s : State) (es : List Action) (h : Valid s)
    (live : s.frame.phase.closed = false) :
    let t := progress s .cancel
    t.frame.phase = .cancelled ∧ t.frame.drops = 1 ∧ t.frame.completions = 0 ∧
    t.frame.suspensionStarts = t.frame.suspensionDrops ∧ t.frame.slot.active = 0 ∧
    t.frame.slot.registrations = t.frame.slot.releases ∧ t.frame.wakes = s.frame.wakes ∧
    t.payload = .empty ∧ replay t es = t := by
  have terminal : (progress s .cancel).frame.phase = .cancelled := by
    rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
    cases p <;> simp [Phase.closed] at live
    all_goals rfl
  have cleared : (progress s .cancel).frame.wakes = s.frame.wakes ∧
      (progress s .cancel).payload = .empty := by
    rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
    cases p <;> simp [Phase.closed] at live
    all_goals exact ⟨rfl,rfl⟩
  have safe := (preserves s .cancel h).1
  have drops := safe.2.1
  have completions := safe.2.2.1
  have balance := safe.2.2.2.2.2
  have owns := safe.1
  rw [terminal] at drops completions balance
  simp [Life, OwnsWaker, terminal] at owns
  have closed := closed_stays_closed (progress s .cancel) es (by rw [terminal]; rfl)
  exact ⟨terminal,drops,completions,balance,owns.1,owns.2.1,cleared.1,cleared.2,closed⟩

def Carries (x : U32) (s : State) : Prop :=
  (s.frame.phase = .signalled ∧ s.payload = .buffered x) ∨
  (s.frame.phase = .completed ∧ s.payload = .returned x) ∨
  (s.frame.phase = .cancelled ∧ s.payload = .empty)

theorem carries_step (s : State) (x : U32) (a : Action) (h : Carries x s) :
    Carries x (progress s a) := by
  rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
  change (p = .signalled ∧ v = .buffered x) ∨ (p = .completed ∧ v = .returned x) ∨
    (p = .cancelled ∧ v = .empty) at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases a with
    | poll => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    | signal _ => exact Or.inl ⟨rfl,rfl⟩
    | cancel => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · cases a <;> exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · cases a <;> exact Or.inr (Or.inr ⟨rfl,rfl⟩)

/-- Only cancellation can discard an accepted input. Further signals can
neither replace it during suspension nor change which input was returned. -/
theorem accepted_value (s : State) (x : U32) (es : List Action) (waiting : s.frame.phase = .waiting) :
    Carries x (replay (progress s (.signal x)) es) := by
  have keep : ∀ u, Carries x u → Carries x (replay u es) := by
    intro u h
    induction es generalizing u with
    | nil => exact h
    | cons a es ih => exact ih _ (carries_step u x a h)
  apply keep
  rcases s with ⟨⟨p,d,c,w,l,b,r⟩,v⟩
  change p = .waiting at waiting
  subst p
  exact Or.inl ⟨rfl,rfl⟩

def Runs (m : Machine) : State → List Action → State → Prop
  | s, [], dst => s = dst
  | s, a :: es, dst => ∃ (p : Phase) (w r : Bool),
    m s.frame.phase a.event p w r ∧ Runs m (s.advance a p w r) es dst

theorem run_iff {m : Machine} (ok : Correct .controlled m) (s dst : State)
    (es : List Action) : Runs m s es dst ↔ dst = replay s es := by
  induction es generalizing s with
  | nil => exact eq_comm
  | cons a es ih =>
    constructor
    · rintro ⟨p,w,r,obs,h⟩
      obtain ⟨rfl, rfl, rfl⟩ := (ok _ _ _ _ _).mp obs
      exact (ih _).mp h
    · intro h
      exact ⟨_, _, _, (ok _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, (ih _).mpr h⟩

def SameTraces (rust js : Machine) : Prop :=
  AsyncProtocol.SameTraces .controlled rust js ∧
  ∀ es, (∀ dst, (Runs rust initial es dst ↔ dst = replay initial es) ∧
                (Runs js initial es dst ↔ dst = replay initial es)) ∧ Valid (replay initial es)

theorem traces {rust js : Machine} (hr : Correct .controlled rust) (hj : Correct .controlled js) :
    SameTraces rust js := by
  have both := AsyncProtocol.traces hr hj
  have start : Valid initial := ⟨(both []).2, by trivial⟩
  exact ⟨both, fun es => ⟨fun _ => ⟨run_iff hr _ _ _, run_iff hj _ _ _⟩,
    replay_valid _ es start⟩⟩

def State.output (s : State) (finish : U32 → Result U32) : Option (Result U32) :=
  match s.payload with
  | .returned x => some (finish x)
  | _ => none

def Returns (rust js : Machine) (finish : U32 → Result U32) (value : U32 → Nat) : Prop :=
  ∀ (before after : List Action) (x : U32), (replay initial before).frame.phase = .waiting →
    let actions := before ++ (.signal x :: after)
    let t := replay initial actions
    t.frame.phase = .completed →
      Runs rust initial actions t ∧ Runs js initial actions t ∧ t.payload = .returned x ∧
      ∃ y, t.output finish = some (.ok y) ∧ y.val = value x

theorem ready_returns {rust js : Machine} {finish : U32 → Result U32} {value : U32 → Nat}
    (same : SameTraces rust js) (formula : ∀ x, ∃ y, finish x = .ok y ∧ y.val = value x) :
    Returns rust js finish value := by
  intro before after x waiting actions t done
  have splitTrace : t = replay (progress (replay initial before) (.signal x)) after := by
    change (before ++ (.signal x :: after)).foldl progress initial = _
    simp only [List.foldl_append, List.foldl_cons, replay]
  have kept : Carries x t := by
    rw [splitTrace]
    exact accepted_value _ _ _ waiting
  have returned : t.payload = .returned x := by
    rcases kept with ⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_⟩
    · rw [done] at h
      contradiction
    · exact h
    · rw [done] at h
      contradiction
  obtain ⟨y,hy,hval⟩ := formula x
  have runs := (same.2 actions).1 t
  refine ⟨runs.1.mpr rfl, runs.2.mpr rfl, returned, y, ?_, hval⟩
  unfold State.output
  rw [returned]
  exact congrArg some hy

end Receiver

macro "chars! " text:str : term => return Lean.quote text.getString.toList

end AsyncProtocol
