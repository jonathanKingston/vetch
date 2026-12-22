/-!
Normal-path projection of the optimized coroutine LLBC for the closed examples.
The input language follows the actual register numbers, place projections, branch
operands and calls. Unknown or uninitialized operations get stuck. No substitution
of a poll, a frame tag, a child constructor, or a user Future method is allowed.
This is a logical slot model under rustc's aliasing and pinning guarantees, not
a model of representation, provenance, or unwind. See README.md.
-/
namespace Raw

inductive Word where
  | input | lit (n : Nat) | add (x y : Word)
  deriving DecidableEq, Repr

inductive Child where
  | once (marked : Bool) (x : Word)
  | ready (x : Word)
  | taken
  | receiver (id : Nat)
  deriving DecidableEq, Repr

/-- Captures are moved out of their original slot exactly once. -/
inductive Captured where
  | word (x : Word)
  | channels (owners : List (Option Nat))

inductive Effect where
  | newFrame (tag : Nat) (x : Word)
  | received (tag : Nat) (ids : List Nat)
  | ask (id : Nat) (result : Option Word)
  | dropCall (id : Nat)
  | inspect (tag : Nat)
  | save (tag : Nat) (c : Child)
  | mark (b : Bool)
  | wake
  | publish (tag : Nat)
  | reply (result : Option Word)
  | destroy (tag : Nat)
  deriving DecidableEq, Repr

abbrev Address := Nat × Nat

inductive Site where
  | frame | child | context | waker | local (i : Nat) | slot (addr : Address)

inductive Access where
  | shared | mut | twoPhase

inductive V where
  | hole | dead | unit | word (x : Word) | bit (b : Bool) | tag (t : Nat)
  | frame (t : Nat) (x : Captured) | child (c : Child) | reply (x : Option Word)
  | loan (a : Access) (p : Site) | pin (p : Site) | nonnull | resume

inductive Field where
  | deref | field (variant : Option Nat) (i : Nat)

abbrev Place := Nat × List Field
abbrev Registers := List (Nat × V)

structure Memory where
  locals : Registers := []
  liveCount : Nat := 0
  done : Bool := false
  frame : Option (Nat × Captured) := none
  saved : Option Child := none
  fields : List (Address × V) := []
  pinned : List Address := []
  answers : List (Nat × Option Word) := []
  log : List Effect := []

abbrev M := StateT Memory Option
abbrev Code := M Unit

def emit (e : Effect) : Code := modify fun s => { s with log := s.log ++ [e] }

def cell (i : Nat) : M V := do
  return ((← get).locals.lookup i).getD .dead

def fetch (i : Nat) : M V := do
  match ← cell i with
  | .dead | .hole => failure
  | v => return v

def put (i : Nat) (v : V) : Code :=
  modify fun s => { s with locals := (i, v) :: s.locals }

def live (i : Nat) : Code := do
  let .dead ← cell i | failure
  put i .hole
  modify fun s => { s with liveCount := s.liveCount + 1 }

def nonOwner (i : Nat) : Code := do
  match ← cell i with
  | .dead | .child _ | .frame .. => failure
  | _ => return ()

def dead (i : Nat) : Code := do
  nonOwner i
  put i .dead
  modify fun s => { s with liveCount := s.liveCount - 1 }

/-- The two frame layouts have different saved fields. Use the actual
variant and field numbers while the outer tag can still be Unresumed. -/
def address (p : Place) : M Address := do
  let [.deref, .field (some tag) i, .field none 1, .field none 0] := p.2 | failure
  let .loan .mut .frame ← fetch p.1 | failure
  let some (_, .channels slots) := (← get).frame | failure
  let allowed := if slots.length == 1 then [(3,1)] else [(3,2),(3,3),(4,2),(4,3),(4,4)]
  guard (allowed.contains (tag, i))
  return (tag, i)

def fieldAt (a : Address) : M V := do
  let some v := (← get).fields.lookup a | failure
  return v

def saveAt (p : Place) (v : V) : Code := do
  let a ← address p
  match a, v with
  | (4, 4), .bit _ | (4, 2), .word _ => pure ()
  | (3, 1), .child (.receiver _) | (3, 2), .child (.receiver _)
  | (3, 3), .child (.receiver _) | (4, 3), .child (.receiver _) =>
    guard ((← get).fields.lookup a).isNone
    guard (!(← get).pinned.contains a)
  | _, _ => failure
  modify fun s => { s with fields := (a, v) :: s.fields }

def readAt (p : Place) : M V := do
  let v ← fetch p.1
  match p.2, v with
  | [], v => return v
  | [.field none 0], .pin q => return .loan .mut q
  | [.field none 0], .resume => return .nonnull
  | [.field (some 0) 0], .reply (some x) => return .word x
  | [.deref], .loan .mut .frame =>
    let some (t, x) := (← get).frame | failure
    return .frame t x
  | [.deref, .field (some 0) 0], .loan .mut .frame =>
    let some (0, .word x) := (← get).frame | failure
    return .word x
  | [.deref, .field (some 4) _, .field none 1, .field none 0], .loan .mut .frame =>
    fieldAt (← address p)
  | [.deref, .field none i], .loan .shared .child =>
    let some (.once b x) := (← get).saved | failure
    match i with
    | 0 => return .bit b
    | 1 => return .word x
    | _ => failure
  | _, _ => failure

def copy (p : Place) : M V := do
  let v ← readAt p
  match v with
  | .word _ | .bit _ | .resume | .nonnull => return v
  | _ => failure

def readPin (p : Place) : M V := do
  let [.field none 0] := p.2 | failure
  let .loan .mut .frame ← readAt p | failure
  return .loan .mut .frame

def takeCapture (p : Place) : M Nat := do
  let [.deref, .field (some 0) i] := p.2 | failure
  let .loan .mut .frame ← fetch p.1 | failure
  let some (0, .channels slots) := (← get).frame | failure
  let some (some channel) := slots[i]? | failure
  modify fun s => { s with frame := some (0, .channels (slots.set i none)) }
  return channel

def consume (p : Place) (dropping : Bool) : M Nat := do
  if let [.deref, .field (some 0) _] := p.2 then return ← takeCapture p
  let a ← address p
  guard (dropping || !(← get).pinned.contains a)
  let .child (.receiver channel) ← fieldAt a | failure
  modify fun s => { s with fields := s.fields.filter (·.1 != a) }
  return channel

def move (p : Place) : M V := do
  if p.2.isEmpty then
    let v ← fetch p.1
    put p.1 .hole
    return v
  return .child (.receiver (← consume p false))

/-- A precise call of the external Receiver destructor. Clearing the logical
owner records consumption, without claiming to move a pinned value. -/
def dropAt (p : Place) : Code := do
  emit (.dropCall (← consume p true))

def ref (a : Access) (p : Place) : M V := do
  if let some (_, .channels _) := (← get).frame then
    if let [.deref, .field (some _) _, .field none 1, .field none 0] := p.2 then
      let .mut := a | failure
      let key ← address p
      let .child (.receiver _) ← fieldAt key | failure
      return .loan .mut (.slot key)
  match a, p.2, ← fetch p.1 with
  | .twoPhase, [.deref], .loan .mut (.slot key) => return .loan .twoPhase (.slot key)
  | .mut, [.deref, .field (some 3) 1, .field none 1, .field none 0], .loan .mut .frame =>
    guard (← get).saved.isSome
    return .loan .mut .child
  | .twoPhase, [.deref], .loan .mut .child => return .loan .twoPhase .child
  | .twoPhase, [.deref], .loan .mut .context => return .loan .twoPhase .context
  | .shared, [.deref], .loan .twoPhase .context => return .loan .shared .context
  | .shared, [.deref], .loan .shared .waker => return .loan .shared .waker
  | .shared, [], .pin .child | .mut, [], .pin .child => return .loan a (.local p.1)
  | _, _, _ => failure

def assign (p : Place) (rhs : M V) : Code := do
  let v ← rhs
  if let some (_, .channels _) := (← get).frame then
    if !p.2.isEmpty then return ← saveAt p v
  match p.2 with
  | [] =>
    nonOwner p.1
    put p.1 v
  | [.deref, .field (some 3) 1, .field none 1, .field none 0] =>
    let .loan .mut .frame ← fetch p.1 | failure
    let .child c := v | failure
    let some (0, _) := (← get).frame | failure
    guard (← get).saved.isNone
    modify fun s => { s with saved := some c }
    emit (.save 0 c)
  | [.deref, .field none 0] =>
    let .loan .mut .child ← fetch p.1 | failure
    let some (.once _ x) := (← get).saved | failure
    let .bit b := v | failure
    modify fun s => { s with saved := some (.once b x) }
    emit (.mark b)
  | _ => failure

def setTag (p : Place) (tag : Nat) : Code := do
  let [.deref] := p.2 | failure
  let .frame _ x ← readAt p | failure
  modify fun s => { s with frame := some (tag, x) }
  emit (.publish tag)

def tagOf (p : Place) : M V := do
  match ← readAt p with
  | .frame t _ =>
    emit (.inspect t)
    return .tag t
  | .reply none => return .tag 1
  | .reply (some _) => return .tag 0
  | _ => failure

def finish : Code := modify fun s => { s with done := true }

def block (code : List Code) : Code := do
  for stmt in code do
    if (← get).done then break
    stmt

def branch (key : M V) (targets : List (Nat × Nat)) (otherwise : Option Nat)
    (arms : List Code) : Code := do
  let k ← match ← key with
    | .tag t => pure t
    | .bit b => pure b.toNat
    | _ => failure
  let some i := targets.lookup k <|> otherwise | failure
  let some arm := arms[i]? | failure
  arm

def invoke (body : Code) (args : List V) : M V := do
  let s ← get
  let locals := args.zipIdx 1 |>.map fun (v, i) => (i, v)
  set { s with locals := locals, liveCount := args.length, done := false }
  body
  guard (← get).done
  guard ((← get).liveCount == 1)  -- only the return slot remains
  let v ← fetch 0
  modify fun next => { next with locals := s.locals, liveCount := s.liveCount, done := s.done }
  return v

inductive Op where
  | frame (tag : Nat) | child | resume | reply (tag : Nat) | unit
  | transmute | intoFuture | newUnchecked | deref | derefMut | waker | wakeByRef
  | ready | pollReady | pollReceiver | poll (body : Code) | wrappingAdd

def eval (op : Op) (operands : List (M V)) : M V := do
  let vs ← operands.mapM id
  match op, vs with
  | .frame tag, [.word x] => return .frame tag (.word x)
  | .frame tag, [.child (.receiver a)] => return .frame tag (.channels [some a])
  | .frame tag, [.child (.receiver a), .child (.receiver b)] =>
    return .frame tag (.channels [some a, some b])
  | .child, [.bit b, .word x] => return .child (.once b x)
  | .resume, [.nonnull] => return .resume
  | .reply 0, [.word x] => return .reply (some x)
  | .reply 1, [] => return .reply none
  | .unit, [] => return .unit
  | .transmute, [.loan .mut .context] => return .nonnull
  | .transmute, [.nonnull] => return .loan .mut .context
  | .intoFuture, [.child c] => return .child c
  | .newUnchecked, [.loan .twoPhase .child] => return .pin .child
  | .newUnchecked, [.loan .twoPhase (.slot key)] =>
    modify fun s => { s with pinned := s.pinned.insert key }
    return .pin (.slot key)
  | .pollReceiver, [.pin (.slot key), .loan .twoPhase .context] =>
    let .child (.receiver channel) ← fieldAt key | failure
    let (expected, response) :: rest := (← get).answers | failure
    guard (channel == expected)
    modify fun s => { s with answers := rest }
    emit (.ask channel response)
    return .reply response
  | .deref, [.loan .shared (.local i)] =>
    let .pin .child ← fetch i | failure
    return .loan .shared .child
  | .derefMut, [.loan .mut (.local i)] =>
    let .pin .child ← fetch i | failure
    return .loan .mut .child
  | .waker, [.loan .shared .context] => return .loan .shared .waker
  | .wakeByRef, [.loan .shared .waker] =>
    emit .wake
    return .unit
  | .ready, [.word x] => return .child (.ready x)
  | .pollReady, [.pin .child, .loan .twoPhase .context] =>
    let some (.ready x) := (← get).saved | failure
    modify fun s => { s with saved := some .taken }
    return .reply (some x)
  | .poll body, [.pin .child, .loan .twoPhase .context] => invoke body vs
  | .wrappingAdd, [.word x, .word y] => return .word (.add x y)
  | _, _ => failure

structure Program where
  ctor : Code
  resume : Code
  glue : Code

def start (p : Program) : Code := do
  let .frame t (.word x) ← invoke p.ctor [.word .input] | failure
  modify fun s => { s with frame := some (t, .word x) }
  emit (.newFrame t x)

def capture (p : Program) (ids : List Nat) : Code := do
  let .frame t (.channels slots) ← invoke p.ctor (ids.map fun i => .child (.receiver i)) | failure
  let some names := slots.mapM id | failure
  modify fun s => { s with frame := some (t, .channels slots) }
  emit (.received t names)

def poll (p : Program) : Code := do
  let .reply r ← invoke p.resume [.pin .frame, .loan .mut .context] | failure
  emit (.reply r)

/-- The caller consumes its unique frame handle after successful glue.
No destructor invocation is inferred from a tag change. -/
def release (p : Program) : Code := do
  let some (t, _) := (← get).frame | failure
  let .unit ← invoke p.glue [.loan .mut .frame] | failure
  let some (_, held) := (← get).frame | failure
  if let .channels slots := held then
    guard (slots.all Option.isNone)
    guard (← get).saved.isNone
    for (_, v) in (← get).fields do
      if let .child _ := v then failure
  modify fun s => { s with frame := none, saved := none, fields := [], pinned := [] }
  emit (.destroy t)

def trace (p : Program) (n : Nat) : Option (List Effect) := do
  let code : Code := do
    start p
    for _ in [:n] do poll p
    release p
  let (_, s) ← code.run {}
  return s.log
end Raw
