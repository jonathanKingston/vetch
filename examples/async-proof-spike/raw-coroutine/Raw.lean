/-!
Normal-path projection of the optimized coroutine LLBC for three closed examples.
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
  deriving DecidableEq, Repr

inductive Effect where
  | newFrame (tag : Nat) (x : Word)
  | inspect (tag : Nat)
  | save (tag : Nat) (c : Child)
  | mark (b : Bool)
  | wake
  | publish (tag : Nat)
  | reply (result : Option Word)
  | destroy (tag : Nat)
  deriving DecidableEq, Repr

inductive Site where
  | frame | child | context | waker | local (i : Nat)

inductive Access where
  | shared | mut | twoPhase

inductive V where
  | hole | dead | unit | word (x : Word) | bit (b : Bool) | tag (t : Nat)
  | frame (t : Nat) (x : Word) | child (c : Child) | reply (x : Option Word)
  | loan (a : Access) (p : Site) | pin (p : Site) | nonnull | resume

inductive Field where
  | deref | field (variant : Option Nat) (i : Nat)

abbrev Place := Nat × List Field
abbrev Registers := List (Nat × V)

structure Memory where
  locals : Registers := []
  liveCount : Nat := 0
  done : Bool := false
  frame : Option (Nat × Word) := none
  saved : Option Child := none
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
    let some (0, x) := (← get).frame | failure
    return .word x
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

def move (p : Place) : M V := do
  guard p.2.isEmpty
  let v ← fetch p.1
  put p.1 .hole
  return v

def ref (a : Access) (p : Place) : M V := do
  match a, p.2, ← fetch p.1 with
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
  | ready | pollReady | poll (body : Code) | wrappingAdd

def eval (op : Op) (operands : List (M V)) : M V := do
  let vs ← operands.mapM id
  match op, vs with
  | .frame tag, [.word x] => return .frame tag x
  | .child, [.bit b, .word x] => return .child (.once b x)
  | .resume, [.nonnull] => return .resume
  | .reply 0, [.word x] => return .reply (some x)
  | .reply 1, [] => return .reply none
  | .unit, [] => return .unit
  | .transmute, [.loan .mut .context] => return .nonnull
  | .transmute, [.nonnull] => return .loan .mut .context
  | .intoFuture, [.child c] => return .child c
  | .newUnchecked, [.loan .twoPhase .child] => return .pin .child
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
  let .frame t x ← invoke p.ctor [.word .input] | failure
  modify fun s => { s with frame := some (t, x) }
  emit (.newFrame t x)

def poll (p : Program) : Code := do
  let .reply r ← invoke p.resume [.pin .frame, .loan .mut .context] | failure
  emit (.reply r)

/-- The caller consumes its unique frame handle after successful glue.
No destructor invocation is inferred from a tag change. -/
def release (p : Program) : Code := do
  let some (t, _) := (← get).frame | failure
  let .unit ← invoke p.glue [.loan .mut .frame] | failure
  modify fun s => { s with frame := none, saved := none }
  emit (.destroy t)

def trace (p : Program) (n : Nat) : Option (List Effect) := do
  let code : Code := do
    start p
    for _ in [:n] do poll p
    release p
  let (_, s) ← code.run {}
  return s.log
end Raw
