import Raw

/-!
The separately compiled Receiver methods are opaque. The caller supplies
each actual nested poll response, in order and by receiver identity.
The statements below constrain the parent, including the generated cleanup.
-/
namespace Raw

abbrev Boundary := Option (Memory × List Effect)

/-- A transition uses exactly the given external answers. Retain the whole
memory across transitions and return the effects of this transition alone. -/
def runFrom (prev : Boundary) (op : Code) (answers : List (Nat × Option Word)) : Boundary := do
  let (s, _) ← prev
  let (_, t) ← op.run { s with answers }
  guard t.answers.isEmpty
  return ({ t with log := [] }, t.log)

def seen (s : Boundary) : Option (List Effect) := s.map Prod.snd

def opened (p : Program) (ids : List Nat) := runFrom (some ({}, [])) (capture p ids) []
def closed (tag : Nat) (owners : List Nat) : Boundary :=
  some ({}, [.inspect tag] ++ owners.map Effect.dropCall ++ [.destroy tag])

/-- Disposing the frame a second time is blocked independently of the glue. -/
theorem singleRelease (p : Program) (t : Nat) (ids : List Nat) :
    runFrom (closed t ids) (release p) [] = none := by rfl'

def firstWait (p : Program) (ids : List Nat) :=
  runFrom (opened p ids) (poll p) [(0, none)]

def secondWait (p : Program) (x : Word) :=
  runFrom (firstWait p [0, 1]) (poll p) [(0, some x), (1, none)]

/-- Repolling may replace an external registration. If the reply stays
Pending, the *entire parent* stays fixed, including ownership and pins. -/
def Waiting (p : Program) (s : Boundary) (channel tag : Nat) (ids : List Nat) : Prop :=
  runFrom s (release p) [] = closed tag ids ∧
  runFrom s (poll p) [(channel, none)] =
    s.map fun (m, _) => (m, [.inspect tag, .ask channel none, .publish tag, .reply none])

def Began (p : Program) (ids : List Nat) : Prop :=
  seen (opened p ids) = some [.received 0 ids] ∧
  runFrom (opened p ids) (release p) [] = closed 0 ids ∧
  seen (firstWait p ids) = some [.inspect 0, .ask 0 none, .publish 3, .reply none] ∧
  Waiting p (firstWait p ids) 0 3 ids

def Completes (p : Program) (s : Boundary) (channel tag : Nat) (x result : Word) : Prop :=
  let done := runFrom s (poll p) [(channel, some x)]
  seen done = some [.inspect tag, .ask channel (some x), .dropCall channel,
    .publish 1, .reply (some result)] ∧
  runFrom done (release p) [] = closed 1 []

def OneReceiver (p : Program) : Prop :=
  Began p [0] ∧ ∀ x, Completes p (firstWait p [0]) 0 3 x (.add x (.lit 1))

def TwoReceivers (p : Program) : Prop :=
  Began p [0, 1] ∧ ∀ x,
    seen (secondWait p x) = some [.inspect 3, .ask 0 (some x), .dropCall 0, .ask 1 none,
      .publish 4, .reply none] ∧
    Waiting p (secondWait p x) 1 4 [1] ∧
    ∀ y, Completes p (secondWait p x) 1 4 y (.add x y)

end Raw
