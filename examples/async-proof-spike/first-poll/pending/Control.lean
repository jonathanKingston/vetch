import Suspend

/-!
Replay normal control flow from the two complete Charon listings. Between
the first store and tag publication, admit only the child operations below.
The model assumes Pin projections access only the initialized slot.
Lifetime markers, unwind edges and hidden aliases are outside this check.
-/
namespace FirstPoll
namespace Control

structure Cursor where
  tag : Nat := 0
  child : Option Bool := none
  localFlag : Option Bool := none
  privateSlot : Bool := false
  reads : List Nat := []
  lines : List String := []
  returned : Bool := false

abbrev Action := Bool → Bool → Cursor → Option Cursor

def enter (s : Cursor) (line : String) : Cursor :=
  { s with lines := line :: s.lines }

def run (ops : List Action) (start resume : Bool) (s : Cursor) : Option Cursor :=
  ops.foldl (fun state op => state.bind fun t =>
    if t.returned then some t else op start resume t) (some s)

def outside (s : Cursor) : Option Cursor := if s.privateSlot then none else some s

def line (text : String) : Action := fun _ _ state => do
  let s := enter state text
  match text with
  | "_11 = PendingOnce { polled: const false, value: copy _10 }" =>
    return { (← outside s) with localFlag := some false }
  | "((*_9) as variant {async}::Suspend0)._s0.1.0 = read _11" =>
    return { (← outside s) with privateSlot := true, child := s.localFlag, localFlag := none }
  | "(*_9) = {async}::Suspend0 { _0: copy x, _s0: read _11 }" =>
    return { (← outside s) with privateSlot := true, child := s.localFlag, localFlag := none, tag := 3 }
  | "_17 = copy (*_13.pointer).polled" | "_28 = copy (*_24.pointer).polled" =>
    return { s with localFlag := s.child }
  | "_14 = &mut ((*_9) as variant {async}::Suspend0)._s0.1.0"
  | "_14 = &mut ((*_9) as variant {async}::Suspend0)._s0"
  | "_13 = Pin { pointer: read _14 }" | "_13 = Pin { pointer: move _14 }"
  | "_20 = &raw mut _13" | "_19 = cast<*mut PinHelper<&'26 mut PendingOnce>>(copy _20)"
  | "_7 = Poll::Pending {  }" =>
    guard s.privateSlot
    return s
  | "(*(*_19).pointer).polled = const true" | "(*_13.pointer).polled = const true" =>
    guard s.privateSlot
    return { s with child := some true }
  | "@discriminant((*_9)) = 3" =>
    guard (s.privateSlot && s.child == some true)
    return { s with tag := 3, privateSlot := false }
  | "@discriminant((*_9)) = 1" | "(*_9) = {async}::Returned { _0: copy x }" =>
    return { (← outside s) with tag := 1 }
  | "_2 = @discriminant((*_1))" =>
    return { (← outside s) with reads := s.tag :: s.reads }
  | "return" => return { (← outside s) with returned := true }
  | _ => outside s

def branch (text : String) (yes no : List Action) : Action := fun start resume state => do
  let s := enter state text
  let take ← match text with
    | "if copy start {" => if s.privateSlot then none else some start
    | "if copy resume {" => if s.privateSlot then none else some resume
    | "if move _17 {" => if s.privateSlot then s.localFlag else none
    | "if move _28 {" => if s.privateSlot then none else s.localFlag
    | _ => none
  let s := { s with localFlag := none }
  if take then run yes start resume s
  else run no start resume (enter s "} else {")

def dispatch (text : String) (arms : List (String × List Action)) : Action :=
  fun start resume state => do
    let s ← outside (enter state text)
    let (label, next) ← match text with
      | "match (*_9) {" => do
        let armText ← match s.tag with
          | 0 => some "{async}::Unresumed => {"
          | 3 => some "{async}::Suspend0 => {"
          | _ => none
        pure (armText, { s with reads := s.tag :: s.reads })
      | "switch move _2 {" => do
        let saved ← s.reads.head?
        let armText := match saved with | 0 => "0u32 => {" | 3 => "3u32 => {" | _ => "_ => {"
        pure (armText, s)
      | _ => none
    let (_, ops) ← arms.find? (fun (row : String × List Action) => row.1 == label)
    run ops start resume (enter next label)

def drop (text : String) (ops : List Action) : Action := fun start resume state => do
  let s ← run ops start resume (← outside (enter state text))
  guard s.returned
  return { s with returned := false }

def blocked : Action := fun _ _ _ => none

def replay (ops : List Action) (start resume : Bool) : Option (List Nat × List String) := do
  let s ← run ops start resume {}
  guard (s.returned && !s.privateSlot)
  return (s.reads.reverse, s.lines.reverse)

-- Each normal path reads the tag at each frame match and at the final drop.
def visible : Stop → List Nat
  | .before => [0]
  | .once => [0, 3]
  | .twice => [0, 3, 1]

structure CheckedPath (stop : Stop) where
  ops : List Block
  source : List Action
  faithful : ∀ start resume, choose start resume = stop →
    replay source start resume = some (visible stop, ops.flatMap Block.lines)

-- Reject a premature read, resume decision, cleanup or return independently
-- of the incoming tag, child, caller and continuation.
theorem unpublished (a b : Bool) (c : Cursor) (ops : List Action) (text : String)
    (arms : List (String × List Action)) :
    let s := { c with privateSlot := true }
    line "_2 = @discriminant((*_1))" a b s = none ∧
    dispatch text arms a b s = none ∧
    branch "if copy resume {" ops ops a b s = none ∧
    drop text ops a b s = none ∧ line "return" a b s = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Test the same source trees as the positive replay. Each edit either
-- inserts an operation just after the store or omits one state transition.
inductive Fault where
  | tagRead | cleanup | earlyReturn | observer | noMark | noPublication

noncomputable def edited (fault : Fault) (text : String) : Action := fun a b s => do
  let t ← line text a b s
  if !s.privateSlot && t.privateSlot then
    match fault with
    | .tagRead => line "_2 = @discriminant((*_1))" a b t
    | .cleanup => drop "early cleanup" [line "return"] a b t
    | .earlyReturn => line "return" a b t
    | .observer => line "observe_frame()" a b t
    | _ => some t
  else
    match fault with
    | .noMark => if s.privateSlot && s.child != t.child then some s else some t
    | .noPublication => if s.privateSlot && !t.privateSlot then some s else some t
    | _ => some t

end Control
end FirstPoll
