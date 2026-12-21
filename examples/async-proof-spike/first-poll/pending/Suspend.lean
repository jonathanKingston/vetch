import Model.Funs
open Aeneas Aeneas.Std
namespace Verification
def nextWord (x : U32) : U32 :=
  ⟨⟨⟨(x.val + 1) % 4294967296, Nat.mod_lt _ (by decide)⟩⟩⟩

def expected (x : U32) (start resume : Bool) : observe.subject.Trace :=
  if start then
    if resume then .Twice .Pending (.Ready (nextWord x))
    else .Once .Pending
  else .Before

theorem driver_correct (x : U32) (start resume : Bool) :
    observe.subject.drive x start resume = .ok (expected x start resume) := by
  cases start <;> cases resume <;> first
  | rfl
  | exact bind_ok (nextWord x) (fun y => Result.ok (observe.subject.Trace.Twice .Pending (.Ready y)))

theorem observer_correct (x : U32) (start resume : Bool) :
    observe.observe x start resume = .ok (expected x start resume) := by
  exact driver_correct x start resume

theorem both_polls (x : U32) :
    (∀ resume, observe.observe x false resume = .ok .Before) ∧
    observe.observe x true false = .ok (.Once .Pending) ∧
    observe.observe x true true = .ok (.Twice .Pending (.Ready (nextWord x))) :=
  ⟨fun r => observer_correct x false r, observer_correct x true false, observer_correct x true true⟩

#print axioms Verification.nextWord
#print axioms observe.subject.drive
#print axioms observe.observe
#print axioms Verification.driver_correct
#print axioms Verification.observer_correct
#print axioms Verification.both_polls
end Verification

/-!
A partial interpreter for the three successful stop paths of this exact driver.
Each block pairs one straight-line group of printed instructions with its effect.
A missing slot, wrong discriminant, wrong branch, or repeated drop cannot advance.
The original initializes the child before publishing tag 3. The Aeneas view
constructs Suspend0 earlier. No external code observes that temporary difference.
Pin and PinHelper preserve the sole live pointer. Drop does not unwind.
-/
namespace FirstPoll
open Aeneas Aeneas.Std
open observe.subject
abbrev Child := original.PendingOnce
abbrev Poll := observe.core.task.poll.Poll U32

inductive Stop where | before | once | twice
def choose (start resume : Bool) : Stop :=
  if start then (if resume then .twice else .once) else .before
def Stop.tag : Stop → Nat | .before => 0 | .once => 3 | .twice => 1

inductive Stage where
  | start
  | fresh (capture : U32)
  | localChild (capture : U32) (child : Child)
  | stored (tag : Nat) (capture : U32) (child : Child)
  | loan (tag : Nat) (capture : U32) (child : Child)
  | marked (tag : Nat) (capture : U32) (child : Child)
  | waiting (tag : Nat) (capture : U32) (child : Child) (first : Poll)
  | resumed (capture : U32) (child : Child) (first : Poll)
  | answer (capture : U32) (first second : Poll)
  | result (tag : Nat) (capture : U32) (trace : Trace)
  | dropped (tag : Nat) (capture : U32) (trace : Trace)
  | done (tag : Nat) (capture : U32) (trace : Trace)

structure Block where
  lines : List String
  exec : U32 → Bool → Bool → Stage → Option Stage

namespace Block
def capture : Block :=
  ⟨["_4 = {async}::Unresumed { _0: copy x }", "if copy start {"],
    fun x _ _ => fun | .start => some (.fresh x) | _ => none⟩

def before : Block :=
  ⟨["} else {", "_0 = Trace::Before {  }"],
    fun _ start _ => fun
      | .fresh c => if start then none else some (.result 0 c .Before)
      | _ => none⟩

def enter : Block :=
  ⟨["_6 = move _4", "_5 = PinMacroHelper { value: move _6 }", "_9 = &mut _5.value",
    "match (*_9) {", "{async}::Unresumed => {", "_10 = copy ((*_9) as variant {async}::Unresumed)._0",
    "_11 = PendingOnce { polled: const false, value: copy _10 }"],
    fun _ start _ => fun
      | .fresh c => if start then some (.localChild c ⟨false, c⟩) else none
      | _ => none⟩

def save (view : Bool) : Block :=
  ⟨[if view then "(*_9) = {async}::Suspend0 { _0: copy x, _s0: read _11 }"
    else "((*_9) as variant {async}::Suspend0)._s0.1.0 = read _11"],
    fun x _ _ => fun
      | .localChild c f => some (if view then .stored 3 x f else .stored 0 c f)
      | _ => none⟩

def pin (view : Bool) : Block :=
  ⟨(if view then ["_14 = &mut ((*_9) as variant {async}::Suspend0)._s0", "_13 = Pin { pointer: move _14 }"]
    else ["_14 = &mut ((*_9) as variant {async}::Suspend0)._s0.1.0", "_13 = Pin { pointer: read _14 }"]) ++
    ["_17 = copy (*_13.pointer).polled", "if move _17 {", "} else {"],
    fun _ _ _ => fun
      | .stored tag c f =>
        if tag == (if view then 3 else 0) && !f.polled then some (.loan tag c f) else none
      | _ => none⟩

def mark (view : Bool) : Block :=
  ⟨if view then ["(*_13.pointer).polled = const true"]
   else ["_20 = &raw mut _13", "_19 = cast<*mut PinHelper<&'26 mut PendingOnce>>(copy _20)",
         "(*(*_19).pointer).polled = const true"],
    fun _ _ _ => fun
      | .loan tag c f => some (.marked tag c { f with polled := true })
      | _ => none⟩

def suspend : Block :=
  ⟨["_7 = Poll::Pending {  }", "@discriminant((*_9)) = 3", "if copy resume {"],
    fun _ _ _ => fun | .marked _ c f => some (.waiting 3 c f .Pending) | _ => none⟩

def once : Block :=
  ⟨["} else {", "_0 = Trace::Once { _0: move _7 }"],
    fun _ _ resume => fun
      | .waiting t c _ p => if resume then none else some (.result t c (.Once p))
      | _ => none⟩

def reenter (view : Bool) : Block :=
  ⟨["match (*_9) {", "{async}::Suspend0 => {"] ++
    (if view then ["_25 = &mut ((*_9) as variant {async}::Suspend0)._s0", "_24 = Pin { pointer: move _25 }"]
     else ["_25 = &mut ((*_9) as variant {async}::Suspend0)._s0.1.0", "_24 = Pin { pointer: read _25 }"]),
    fun _ _ resume => fun
      | .waiting 3 c f p => if resume then some (.resumed c f p) else none
      | _ => none⟩

def answer : Block :=
  ⟨["_28 = copy (*_24.pointer).polled", "if move _28 {", "_29 = copy (*_24.pointer).value",
    "_23 = Poll::Ready { _0: move _29 }", "_26 = copy (_23 as variant Poll::Ready)._0",
    "_27 = copy _26 wrap.+ const 1u32", "_8 = Poll::Ready { _0: move _27 }"],
    fun _ _ _ => fun
      | .resumed c f p =>
        if f.polled then some (.answer c p (.Ready (U32.wrapping_add f.value 1#u32))) else none
      | _ => none⟩

def twice (view : Bool) : Block :=
  ⟨[if view then "(*_9) = {async}::Returned { _0: copy x }" else "@discriminant((*_9)) = 1",
    "_0 = Trace::Twice { _0: move _7, _1: move _8 }"],
    fun x _ _ => fun
      | .answer c p q => some (.result 1 (if view then x else c) (.Twice p q))
      | _ => none⟩

def release (stop : Stop) : Block :=
  let call := match stop with
    | .before => ["drop[impl_Destruct_for_async::drop_glue<'21>] _4"]
    | .once => ["drop[impl_Destruct_for_PinMacroHelper::drop_glue<'34, {async}>] _5"]
    | .twice => ["drop[impl_Destruct_for_PinMacroHelper::drop_glue<'46, {async}>] _5"]
  let forward := ["drop[{built_in impl Destruct for T}::drop_glue<'2>] (*_1).value"]
  let arm := match stop with | .before => "0u32 => {" | .once => "3u32 => {" | .twice => "_ => {"
  ⟨call ++ (if stop.tag == 0 then [] else forward) ++
    ["_2 = @discriminant((*_1))", "_0 = ()", "switch move _2 {", arm, "return"] ++
    (if stop.tag == 0 then [] else ["_0 = ()", "return"]),
    fun _ _ _ => fun
      | .result tag c tr => if tag == stop.tag then some (.dropped tag c tr) else none
      | _ => none⟩

def finish : Block :=
  ⟨["return"], fun _ _ _ => fun | .dropped tag c tr => some (.done tag c tr) | _ => none⟩
end Block

def initial (view : Bool) : List Block :=
  [.capture, .enter, .save view, .pin view, .mark view, .suspend]
def body (view : Bool) (stop : Stop) : List Block :=
  let actions : List Block := match stop with
    | .before => [.capture, .before]
    | .once => initial view ++ [.once]
    | .twice => initial view ++ [.reenter view, .answer, .twice view]
  actions ++ [.release stop, .finish]

structure Projection where
  ops : List Block
  statements : List String
  faithful : ops.flatMap Block.lines = statements

def run (x : U32) (start resume : Bool) (ops : List Block) : Option Stage :=
  ops.foldl (fun state op => state.bind (op.exec x start resume)) (some .start)

theorem saved_child (x : U32) (resume view : Bool) :
    run x true resume (initial view) = some (.waiting 3 x ⟨true, x⟩ .Pending) := by
  cases view <;> rfl

example (x : U32) :
    (Block.pin false).exec x true true (.stored 1 x ⟨false, x⟩) = none ∧
    (Block.reenter false).exec x true true (.waiting 0 x ⟨true, x⟩ .Pending) = none ∧
    Block.answer.exec x true true (.resumed x ⟨false, x⟩ .Pending) = none ∧
    (Block.release .once).exec x true false (.dropped 3 x (.Once .Pending)) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- If a poll changed the captured word, rebuilding from x would be unsound.
example (x c : U32) (changed : c ≠ x) :
    (Block.twice false).exec x true true (.answer c .Pending (.Ready x)) ≠
    (Block.twice true).exec x true true (.answer c .Pending (.Ready x)) := by
  simp [Block.twice, changed]

#print axioms saved_child
end FirstPoll
