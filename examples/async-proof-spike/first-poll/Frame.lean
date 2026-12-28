import Aeneas.Std.Scalar.Notations
import Aeneas.Std.Scalar.WrappingOps.Add

/-!
A typed machine for the exact normal-path Charon statements of two first
polls. The slot is linear. A child can be read only after initialization,
taken only after clearing, and followed by one successful frame drop.
We assume PinHelper preserves the sole pointer, disjoint storage for the
captured word, and nonthrowing standard drop. No address escapes.
-/

namespace FirstPoll
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

inductive Location where | localCell | savedCell
inductive Stage where
  | start
  | frame (capture : U32)
  | owned (capture : U32)
  | borrowed (capture : U32)
  | matching (capture : U32)
  | fresh (capture : U32)
  | loaded (capture : U32) (x : U32)
  | someWord (capture : U32) (cell : Option U32)
  | child (capture : U32) (atCell : Location) (cell : Option U32)
  | loan (capture : U32) (cell : Option U32)
  | pinned (capture : U32) (cell : Option U32)
  | pointer (capture : U32) (cell : Option U32)
  | helper (capture : U32) (cell : Option U32)
  | access (capture : U32) (atCell : Location) (cell : Option U32)
  | read (capture : U32) (atCell : Location) (cell copy : Option U32)
  | test (capture : U32) (copy : Option U32)
  | present (capture : U32) (y : U32)
  | payload (capture : U32) (x : U32)
  | local6 (capture : U32) (x : U32)
  | local9 (capture : U32) (x : U32)
  | output (capture : U32) (y : U32)
  | returned (capture y : U32)
  | dropped (capture y : U32)
  | done (capture y : U32)

structure Op where
  print : String
  exec : U32 → Nat → Stage → Option Stage

namespace Op
def capture : Op := ⟨"_3 = {async}::Unresumed { _0: copy x }",
  fun x _ => fun | .start => some (.frame x) | _ => none⟩
def own : Op := ⟨"_2 = PinMacroHelper { value: move _3 }",
  fun _ _ => fun | .frame c => some (.owned c) | _ => none⟩
def frameRef : Op := ⟨"_4 = &mut _2.value",
  fun _ _ => fun | .owned c => some (.borrowed c) | _ => none⟩
def matchFrame : Op := ⟨"match (*_4) {",
  fun _ _ => fun | .borrowed c => some (.matching c) | _ => none⟩
def unresumed : Op := ⟨"{async}::Unresumed => {",
  fun _ _ => fun | .matching c => some (.fresh c) | _ => none⟩
def load : Op := ⟨"_5 = copy ((*_4) as variant {async}::Unresumed)._0",
  fun _ _ => fun | .fresh c => some (.loaded c c) | _ => none⟩
def someValue : Op := ⟨"_16 = Option::Some { _0: copy _5 }",
  fun _ _ => fun | .loaded c v => some (.someWord c (some v)) | _ => none⟩
def ready : Op := ⟨"_6 = Ready { _0: move _16 }",
  fun _ _ => fun | .someWord c v => some (.child c .localCell v) | _ => none⟩
def save : Op := ⟨"((*_4) as variant {async}::Suspend0)._s0.1.0 = read _6",
  fun _ _ => fun | .child c .localCell v => some (.child c .savedCell v) | _ => none⟩
def childRef : Op := ⟨"_8 = &mut ((*_4) as variant {async}::Suspend0)._s0.1.0",
  fun _ _ => fun | .child c .savedCell v => some (.loan c v) | _ => none⟩
def pin : Op := ⟨"_7 = Pin { pointer: read _8 }",
  fun _ _ => fun | .loan c v => some (.pinned c v) | _ => none⟩
def pointer : Op := ⟨"_14 = &raw mut _7",
  fun _ _ => fun | .pinned c v => some (.pointer c v) | _ => none⟩
def castHelper : Op := ⟨"_13 = cast<*mut PinHelper<&'13 mut Ready<u32>>>(copy _14)",
  fun _ _ => fun | .pointer c v => some (.helper c v) | _ => none⟩
def project : Op := ⟨"_12 = noretag read (*_13).pointer",
  fun _ _ => fun | .helper c v => some (.access c .savedCell v) | _ => none⟩
def localRef : Op := ⟨"_12 = &mut _6",
  fun _ _ => fun | .child c .localCell v => some (.access c .localCell v) | _ => none⟩
def read : Op := ⟨"_11 = copy (*_12)._0",
  fun _ _ => fun | .access c l v => some (.read c l v v) | _ => none⟩
def clear : Op := ⟨"(*_12)._0 = Option::None {  }",
  fun _ _ => fun | .read c l (some _) copy => some (.read c l none copy) | _ => none⟩
def matchOption : Op := ⟨"match _11 {",
  fun _ _ => fun | .read c _ none copy => some (.test c copy) | _ => none⟩
def isSome : Op := ⟨"Option::Some => {",
  fun _ _ => fun | .test c (some v) => some (.present c v) | _ => none⟩
def take : Op := ⟨"_10 = move (_11 as variant Option::Some)._0",
  fun _ _ => fun | .present c v => some (.payload c v) | _ => none⟩
def add6 : Op := ⟨"_6 = copy _5 wrap.+ const 1u32",
  fun _ _ => fun | .loaded c v => some (.local6 c (U32.wrapping_add v 1#u32)) | _ => none⟩
def add9 : Op := ⟨"_9 = copy _10 wrap.+ const 1u32",
  fun _ _ => fun | .payload c v => some (.local9 c (U32.wrapping_add v 1#u32)) | _ => none⟩
def answer6 : Op := ⟨"_0 = Poll::Ready { _0: move _6 }",
  fun _ _ => fun | .local6 c v => some (.output c v) | _ => none⟩
def answer9 : Op := ⟨"_0 = Poll::Ready { _0: move _9 }",
  fun _ _ => fun | .local9 c v => some (.output c v) | _ => none⟩
def setTag : Op := ⟨"@discriminant((*_4)) = 1",
  fun _ offset => fun
    | .output c v => if 4 ≤ offset then some (.returned c v) else none
    | _ => none⟩
def returned : Op := ⟨"(*_4) = {async}::Returned { _0: copy x }",
  fun x _ => fun | .output _ v => some (.returned x v) | _ => none⟩
def drop2 : Op := ⟨"drop[drop_glue<'2, {async}>] _2",
  fun _ _ => fun | .returned c v => some (.dropped c v) | _ => none⟩
def drop28 : Op := ⟨"drop[drop_glue<'28, {async}>] _2",
  fun _ _ => fun | .returned c v => some (.dropped c v) | _ => none⟩
def finish : Op := ⟨"return",
  fun _ _ => fun | .dropped c v => some (.done c v) | _ => none⟩
end Op

/-- The selected Charon statements are stored alongside their exact checked interpretation. -/
structure Projection where
  ops : List Op
  statements : List String
  faithful : ops.map Op.print = statements

def saved : List Op := [.save, .childRef, .pin, .pointer, .castHelper, .project]
def clear : List Op := [.read, .clear, .matchOption]

def body (child rewritten : Bool) : List Op :=
  [.capture, .own, .frameRef, .matchFrame, .unresumed, .load] ++
  (if child then [.someValue, .ready] ++ (if rewritten then [.localRef] else saved) ++
     clear ++ [.isSome, .take, .add9, .answer9]
   else [.add6, .answer6]) ++
  [if rewritten then .returned else .setTag, if child then .drop28 else .drop2, .finish]

def run (x : U32) (offset : Nat) (s : Stage) (ops : List Op) : Option Stage :=
  ops.foldl (fun state op => state.bind (op.exec x offset)) (some s)

theorem preserve_capture (x v : U32) (offset : Nat) (sep : 4 ≤ offset) (tail : List Op) :
    run x offset (.output x v) (.setTag :: tail) =
    run x offset (.output x v) (.returned :: tail) := by
  simp [run, Op.setTag, Op.returned, sep]

theorem consume_locally (x v : U32) (offset : Nat) (tail : List Op) :
    run x offset (.child x .localCell (some v)) (saved ++ clear ++ tail) =
    run x offset (.child x .localCell (some v)) ([.localRef] ++ clear ++ tail) := by rfl

-- Both an early release and a repeated release fail. The captured word
-- occupies the first four bytes, so a tag write there fails too.
example (x y : U32) (offset : Nat) :
    Op.drop2.exec x offset (.output x y) = none ∧
    Op.drop28.exec x offset (.dropped x y) = none ∧
    Op.setTag.exec x 3 (.output x y) = none := by
  exact ⟨rfl, rfl, rfl⟩

example (x : U32) (offset : Nat) (l : Location) :
    Op.matchOption.exec x offset (.read x l (some x) (some x)) = none ∧
    Op.childRef.exec x offset (.child x .localCell (some x)) = none := by
  exact ⟨rfl, rfl⟩

-- A changed capture would invalidate the retag-to-rebuild rewrite.
example (x c y : U32) (changed : c ≠ x) :
    Op.setTag.exec x 4 (.output c y) ≠ Op.returned.exec x 4 (.output c y) := by
  simp [Op.setTag, Op.returned, changed]

#print axioms preserve_capture
#print axioms consume_locally
end FirstPoll
