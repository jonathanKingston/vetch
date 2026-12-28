module
public import Aeneas
public import AfterPercent.Types

@[expose] public section
open Aeneas Aeneas.Std

/-!
External models for the private helper only. The slice iterator model in
Aeneas already implements next and stores an immutable slice plus a position.
-/

namespace AfterPercentModel

/-- A value outside all Rust radices represents a non-digit. -/
def rank (cp : Nat) : Nat :=
  if 48 ≤ cp ∧ cp ≤ 57 then cp - 48
  else if 65 ≤ cp ∧ cp ≤ 90 then cp - 65 + 10
  else if 97 ≤ cp ∧ cp ≤ 122 then cp - 97 + 10
  else 36

def word (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

end AfterPercentModel

open AfterPercentModel

@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from (v : Std.U8) : Result Char :=
  .ok (Char.ofNat v.val)

@[rust_fun "core::char::methods::{char}::to_digit"]
def core.char.methods.Char.to_digit (c : Char) (base : Std.U32) : Result (Option Std.U32) :=
  if 2 ≤ base.val ∧ base.val ≤ 36 then
    let value := rank c.toNat
    .ok (if value < base.val then some (word value) else none)
  else .fail .panic

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => .ok (.Continue x)
  | none => .ok (.Break none)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) := .ok none

@[rust_fun "core::slice::iter::{core::clone::Clone<core::slice::iter::Iter<'0, @T>>}::clone"]
def core.slice.iter.Iter.Insts.CoreCloneClone.clone {T : Type _}
    (it : core.slice.iter.Iter T) : Result (core.slice.iter.Iter T) := .ok it
