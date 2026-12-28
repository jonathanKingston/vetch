module
public import Aeneas
public import PhfDisplace.Types

@[expose] public section
open Aeneas Aeneas.Std DisplaceModel

/- Only the two by-value Wrapping<u32> implementations used by phf_shared::displace.
   Model the standard library calls using Aeneas's unsigned modular operations. -/
@[rust_fun
  "core::num::wrapping::{core::ops::arith::Add<core::num::wrapping::Wrapping<u32>, core::num::wrapping::Wrapping<u32>, core::num::wrapping::Wrapping<u32>>}::add"]
def core.num.wrapping.WrappingU32.Insts.CoreOpsArithAddWrappingU32WrappingU32.add
    (x y : core.num.wrapping.Wrapping Std.U32) : Result (core.num.wrapping.Wrapping Std.U32) :=
  .ok (Aeneas.Std.core.num.U32.wrapping_add x y)

@[rust_fun
  "core::num::wrapping::{core::ops::arith::Mul<core::num::wrapping::Wrapping<u32>, core::num::wrapping::Wrapping<u32>, core::num::wrapping::Wrapping<u32>>}::mul"]
def core.num.wrapping.WrappingU32.Insts.CoreOpsArithMulWrappingU32WrappingU32.mul
    (x y : core.num.wrapping.Wrapping Std.U32) : Result (core.num.wrapping.Wrapping Std.U32) :=
  .ok (Aeneas.Std.core.num.U32.wrapping_mul x y)
