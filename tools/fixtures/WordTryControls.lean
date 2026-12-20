import Aeneas

open Aeneas Aeneas.Std Result

namespace WordTryControls

def difference (a b : U32) : Result (core.result.Result U32 U32) := do
  if a < b then
    let v ← b - a
    ok (.Err v)
  else
    let v ← a - b
    ok (.Ok v)

-- One producer, reordered arguments and a different final operation.
def subtract (a b : U32) : Result (core.result.Result U32 U32) := do
  let r ← difference b a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x =>
    let v ← x - a
    ok (.Ok v)
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 (core.convert.FromSame U32) e

def increment : core.convert.From U32 U32 := { «from» := fun n => n + 1#u32 }

def convert (a b : U32) : Result (core.result.Result U32 U32) := do
  let r ← difference b a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x =>
    let v ← x - a
    ok (.Ok v)
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual U32 increment e

def replace (a b : U32) : Result (core.result.Result U32 U32) := do
  let r ← difference a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x =>
    let v ← x - a
    ok (.Ok v)
  | .Break _ =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 (core.convert.FromSame U32) (.Err a)

def changedSubject (a b : U32) : Result (core.result.Result U32 U32) := do
  let _ ← difference b a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch (.Ok b : core.result.Result U32 U32)
  match cf with
  | .Continue x =>
    let v ← x - a
    ok (.Ok v)
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 (core.convert.FromSame U32) e

-- A conversion that increments the outer error must not be dropped
-- just because the successful payload is itself a Result.
def nestedConvert (a b : U32) : Result (core.result.Result (core.result.Result U32 Bool) U32) := do
  let r ← difference a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x =>
    if x = 0#u32 then ok (.Ok (.Err true)) else ok (.Ok (.Ok x))
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (core.result.Result U32 Bool) increment e

structure Status where
  reason : U32

def Status.Insts.Convert.bump (n : U32) : Result Status := do
  let v ← n + 7#u32
  ok {reason := v}

def Status.Insts.Convert : core.convert.From Status U32 :=
  { «from» := Status.Insts.Convert.bump }

-- The body is numerically identical, but the converter belongs to
-- another instance. An alias cannot silently change the callee role.
def Status.Insts.Other : core.convert.From Status U32 :=
  { «from» := Status.Insts.Convert.bump }

def otherInstance (a b : U32) : Result (core.result.Result U32 Status) := do
  let r ← difference a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x => ok (.Ok x)
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 Status.Insts.Other e

def replacedInput (a b : U32) : Result (core.result.Result U32 Status) := do
  let r ← difference a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x => ok (.Ok x)
  | .Break _ =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 Status.Insts.Convert (.Err a)

def bump (a b : U32) : Result (core.result.Result U32 Status) := do
  let r ← difference a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue x => ok (.Ok x)
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 Status.Insts.Convert e

end WordTryControls
