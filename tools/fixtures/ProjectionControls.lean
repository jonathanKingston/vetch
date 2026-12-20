import Generics

open Aeneas Aeneas.Std

namespace ProjectionControls

structure Duo (T : Type _) where
  a : T
  b : T

def reverse {T : Type _} (_inst : core.marker.Copy T) (p : Duo T) : Result (Duo T) :=
  .ok {a := p.b, b := p.a}

def replacement : core.marker.Copy U32 := core.marker.CopyU32

def wrongDictionary (x y : U32) : Result U32 := do
  let p ← reverse replacement {a := x, b := y}
  .ok p.a

def wrongOrder (x y : U32) : Result U32 := do
  let p ← reverse core.marker.CopyU32 {a := y, b := x}
  .ok p.a

-- A whole product still cannot cross the ordinary scalar boundary.
def exposed (x y : U32) : Result (Choices.Pair U32) :=
  Choices.swap core.marker.CopyU32 {left := x, right := y}

def foreign (x y : U32) : Result U32 := do
  let p ← Choices.swap core.marker.CopyU32 {left := x, right := y}
  .ok p.left

def duplicate {T : Type _} (_inst : core.marker.Copy T) (p : Duo T) : Result (Duo T) :=
  .ok {a := p.a, b := p.a}

def wrongPermutation (x y : U32) : Result U32 := do
  let p ← duplicate core.marker.CopyU32 {a := x, b := y}
  .ok p.b

def stale (x y : U32) : Result U32 := do
  let _ ← reverse core.marker.CopyU32 {a := x, b := y}
  .ok x

def forward {T : Type _} (_inst : core.marker.Copy T) (p : Duo T) : Result (Duo T) :=
  .ok {a := p.a, b := p.b}

def unchanged (x y : U32) : Result U32 := do
  let p ← forward core.marker.CopyU32 {a := x, b := y}
  .ok p.a

def renamed (x y : U32) : Result U32 := do
  let p ← reverse core.marker.CopyU32 {a := x, b := y}
  .ok p.b

end ProjectionControls
