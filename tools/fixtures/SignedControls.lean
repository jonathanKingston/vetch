import Generics

open Aeneas Aeneas.Std

namespace SignedControls

structure Duo (T : Type _) where
  fst : T
  snd : T

def reverse {T : Type _} (_copy : core.marker.Copy T) (p : Duo T) : Result (Duo T) :=
  .ok {fst := p.snd, snd := p.fst}

def renamed (x y : I32) : Result (Duo I32) :=
  reverse core.marker.CopyI32 {fst := x, snd := y}

def copyAlias : core.marker.Copy I32 := core.marker.CopyI32

def wrongCopy (x y : I32) : Result (Duo I32) :=
  reverse copyAlias {fst := x, snd := y}

def duplicate {T : Type _} (_copy : core.marker.Copy T) (p : Duo T) : Result (Duo T) :=
  .ok {fst := p.fst, snd := p.fst}

def wrongHelper (x y : I32) : Result (Duo I32) :=
  duplicate core.marker.CopyI32 {fst := y, snd := x}

def repeatedInput (x _y : I32) : Result (Duo I32) :=
  reverse core.marker.CopyI32 {fst := x, snd := x}

def foreign (x y : I32) : Result (Choices.Pair I32) :=
  Choices.swap core.marker.CopyI32 {left := y, right := x}

def discarded (x y : I32) : Result (Duo I32) := do
  let _ ← reverse core.marker.CopyI32 {fst := x, snd := y}
  .ok {fst := x, snd := y}

end SignedControls
