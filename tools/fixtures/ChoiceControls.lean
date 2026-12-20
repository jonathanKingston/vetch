import Generics

open Aeneas Aeneas.Std

namespace ChoiceControls

def choose {T : Type _} (_inst : core.marker.Copy T) (flag : Bool) (x y : T) : Result T :=
  if flag then .ok x else .ok y

def replacement : core.marker.Copy U32 := core.marker.CopyU32

def wrongDictionary (flag : Bool) (x y : U32) : Result U32 :=
  choose replacement flag x y

def wrongOrder (flag : Bool) (x y : U32) : Result U32 :=
  choose core.marker.CopyU32 flag y x

def foreign (flag : Bool) (x y : U32) : Result U32 :=
  Choices.pick core.marker.CopyU32 flag x y

def reversed {T : Type _} (_inst : core.marker.Copy T) (flag : Bool) (x y : T) : Result T :=
  if flag then .ok y else .ok x

def otherBody (flag : Bool) (x y : U32) : Result U32 :=
  reversed core.marker.CopyU32 flag x y

end ChoiceControls
