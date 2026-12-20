import Generics

open Aeneas Aeneas.Std

namespace InstanceControls

structure Item where
  left : U32
  right : U32

structure Rule (S : Type _) where
  run : S → Result U32

def left (x : Item) : Result U32 := .ok x.left
def right (x : Item) : Result U32 := .ok x.right
def firstRule : Rule Item := ⟨left⟩
def secondRule : Rule Item := ⟨right⟩
def aliasRule : Rule Item := firstRule

def project {S : Type _} (rule : Rule S) (x : S) : Result U32 := rule.run x

-- The two specializations differ only in dictionary identity.
def both (x y : U32) : Result U32 := do
  let a ← project firstRule ⟨x, y⟩
  let b ← project secondRule ⟨x, y⟩
  a - b

def aliasCall (x y : U32) : Result U32 :=
  project aliasRule ⟨x, y⟩

def anonymousRule (x y : U32) : Result U32 :=
  project (S := Item) ⟨left⟩ ⟨x, y⟩

def importedCall (x y : U32) : Result U32 :=
  AuditSource.«repeat» AuditSource.Square.Insts.GenericsShape ⟨x⟩ y

end InstanceControls
