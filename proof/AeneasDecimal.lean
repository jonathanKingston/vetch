module
public import Aeneas
@[expose] public section

/- A model of Rust's `ToString` through the standard `Display` of `u32` and
   `i32`: the decimal digits, after `-` when negative. The pinned Aeneas
   release leaves `ToString::to_string` opaque and gives the integer `Display`
   impls a body that writes nothing, so the generated blanket `to_string`
   is linked to this model, for exactly these two types. -/
namespace AeneasDecimal
open Aeneas.Std

/-- The decimal text of an integer, after `-` when negative. -/
def text (n : Int) : String :=
  if n < 0 then "-" ++ toString n.natAbs else toString n.natAbs

/-- Integer types whose standard `Display` prints `text` of their value. -/
class Render (T : Type) where
  render : T → String

instance renderU32 : Render U32 := ⟨fun x => text x.val⟩
instance renderI32 : Render I32 := ⟨fun x => text x.val⟩

/-- `x.to_string()` for an integer type with the standard `Display`. -/
def toString {T : Type} [Render T] (_ : core.fmt.Display T) (x : T) : Result String :=
  .ok (Render.render x)

end AeneasDecimal
