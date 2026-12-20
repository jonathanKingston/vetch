namespace BrowserBoundary

inductive Wire where
  | unit
  | nat (value : Nat)
  /-- A negative integral number. Nonnegative ones are `nat`. -/
  | negative (value : Nat)
  /-- `-0`. A `u32` admits it as `0`, which keeps a stored `-0` intact. -/
  | negZero
  /-- Any other number: fractional, `NaN` or an infinity. -/
  | float (value : Float)
  | bool (value : Bool)
  | text (value : String)
  | null
  | array (items : List Wire)
  | object (fields : List (String × Wire))
  /-- A JavaScript function, such as an emitted Rust callback. -/
  | callable
  | other

abbrev U32 := Fin (2 ^ 32)

def decodeU32 : Wire → Option U32
  | .nat value => if h : value < 2 ^ 32 then some ⟨value, h⟩ else none
  | .negZero => some 0
  | _ => none

/-- A signed 32-bit integer, stored as its value. -/
abbrev I32 := { value : Int // -(2 ^ 31) ≤ value ∧ value < 2 ^ 31 }

def decodeI32 : Wire → Option I32
  | .nat value =>
    if h : (value : Int) < 2 ^ 31 then some ⟨value, by omega, h⟩ else none
  | .negative value =>
    if h : value ≤ 2 ^ 31 ∧ 0 < value then some ⟨-(value : Int), by omega, by omega⟩ else none
  | _ => none

/-- Every JavaScript number is an `f64`. -/
def decodeF64 : Wire → Option Float
  | .nat value => some (Float.ofNat value)
  | .negative value => some (-(Float.ofNat value))
  | .negZero => some (-0.0)
  | .float value => some value
  | _ => none

def decodeBool : Wire → Option Bool
  | .bool value => some value
  | _ => none

def decodeText : Wire → Option String
  | .text value => some value
  | _ => none

def decodeArray (decodeItem : Wire → Option α) : Wire → Option (List α)
  | .array items => items.mapM decodeItem
  | _ => none

end BrowserBoundary
