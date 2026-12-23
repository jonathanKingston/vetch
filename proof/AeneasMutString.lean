module
public import Aeneas
public import AeneasBorrowedText
@[expose] public section

/- Models of the `String` editing functions a `&mut String` argument goes
   through. The pinned Aeneas release leaves them opaque (`axiom`s from
   `alloc::string`); the certifier links them, in the generated module only,
   to these definitions (see `bind_mut_string` in
   tools/certify_aeneas_units.py), as it links `to_string` and `format!`.

   Aeneas models a Rust `String` as a Lean `String` and a `&str` as its UTF-8
   bytes (`Str`). A `&str` is valid UTF-8 in Rust, so `pushStr` fails only on
   bytes Rust never passes. -/

namespace AeneasMutString
open Aeneas.Std

/-- `s.clear()`. -/
def clear (_s : String) : Result String := .ok ""

/-- `s.push_str(t)`, and `s += t` for a `&str` `t`: the text of `t` appended. -/
def pushStr (s : String) (t : Str) : Result String :=
  match AeneasBorrowedText.decode t with
  | some u => .ok (s ++ u)
  | none => .fail .undef

/-- `s.push(c)`. -/
def push (s : String) (c : Char) : Result String := .ok (s.push c)

/-- `s.clone()`. -/
def clone (s : String) : Result String := .ok s

/-- `&*s`: the `String`'s UTF-8 bytes as a `&str`. -/
def deref (s : String) : Result Str := AeneasBorrowedText.borrowOwned s

end AeneasMutString
