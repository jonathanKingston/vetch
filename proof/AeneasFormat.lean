module
public import Aeneas
public import AeneasDecimal
public import AeneasBorrowedText
@[expose] public section

/- A model of `format!` with plain `{}` placeholders through the standard
   `Display` of `u32`, `i32`, `bool` and `&str`.

   The pinned Aeneas release models `core::fmt::Arguments` and
   `core::fmt::rt::Argument` as `Unit`, so `alloc::fmt::format` cannot be
   given a body that depends on its arguments. The certifier renames, in the
   generated module only, the three calls rustc's `format_args!` expansion
   makes to the functions of this file (see `bind_format` in
   tools/certify_aeneas_units.py): `Argument::new_display` becomes `display`
   (the rendered text of one argument), `Arguments::new` becomes `arguments`
   (the template applied to them) and `alloc::fmt::format` returns that text.

   The template is rustc's byte encoding of the format string (pinned
   toolchain): a byte `1..=127` is followed by that many bytes of literal
   UTF-8 text, `0xc0` takes the next argument with its default formatting,
   and `0` ends the template once every argument is used. Any other byte
   (widths, precision, explicit positions, debug formatting) is not
   modelled: `arguments` fails, so nothing is claimed for it. -/
namespace AeneasFormat
open Aeneas.Std

/-- The text of a `&str`: its UTF-8 bytes decoded (Rust's `str` is always
valid UTF-8; an invalid byte slice renders as the empty string). -/
def strText (s : Str) : String := (AeneasBorrowedText.decode s).getD ""

/-- Types whose standard `Display` writes `render` of their value. -/
class Render (T : Type) where
  render : T → String

instance renderU32 : Render U32 := ⟨fun x => AeneasDecimal.text x.val⟩
instance renderI32 : Render I32 := ⟨fun x => AeneasDecimal.text x.val⟩
instance renderBool : Render Bool := ⟨fun b => toString b⟩
instance renderStr : Render Str := ⟨strText⟩

/-- `Argument::new_display(&x)`: the text `x` displays as. -/
def display {T : Type} [Render T] (_ : core.fmt.Display T) (x : T) : Result String :=
  .ok (Render.render x)

/-- UTF-8 bytes as text, when they are valid. -/
def utf8 (bytes : List Nat) : Option String :=
  String.fromUTF8? ⟨bytes.toArray.map (·.toUInt8)⟩

/-- Apply a template (as bytes) to the rendered arguments, or `none` when the
template is not plain text and `{}` placeholders that use each argument once.
`k` literal bytes are still to come, after those in `buf`. -/
def interpGo : List Nat → Nat → List Nat → List String → Option String
  | [], _, _, _ => none
  | b :: rest, k + 1, buf, args =>
    if k = 0 then (utf8 (buf ++ [b])).bind fun lit => (interpGo rest 0 [] args).map (lit ++ ·)
    else interpGo rest k (buf ++ [b]) args
  | b :: rest, 0, _, args =>
    if b = 0 then (match rest, args with
      | [], [] => some ""
      | _, _ => none)
    else if b = 0xc0 then (match args with
      | a :: args => (interpGo rest 0 [] args).map (a ++ ·)
      | [] => none)
    else if b ≤ 127 then interpGo rest b [] args
    else none

def interp (template : List Nat) (args : List String) : Option String := interpGo template 0 [] args

/-- A template applied to texts, panicking where `interp` has no answer. -/
def run (template : List Nat) (args : List String) : Result String :=
  match interp template args with
  | some s => .ok s
  | none => .fail .panic

/-- `Arguments::new(template, args)`, formatted. -/
def arguments {N M : Usize} (template : Aeneas.Std.Array U8 N) (args : Aeneas.Std.Array String M) : Result String :=
  run (template.val.map (·.val)) args.val

/-- `alloc::fmt::format` of formatted arguments. -/
def format (s : String) : Result String := .ok s

/-- The body of a `Display::fmt` the model never calls: like the Aeneas
library's own integer `Display` impls, it writes nothing. -/
def unwritten {T : Type _} : T → core.fmt.Formatter →
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  fun _ f => .ok (.Ok (), f)

/-- `core::hint::must_use`. -/
def mustUse {T : Type _} (x : T) : Result T := .ok x

end AeneasFormat
