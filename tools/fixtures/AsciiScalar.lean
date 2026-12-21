import JsCore.Reflect

/-!
An equality ties the extracted scalar function to an actual shared module.
The function takes a decoded word. The source matcher and the JS wrapper
that validates and decodes the character are outside the theorem. Native
comparisons in tools/verify_char_ascii.py exercise both on all Rust chars.
-/
open JsCore JsCore.Parse
namespace AsciiScalar
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

open Lean Elab Term in
elab "asciiChars! " doc:ident : term => do
  let .const c _ ← elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal text) := d.value | throwError "expected a literal"
  return Lean.toExpr text.toList

private theorem checked {s : String} (cs : List Char) {p : Program} (hs : String.ofList cs = s)
    (hp : parseProgramChars [("ascii", cs)] = some p) :
    parseProgram [("ascii", s)] = some p := by
  simp only [parseProgram, List.map, ← hs, String.toList_ofList, hp]

def emitted : String := include_str "module.mjs"
def before : String := include_str "prefix.mjs"
def scalar : String := include_str "scalar.mjs"
def after : String := include_str "suffix.mjs"
def program : Program := [("ascii", jsCoreModule! scalar)]

private theorem fragment_bytes : emitted = before ++ scalar ++ after := by
  have pre : String.ofList (asciiChars! before) = before := rfl
  have sub : String.ofList (asciiChars! scalar) = scalar := rfl
  have post : String.ofList (asciiChars! after) = after := rfl
  have full :
      String.ofList ((asciiChars! before) ++ (asciiChars! scalar) ++ (asciiChars! after)) =
        emitted := rfl
  rw [String.ofList_append, String.ofList_append, pre, sub, post] at full
  exact full.symm

private theorem fragment_parses : parseProgram [("ascii", scalar)] = some program := by
  exact checked (asciiChars! scalar) rfl (by check_js_parse)

private theorem threshold :
    (fun x : Int => callFunction 14 program "ascii" "$s5_kernel" [.num x] []) =
    (fun x : Int => .ok (.bool (decide (x ≤ 127)), [])) := by check_js_parse

theorem all_characters (c : Char) :
    emitted = before ++ scalar ++ after ∧
    parseProgram [("ascii", scalar)] = some program ∧
    callFunction 14 program "ascii" "$s5_kernel" [.num c.toNat] [] =
      .ok (.bool (decide (Int.ofNat c.toNat ≤ 127)), []) :=
  ⟨fragment_bytes, fragment_parses, congrFun threshold c.toNat⟩

def changed : String := include_str "changed.mjs"
def changedProgram : Program := [("ascii", jsCoreModule! changed)]
private theorem changed_parses : parseProgram [("ascii", changed)] = some changedProgram := by
  exact checked (asciiChars! changed) rfl (by check_js_parse)

theorem changed_boundary :
    parseProgram [("ascii", changed)] = some changedProgram ∧
    callFunction 14 program "ascii" "$s5_kernel" [.num 127] [] = .ok (.bool true, []) ∧
    callFunction 14 changedProgram "ascii" "$s5_kernel" [.num 127] [] = .ok (.bool false, []) :=
  ⟨changed_parses, by check_js_parse, by check_js_parse⟩

#print axioms all_characters
#print axioms changed_boundary
end AsciiScalar
