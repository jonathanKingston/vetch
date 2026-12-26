import JsCore.Reflect
import CoreVectorAppend

/-!
# Shared compact byte map and collect

The two wasm32 files are reconstructed exactly from their source fragments.
JsCore parses the kernel/entry suffix, checked increment helper, and guard
statements. The elaborators accelerate quotation. Each result used below
has a kernel equality against the parser, resolver or source characters.

The size checks execute through the first seven kernel statements. The
step result assumes a live in-bounds index and an unaliased private vector
holding the corresponding byte prefix. JsCore runs the load, widening,
tail checks (given the length observation), and checked increment. The
indexed write is pinned as literal source and its effect is modeled by
CoreVectorAppend. The prelude, including the final for-loop copy, remains
opaque. This is a local proof. It does not establish the source matcher,
general JS writes, successful physical allocation, or whole-module behavior.
The 64-bit consequence is arithmetic only.
-/

open JsCore JsCore.Parse

namespace ByteCollect
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

open Lean Elab Term in
private meta def literalText (doc : TSyntax `ident) : TermElabM String := do
  let .const c _ ← elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal text) := d.value | throwError "expected a literal"
  return text

def statements (chars : List Char) : Option (List Stmt) := do
  let tokens ← tokenizeChars chars
  let (ss, []) ← stmtsUntil (16 * tokens.length + 64) List.isEmpty tokens | none
  return ss

elab "collectChars! " doc:ident : term => do
  return Lean.toExpr (← literalText doc).toList
elab "statements! " doc:ident : term => do
  let some code := statements (← literalText doc).toList | throwError "cannot parse statements"
  return Lean.toExpr code

theorem checked {s : String} (cs : List Char) {ss : List Stmt}
    (hs : String.ofList cs = s) (hp : statements cs = some ss) :
    statements s.toList = some ss := by
  simp only [← hs, String.toList_ofList, hp]

def guardSource : String := include_str "guard.js"
def guardCode : List Stmt := statements! guardSource
theorem guard_parse : statements guardSource.toList = some guardCode :=
  checked (collectChars! guardSource) rfl (by check_js_parse)

def checkedTail (h : Heap) (v : Value) : Except Fault Value := do
  let (.next, ls, _) ← execList 32 [] "collect"
    [⟨"$s13_vector", false, v⟩] h guardCode | .error .stuck
  lookup ls "$s17_tail"

theorem tail_ok (h : Heap) (v : Value) (n : Int)
    (size : getField h v "length" = .ok (.num n))
    (hn : 0 ≤ n ∧ n < 4294967295) :
    checkedTail h v = .ok (.num n) := by
  have he : n ≠ 4294967295 := by omega
  have h1 : ¬ n < 0 := by omega
  have h2 : ¬ n ≥ 4294967295 := by omega
  simp [checkedTail, guardCode, execList, execDecl, execStmt, evalExpr, binary, lookup,
    List.find?, List.any, Lit.value, bind, pure, Except.bind, Except.pure,
    size, he, h1, h2, typeName]

def addText : String := include_str "add.js"
def addP : Program := [("collect", jsCoreModule! addText)]

private theorem parseExact {s : String} (cs : List Char) {p : Program}
    (hs : String.ofList cs = s) (hp : parseProgramChars [("collect", cs)] = some p) :
    parseProgram [("collect", s)] = some p := by
  simp only [parseProgram, List.map, ← hs, String.toList_ofList, hp]

theorem add_parse : parseProgram [("collect", addText)] = some addP :=
  parseExact (collectChars! addText) rfl (by check_js_parse)

elab "collectFn! " doc:ident name:str : term => do
  let some m := JsCore.Parse.parseModule (← literalText doc) | throwError "invalid module"
  return Lean.toExpr (resolve [("collect", m)] 2 "collect" name.getString)

def cursor (i : Int) :=
  callFunction 24 addP "collect" "$s8_checkedAddU32" [.num i, .num 1] []

theorem cursor_next (i : Int) (hi : 0 ≤ i ∧ i < 4294967295) :
    cursor i = .ok (.num (i + 1), []) := by
  have hresolve : resolve addP (addP.length + 1) "collect" "$s8_checkedAddU32" =
      collectFn! addText "$s8_checkedAddU32" := by rfl
  have hi' : exact (i+1) = .ok (.num (i+1)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have h : ¬ (i+1 > 4294967295) := by omega
  simp [cursor, callFunction, hresolve, bindParams, execList, execDecl, execStmt, evalExpr,
    binary, lookup, List.find?, List.any, Lit.value, bind, pure, Except.bind,
    Except.pure, hi', h]

theorem host_size (n : Nat) (length : n ≤ 4294967295) :
    n ≤ 9223372036854775807 ∧ n * 4 ≤ 9223372036854775807 := by omega

def prelude : String := include_str "prelude.js"
def wasm8 : String := include_str "wasm-u8.mjs"
def wasm32 : String := include_str "wasm-u32.mjs"
def kernel8 : String := include_str "u8-kernel.js"
def kernel32 : String := include_str "u32-kernel.js"

def appendOpen := "function $s12_vectorAppendWithCapacityTrap($s13_vector, $s14_element) {\n"
def appendClose := "\t$s13_vector[$s17_tail] = $s14_element;\n\treturn $s13_vector;\n}\n"
def preludeCs := collectChars! prelude
def addCs := collectChars! addText
def openCs := collectChars! appendOpen
def guardCs := collectChars! guardSource
def closeCs := collectChars! appendClose

def assemble (kernel : String) : String :=
  prelude ++ addText ++ appendOpen ++ guardSource ++ appendClose ++ kernel

private theorem assembled {file kernel : String} (cs : List Char) (hk : String.ofList cs = kernel)
    (h : String.ofList (preludeCs ++ (addCs ++ (openCs ++ (guardCs ++ (closeCs ++ cs))))) = file) :
    file = assemble kernel := by
  have h1 : String.ofList preludeCs = prelude := by rfl
  have h2 : String.ofList addCs = addText := by rfl
  have h3 : String.ofList openCs = appendOpen := by rfl
  have h4 : String.ofList guardCs = guardSource := by rfl
  have h5 : String.ofList closeCs = appendClose := by rfl
  simp only [← h, String.ofList_append, assemble, String.append_assoc, hk, h1, h2, h3, h4, h5]

def byteP : Program := [("collect", jsCoreModule! kernel8)]
def wordP : Program := [("collect", jsCoreModule! kernel32)]

theorem byte_file : wasm8 = assemble kernel8 ∧ parseProgram [("collect", kernel8)] = some byteP :=
  ⟨assembled (collectChars! kernel8) rfl rfl, parseExact (collectChars! kernel8) rfl (by check_js_parse)⟩

theorem word_file : wasm32 = assemble kernel32 ∧ parseProgram [("collect", kernel32)] = some wordP :=
  ⟨assembled (collectChars! kernel32) rfl rfl, parseExact (collectChars! kernel32) rfl (by check_js_parse)⟩

def start (p : Program) : List Stmt :=
  match resolve p (p.length + 1) "collect" "$s18_kernel" with
  | some (_, fn) => fn.body.take 7
  | _ => []

elab "reserveCode! " doc:ident : term => do
  let some m := JsCore.Parse.parseModule (← literalText doc) | throwError "invalid module"
  return Lean.toExpr (start [("collect", m)])

def reserve (p : Program) (h : Heap) (v : Value) : Except Fault Heap := do
  let (.next, _, after) ← execList 32 p "collect" [⟨"$s19_argument", false, v⟩] h (start p)
    | .error .stuck
  return after

theorem reserve_byte (h : Heap) (v : Value) (n : Int)
    (size : getField h v "length" = .ok (.num n)) :
    reserve byteP h v = if n ≤ 2147483647 then .ok (h ++ [.dense []]) else .error .thrown := by
  have body : start byteP = reserveCode! kernel8 := by rfl
  by_cases fits : n < 2147483648 <;>
    (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]) <;>
    simp [reserve, body, execList, execDecl, execStmt, evalExpr, evalList, evalFields, binary,
      lookup, List.find?, List.any, Lit.value, bind, pure, Except.bind, Except.pure,
      ObjectKind.make, size, fits]

theorem reserve_word (h : Heap) (v : Value) (n : Int)
    (size : getField h v "length" = .ok (.num n)) :
    reserve wordP h v = if n * 4 ≤ 2147483647 then .ok (h ++ [.dense []]) else .error .thrown := by
  have body : start wordP = reserveCode! kernel32 := by rfl
  by_cases fits : n < 536870912 <;>
    (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]) <;>
    simp [reserve, body, execList, execDecl, execStmt, evalExpr, evalList, evalFields, binary,
      lookup, List.find?, List.any, Lit.value, bind, pure, Except.bind, Except.pure,
      ObjectKind.make, size, fits]

/-- The suffix after the in-bounds index checks. No claims about JS indexed writes. -/
def update (p : Program) : List Stmt :=
  match resolve p (p.length + 1) "collect" "$s18_kernel" with
  | some (_, fn) =>
    match fn.body.drop 12 with
    | [.loop (some "$s25_loop") (.bool true) (.block body)] => body.drop 4
    | _ => []
  | _ => []

def updateShape (widen : Bool) : List Stmt :=
  let elem := if widen then "$s35_value" else "$s34_value"
  let vec := if widen then "$s36_value" else "$s35_value"
  let one := if widen then "$s37_value" else "$s36_value"
  let next := if widen then "$s38_value" else "$s37_value"
  [.decl true [("$s34_value", some (.index (.var "$s20_slot") (.var "$s33_byteIndex")))]] ++
  (if widen then [.decl true [(elem, some (.var "$s34_value"))]] else []) ++
  [.decl true [(vec, some (.call "$s12_vectorAppendWithCapacityTrap" [.var "$s24_slot", .var elem]))],
   .decl true [(one, some (.lit (.num 1)))],
   .decl true [(next, some (.call "$s8_checkedAddU32" [.var "$s23_slot", .var one]))],
   .assign (.var "$s23_slot") .set (.var next),
   .assign (.var "$s24_slot") .set (.var vec),
   .cont (some "$s25_loop")]

theorem shape : update byteP = updateShape false ∧ update wordP = updateShape true := by
  constructor <;> rfl

/-- Run the load and the optional widening up to the call to append. -/
def element (p : Program) (widen : Bool) (bytes : List Nat) (i : Nat) : Except Fault Value := do
  let args := [⟨"$s20_slot", false, .ref 0⟩, ⟨"$s33_byteIndex", false, .num i⟩]
  let (.next, ls, _) ← execList 32 p "collect" args [.bytes bytes]
      ((update p).take (if widen then 2 else 1)) | .error .stuck
  lookup ls (if widen then "$s35_value" else "$s34_value")

theorem read_byte (bytes : List Nat) (i : Nat) (live : i < bytes.length) :
    element byteP false bytes i = .ok (.num bytes[i]) ∧
    element wordP true bytes i = .ok (.num bytes[i]) := by
  simp [element, shape.1, shape.2, updateShape, execList, execDecl, execStmt, evalExpr,
    getIndex, lookup, List.find?, List.any, bind, pure, Except.bind, Except.pure,
    List.getElem?_eq_getElem live]

/-- Expose only the length of the private vector to the capacity check.
This record abstracts only the length property of a JavaScript array. -/
def lengthView (n : Nat) : Heap := [.record [("length", .num n)]]

theorem prefix_step (bytes : List Nat) (i : Nat)
    (live : i < bytes.length) (bounded : bytes.length ≤ 4294967295) :
    element byteP false bytes i = .ok (.num bytes[i]) ∧
    element wordP true bytes i = .ok (.num bytes[i]) ∧
    checkedTail (lengthView i) (.ref 0) = .ok (.num i) ∧
    CoreVectorAppend.appendWithFailure .vectorCapacity 4294967295 (bytes.take i) bytes[i] =
      .ok (bytes.take (i + 1)) ∧
    cursor i = .ok (.num (i+1:Nat), []) := by
  have fit : (bytes.take i).length < 4294967295 := by
    rw [List.length_take_of_le (Nat.le_of_lt live)]
    omega
  obtain ⟨byte, word⟩ := read_byte bytes i live
  refine ⟨byte, word, tail_ok _ _ _ rfl (by omega), ?_, ?_⟩
  · rw [List.take_succ_eq_append_getElem live]
    exact CoreVectorAppend.capacity_mode_preserves_success _ _ _ fit
  · simpa using cursor_next i (by omega)

#print axioms guard_parse
#print axioms tail_ok
#print axioms add_parse
#print axioms cursor_next
#print axioms host_size
#print axioms byte_file
#print axioms word_file
#print axioms reserve_byte
#print axioms reserve_word
#print axioms shape
#print axioms read_byte
#print axioms prefix_step
end ByteCollect
