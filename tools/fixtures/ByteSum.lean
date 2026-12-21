import JsCore.Reflect

/-!
# A checked update for each arithmetic path in byte map and sum

The driver emits single-export modules through shared Core on wasm32 and
the 64-bit host. The step theorems concern the actual loop suffix after
a successful byte load. They assume the live index and accumulator slots
and one freshly read byte. They do not verify the source matcher, the
traversal before the load, or a general correspondence with Aeneas.

The parser sees the whole file. The elaborators below quote concrete
terms to save repeated reductions. Every use still has a kernel equality
to the source characters, parsed statement list or resolved helper.
-/

open JsCore JsCore.Parse
namespace ByteSum
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

open Lean Elab Term in
private meta def literalText (doc : TSyntax `ident) : TermElabM String := do
  let .const c _ ← elabTerm doc none | throwError "expected a constant"
  let .defnInfo d ← getConstInfo c | throwError "expected a definition"
  let .lit (.strVal text) := d.value | throwError "expected a literal"
  return text

elab "byteSumChars! " doc:ident : term => do
  return Lean.toExpr (← literalText doc).toList

private theorem checked {s : String} (cs : List Char) {p : Program} (hs : String.ofList cs = s)
    (hp : parseProgramChars [("sum", cs)] = some p) :
    parseProgram [("sum", s)] = some p := by
  simp only [parseProgram, List.map, ← hs, String.toList_ofList, hp]

def byte : String := include_str "wasm-u8.mjs"
def byteProgram : Program := [("sum", jsCoreModule! byte)]
theorem byte_parses : parseProgram [("sum", byte)] = some byteProgram := by
  exact checked (byteSumChars! byte) rfl (by check_js_parse)

def word : String := include_str "wasm-u32.mjs"
def wordProgram : Program := [("sum", jsCoreModule! word)]
theorem word_parses : parseProgram [("sum", word)] = some wordProgram := by
  exact checked (byteSumChars! word) rfl (by check_js_parse)

def wide : String := include_str "host-usize.mjs"
def wideProgram : Program := [("sum", jsCoreModule! wide)]
theorem wide_parses : parseProgram [("sum", wide)] = some wideProgram := by
  exact checked (byteSumChars! wide) rfl (by check_js_parse)

def changed : String := include_str "changed.mjs"
def changedProgram : Program := [("sum", jsCoreModule! changed)]
theorem changed_parses : parseProgram [("sum", changed)] = some changedProgram := by
  exact checked (byteSumChars! changed) rfl (by check_js_parse)

/- The changed module lowers the u8 overflow limit from 255 to 254.
   Check the exported behavior, including the actual entry, load and exit. -/
theorem boundary : callExport 64 byteProgram "sum" "sum" [.bytes [254, 1]] =
    .ok (.num 255, [.bytes [254, 1]]) := by rfl
theorem overflow : callExport 64 byteProgram "sum" "sum" [.bytes [255, 1]] =
    .error .thrown := by rfl
theorem changed_limit : callExport 64 changedProgram "sum" "sum" [.bytes [254, 1]] =
    .error .thrown := by rfl
theorem widened : callExport 64 wordProgram "sum" "sum" [.bytes [255, 1]] =
    .ok (.num 256, [.bytes [255, 1]]) ∧
    callExport 64 wideProgram "sum" "sum" [.bytes [255, 1]] = .ok (.num 256, [.bytes [255, 1]]) :=
  ⟨rfl, rfl⟩

/-- Read the update following the indexed byte load in the compact loop.
A changed control shape, missing load or missing kernel must fail closed. -/
def update (p : Program) (kernel label x : String) : List Stmt :=
  match resolve p (p.length + 1) "sum" kernel with
  | some (_, fn) =>
    match (fn.body[9]? : Option Stmt) with
    | some (.loop (some target) (.bool true) (.block body)) =>
      match (body[4]? : Option Stmt) with
      | some (.decl true [(loaded, some (.index ..))]) =>
        if target == label && loaded == x then body.drop 5 else []
      | _ => []
    | _ => []
  | _ => []

/-- Observe a single update from the live numeric slots. Require a
continue to the correct loop and read back the slots it actually stored. -/
def advance (p : Program) (kernel label offset total x : String) (i a b : Int) :
    Except Fault (Value × Value) := do
  let args := [⟨offset, false, .num i⟩, ⟨total, false, .num a⟩, ⟨x, true, .num b⟩]
  let (.cont (some l), ls, _) ← execList 32 p "sum" args [] (update p kernel label x)
    | .error .stuck
  if l == label then return (← lookup ls offset, ← lookup ls total)
  else .error .stuck

-- The u8 accumulator calls a dedicated byte helper before advancing the
-- u32 index. Its extra declaration shifts the compact loop's local names.
def byteStep := advance byteProgram "$s12_kernel" "$s19_loop" "$s17_slot" "$s18_slot" "$s26_value"
def wordStep := advance wordProgram "$s8_kernel" "$s15_loop" "$s13_slot" "$s14_slot" "$s22_value"
def wideStep := advance wideProgram "$s4_kernel" "$s11_loop" "$s9_slot" "$s10_slot" "$s18_value"

def spec (limit i a b : Int) : Except Fault (Value × Value) :=
  if a + b ≤ limit then .ok (.num (i+1), .num (a+b)) else .error .thrown

open Lean Elab Term in
private meta def source (doc : TSyntax `ident) : TermElabM Program := do
  let some m := JsCore.Parse.parseModule (← literalText doc) | throwError "invalid module"
  return [("sum", m)]

elab "update! " doc:ident kernel:str label:str x:str : term => do
  return Lean.toExpr (update (← source doc) kernel.getString label.getString x.getString)

elab "helper! " doc:ident name:str : term => do
  let p ← source doc
  return Lean.toExpr (resolve p (p.length + 1) "sum" name.getString)

theorem byte_step (i a b : Int) (hi : 0 ≤ i ∧ i < 4294967295)
    (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :
    byteStep i a b = spec 255 i a b := by
  have hm : update byteProgram "$s12_kernel" "$s19_loop" "$s26_value" =
      update! byte "$s12_kernel" "$s19_loop" "$s26_value" := by rfl
  have hbyte : resolve byteProgram (byteProgram.length + 1) "sum" "$s8_checkedAddU8" =
      helper! byte "$s8_checkedAddU8" := by rfl
  have hresolve : resolve byteProgram (byteProgram.length + 1) "sum" "$s4_checkedAddU32" =
      helper! byte "$s4_checkedAddU32" := by rfl
  have hi' : exact (i+1) = .ok (.num (i+1)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have ht' : exact (a+b) = .ok (.num (a+b)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have hx : ¬ (i + 1 > 4294967295) := by omega
  unfold spec
  by_cases h : a+b > 255 <;>
    (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]) <;>
    simp [byteStep, advance, hbyte, hm, callFunction, hresolve, bindParams, execList, execDecl, execStmt,
      evalExpr, evalList, binary, lookup, List.find?, List.any, Lit.value, bind, pure,
      Except.bind, Except.pure, hi', ht', hx, h, combine, store]

theorem word_step (i a b : Int) (hi : 0 ≤ i ∧ i < 4294967295)
    (ha : 0 ≤ a ∧ a ≤ 4294967295) (hb : 0 ≤ b ∧ b ≤ 255) :
    wordStep i a b = spec 4294967295 i a b := by
  have hm : update wordProgram "$s8_kernel" "$s15_loop" "$s22_value" =
      update! word "$s8_kernel" "$s15_loop" "$s22_value" := by rfl
  have hresolve : resolve wordProgram (wordProgram.length + 1) "sum" "$s4_checkedAddU32" =
      helper! word "$s4_checkedAddU32" := by rfl
  have hi' : exact (i+1) = .ok (.num (i+1)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have ht' : exact (a+b) = .ok (.num (a+b)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have hx : ¬ (i + 1 > 4294967295) := by omega
  unfold spec
  by_cases h : a+b > 4294967295 <;>
    (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]) <;>
    simp [wordStep, advance, hm, callFunction, hresolve, bindParams, execList, execDecl, execStmt,
      evalExpr, evalList, binary, lookup, List.find?, List.any, Lit.value, bind, pure,
      Except.bind, Except.pure, hi', ht', hx, h, combine, store]

theorem wide_step (i a b : Int) (hi : 0 ≤ i ∧ i < 4294967295)
    (ha : 0 ≤ a ∧ a ≤ 255 * i) (hb : 0 ≤ b ∧ b ≤ 255) :
    wideStep i a b = .ok (.num (i+1), .num (a+b)) := by
  have hm : update wideProgram "$s4_kernel" "$s11_loop" "$s18_value" =
      update! wide "$s4_kernel" "$s11_loop" "$s18_value" := by rfl
  have hresolve : resolve wideProgram (wideProgram.length + 1) "sum" "$s20_checkedAddUsize64" =
      helper! wide "$s20_checkedAddUsize64" := by rfl
  have hi' : exact (i+1) = .ok (.num (i+1)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have ht' : exact (a+b) = .ok (.num (a+b)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have hi1 : i ≤ 9007199254740991 := by omega
  have hi2 : 1 ≤ 9007199254740991 - i := by omega
  have ha1 : a ≤ 9007199254740991 := by omega
  have ha2 : b ≤ 9007199254740991 - a := by omega
  have hsi : exact (9007199254740991 - i) = .ok (.num (9007199254740991 - i)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  have hsa : exact (9007199254740991 - a) = .ok (.num (9007199254740991 - a)) := by
    unfold exact exactLimit; rw [ite_eq_left (by omega)]
  simp [wideStep, advance, hm, callFunction, hresolve, bindParams, execList, execDecl, execStmt,
    evalExpr, evalList, binary, lookup, List.find?, List.any, Lit.value, bind, pure,
    Except.bind, Except.pure, hi', ht', hi1, hi2, ha1, ha2, hsi, hsa, combine, store]

/-- Every actual prefix of bytes satisfies the accumulator invariant.
The host path therefore stays exact even at the maximum slice length. -/
theorem wide_prefix (xs : List (Fin 256)) (b : Fin 256) (h : xs.length < 4294967295) :
    wideStep xs.length (xs.map (fun x => (x.val : Int))).sum b.val =
      .ok (.num (xs.length + 1 : Nat), .num (((xs ++ [b]).map (fun x => (x.val : Int))).sum)) := by
  have inv (ys : List (Fin 256)) : 0 ≤ (ys.map (fun x => (x.val : Int))).sum ∧
      (ys.map (fun x => (x.val : Int))).sum ≤ 255 * ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
  rw [wide_step _ _ _ (by omega) (inv xs) (by omega)]
  simp


#print axioms byte_parses
#print axioms word_parses
#print axioms wide_parses
#print axioms changed_parses
#print axioms boundary
#print axioms overflow
#print axioms changed_limit
#print axioms widened
#print axioms byte_step
#print axioms word_step
#print axioms wide_step
#print axioms wide_prefix
end ByteSum
