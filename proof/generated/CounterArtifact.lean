import JsCoreParse
import JsCoreDecide
import CounterSpec

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000

namespace CounterArtifact
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar CounterSpec

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript0 : String := "// Generated from Charon LLBC.\nimport { addU32 as $add, subU32 as $sub, ltU32 as $lt, gtU32 as $gt } from \"./scalar.mjs\";\n\nfunction $bool(value) {\n  if (typeof value !== \"boolean\") throw new TypeError(\"Expected a Rust bool\");\n}\n\nfunction $u32(value) {\n  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {\n    throw new RangeError(\"Expected a Rust u32\");\n  }\n}\n\nfunction $f20(v1, v2) {\n  $u32(v1);\n  $bool(v2);\n  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11;\n  v3 = v2;\n  if (v3) {\n  } else {\n    v9 = v1;\n    v8 = $gt(v9, 0);\n    if (v8) {\n      v10 = v1;\n      v11 = $sub(v10, 1);\n      v0 = v11;\n    } else {\n      v0 = v1;\n    }\n    return v0;\n  }\n  v5 = v1;\n  v4 = $lt(v5, 10);\n  if (v4) {\n    v6 = v1;\n    v7 = $add(v6, 1);\n    v0 = v7;\n  } else {\n    v0 = v1;\n  }\n  return v0;\n}\n\nfunction $f21(v1, v2) {\n  $u32(v1);\n  $bool(v2);\n  let v0, v3, v4, v5, v6, v7;\n  v4 = v1;\n  v3 = { count: v4 };\n  v6 = v3;\n  v7 = v2;\n  v5 = $f27(v6, v7);\n  v0 = v3.count;\n  return v0;\n}\n\nfunction $f27(v1, v2) {\n  let v0, v3, v4, v5;\n  v4 = v1.count;\n  v5 = v2;\n  v3 = $f20(v4, v5);\n  v1.count = v3;\n  v0 = undefined;\n  return v0;\n}\n\nexport { $f20 as update, $f21 as update_mut };\n"

def characters0 : List Char := ['/', '/', ' ', 'G', 'e', 'n', 'e', 'r', 'a', 't', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', 'C', 'h', 'a', 'r', 'o', 'n',
 ' ', 'L', 'L', 'B', 'C', '.', '\n', 'i', 'm', 'p', 'o', 'r', 't', ' ', '{', ' ', 'a', 'd', 'd', 'U', '3', '2', ' ',
 'a', 's', ' ', '$', 'a', 'd', 'd', ',', ' ', 's', 'u', 'b', 'U', '3', '2', ' ', 'a', 's', ' ', '$', 's', 'u', 'b', ',',
 ' ', 'l', 't', 'U', '3', '2', ' ', 'a', 's', ' ', '$', 'l', 't', ',', ' ', 'g', 't', 'U', '3', '2', ' ', 'a', 's', ' ',
 '$', 'g', 't', ' ', '}', ' ', 'f', 'r', 'o', 'm', ' ', '\"', '.', '/', 's', 'c', 'a', 'l', 'a', 'r', '.', 'm', 'j',
 's', '\"', ';', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'b', 'o', 'o', 'l', '(', 'v', 'a', 'l',
 'u', 'e', ')', ' ', '{', '\n', ' ', ' ', 'i', 'f', ' ', '(', 't', 'y', 'p', 'e', 'o', 'f', ' ', 'v', 'a', 'l', 'u',
 'e', ' ', '!', '=', '=', ' ', '\"', 'b', 'o', 'o', 'l', 'e', 'a', 'n', '\"', ')', ' ', 't', 'h', 'r', 'o', 'w', ' ',
 'n', 'e', 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd',
 ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'b', 'o', 'o', 'l', '\"', ')', ';', '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c',
 't', 'i', 'o', 'n', ' ', '$', 'u', '3', '2', '(', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', ' ', ' ', 'i', 'f',
 ' ', '(', '!', 'N', 'u', 'm', 'b', 'e', 'r', '.', 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', 'v', 'a', 'l', 'u',
 'e', ')', ' ', '|', '|', ' ', 'v', 'a', 'l', 'u', 'e', ' ', '<', ' ', '0', ' ', '|', '|', ' ', 'v', 'a', 'l', 'u', 'e',
 ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', 't', 'h',
 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p',
 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', ' ', ' ', '}',
 '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'f', '2', '0', '(', 'v', '1', ',', ' ', 'v',
 '2', ')', ' ', '{', '\n', ' ', ' ', '$', 'u', '3', '2', '(', 'v', '1', ')', ';', '\n', ' ', ' ', '$', 'b', 'o', 'o',
 'l', '(', 'v', '2', ')', ';', '\n', ' ', ' ', 'l', 'e', 't', ' ', 'v', '0', ',', ' ', 'v', '3', ',', ' ', 'v', '4',
 ',', ' ', 'v', '5', ',', ' ', 'v', '6', ',', ' ', 'v', '7', ',', ' ', 'v', '8', ',', ' ', 'v', '9', ',', ' ', 'v', '1',
 '0', ',', ' ', 'v', '1', '1', ';', '\n', ' ', ' ', 'v', '3', ' ', '=', ' ', 'v', '2', ';', '\n', ' ', ' ', 'i', 'f',
 ' ', '(', 'v', '3', ')', ' ', '{', '\n', ' ', ' ', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', ' ', ' ', ' ', ' ',
 'v', '9', ' ', '=', ' ', 'v', '1', ';', '\n', ' ', ' ', ' ', ' ', 'v', '8', ' ', '=', ' ', '$', 'g', 't', '(', 'v',
 '9', ',', ' ', '0', ')', ';', '\n', ' ', ' ', ' ', ' ', 'i', 'f', ' ', '(', 'v', '8', ')', ' ', '{', '\n', ' ', ' ',
 ' ', ' ', ' ', ' ', 'v', '1', '0', ' ', '=', ' ', 'v', '1', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ', 'v', '1', '1',
 ' ', '=', ' ', '$', 's', 'u', 'b', '(', 'v', '1', '0', ',', ' ', '1', ')', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ',
 'v', '0', ' ', '=', ' ', 'v', '1', '1', ';', '\n', ' ', ' ', ' ', ' ', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n',
 ' ', ' ', ' ', ' ', ' ', ' ', 'v', '0', ' ', '=', ' ', 'v', '1', ';', '\n', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ',
 ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', '0', ';', '\n', ' ', ' ', '}', '\n', ' ', ' ', 'v', '5', ' ', '=',
 ' ', 'v', '1', ';', '\n', ' ', ' ', 'v', '4', ' ', '=', ' ', '$', 'l', 't', '(', 'v', '5', ',', ' ', '1', '0', ')',
 ';', '\n', ' ', ' ', 'i', 'f', ' ', '(', 'v', '4', ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', 'v', '6', ' ', '=', ' ',
 'v', '1', ';', '\n', ' ', ' ', ' ', ' ', 'v', '7', ' ', '=', ' ', '$', 'a', 'd', 'd', '(', 'v', '6', ',', ' ', '1',
 ')', ';', '\n', ' ', ' ', ' ', ' ', 'v', '0', ' ', '=', ' ', 'v', '7', ';', '\n', ' ', ' ', '}', ' ', 'e', 'l', 's',
 'e', ' ', '{', '\n', ' ', ' ', ' ', ' ', 'v', '0', ' ', '=', ' ', 'v', '1', ';', '\n', ' ', ' ', '}', '\n', ' ', ' ',
 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', '0', ';', '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ',
 '$', 'f', '2', '1', '(', 'v', '1', ',', ' ', 'v', '2', ')', ' ', '{', '\n', ' ', ' ', '$', 'u', '3', '2', '(', 'v',
 '1', ')', ';', '\n', ' ', ' ', '$', 'b', 'o', 'o', 'l', '(', 'v', '2', ')', ';', '\n', ' ', ' ', 'l', 'e', 't', ' ',
 'v', '0', ',', ' ', 'v', '3', ',', ' ', 'v', '4', ',', ' ', 'v', '5', ',', ' ', 'v', '6', ',', ' ', 'v', '7', ';',
 '\n', ' ', ' ', 'v', '4', ' ', '=', ' ', 'v', '1', ';', '\n', ' ', ' ', 'v', '3', ' ', '=', ' ', '{', ' ', 'c', 'o',
 'u', 'n', 't', ':', ' ', 'v', '4', ' ', '}', ';', '\n', ' ', ' ', 'v', '6', ' ', '=', ' ', 'v', '3', ';', '\n', ' ',
 ' ', 'v', '7', ' ', '=', ' ', 'v', '2', ';', '\n', ' ', ' ', 'v', '5', ' ', '=', ' ', '$', 'f', '2', '7', '(', 'v',
 '6', ',', ' ', 'v', '7', ')', ';', '\n', ' ', ' ', 'v', '0', ' ', '=', ' ', 'v', '3', '.', 'c', 'o', 'u', 'n', 't',
 ';', '\n', ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', '0', ';', '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c', 't',
 'i', 'o', 'n', ' ', '$', 'f', '2', '7', '(', 'v', '1', ',', ' ', 'v', '2', ')', ' ', '{', '\n', ' ', ' ', 'l', 'e',
 't', ' ', 'v', '0', ',', ' ', 'v', '3', ',', ' ', 'v', '4', ',', ' ', 'v', '5', ';', '\n', ' ', ' ', 'v', '4', ' ',
 '=', ' ', 'v', '1', '.', 'c', 'o', 'u', 'n', 't', ';', '\n', ' ', ' ', 'v', '5', ' ', '=', ' ', 'v', '2', ';', '\n',
 ' ', ' ', 'v', '3', ' ', '=', ' ', '$', 'f', '2', '0', '(', 'v', '4', ',', ' ', 'v', '5', ')', ';', '\n', ' ', ' ',
 'v', '1', '.', 'c', 'o', 'u', 'n', 't', ' ', '=', ' ', 'v', '3', ';', '\n', ' ', ' ', 'v', '0', ' ', '=', ' ', 'u',
 'n', 'd', 'e', 'f', 'i', 'n', 'e', 'd', ';', '\n', ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', '0', ';', '\n',
 '}', '\n', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 'f', '2', '0', ' ', 'a', 's', ' ', 'u', 'p', 'd',
 'a', 't', 'e', ',', ' ', '$', 'f', '2', '1', ' ', 'a', 's', ' ', 'u', 'p', 'd', 'a', 't', 'e', '_', 'm', 'u', 't', ' ',
 '}', ';', '\n']

theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match0 : javascript0 = include_str "../../dist/default/counter.mjs" := by rfl

def javascript1 : String := "// Generated by the Lean scalar emitter.\nfunction a(x, y) {\n  const value = x + y;\n  if (value > 4294967295) throw new Error(\"Rust panic\");\n  return value;\n}\nfunction s(x, y) {\n  const value = x - y;\n  if (value < 0) throw new Error(\"Rust panic\");\n  return value;\n}\nexport { a as addU32 };\nexport { s as subU32 };\nexport function ltU32(x, y) { return x < y; }\nexport function gtU32(x, y) { return y < x; }\n"

def characters1 : List Char := ['/', '/', ' ', 'G', 'e', 'n', 'e', 'r', 'a', 't', 'e', 'd', ' ', 'b', 'y', ' ', 't', 'h', 'e', ' ', 'L', 'e', 'a', 'n',
 ' ', 's', 'c', 'a', 'l', 'a', 'r', ' ', 'e', 'm', 'i', 't', 't', 'e', 'r', '.', '\n', 'f', 'u', 'n', 'c', 't', 'i',
 'o', 'n', ' ', 'a', '(', 'x', ',', ' ', 'y', ')', ' ', '{', '\n', ' ', ' ', 'c', 'o', 'n', 's', 't', ' ', 'v', 'a',
 'l', 'u', 'e', ' ', '=', ' ', 'x', ' ', '+', ' ', 'y', ';', '\n', ' ', ' ', 'i', 'f', ' ', '(', 'v', 'a', 'l', 'u',
 'e', ' ', '>', ' ', '4', '2', '9', '4', '9', '6', '7', '2', '9', '5', ')', ' ', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e',
 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n',
 ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't',
 'i', 'o', 'n', ' ', 's', '(', 'x', ',', ' ', 'y', ')', ' ', '{', '\n', ' ', ' ', 'c', 'o', 'n', 's', 't', ' ', 'v',
 'a', 'l', 'u', 'e', ' ', '=', ' ', 'x', ' ', '-', ' ', 'y', ';', '\n', ' ', ' ', 'i', 'f', ' ', '(', 'v', 'a', 'l',
 'u', 'e', ' ', '<', ' ', '0', ')', ' ', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(',
 '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n',
 ' ', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', 'a', ' ', 'a', 's',
 ' ', 'a', 'd', 'd', 'U', '3', '2', ' ', '}', ';', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', 's', ' ', 'a',
 's', ' ', 's', 'u', 'b', 'U', '3', '2', ' ', '}', ';', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', 'f', 'u', 'n', 'c',
 't', 'i', 'o', 'n', ' ', 'l', 't', 'U', '3', '2', '(', 'x', ',', ' ', 'y', ')', ' ', '{', ' ', 'r', 'e', 't', 'u', 'r',
 'n', ' ', 'x', ' ', '<', ' ', 'y', ';', ' ', '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', 'f', 'u', 'n', 'c', 't',
 'i', 'o', 'n', ' ', 'g', 't', 'U', '3', '2', '(', 'x', ',', ' ', 'y', ')', ' ', '{', ' ', 'r', 'e', 't', 'u', 'r', 'n',
 ' ', 'y', ' ', '<', ' ', 'x', ';', ' ', '}', '\n']

theorem characters_match1 : String.ofList characters1 = javascript1 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match1 : javascript1 = include_str "../../dist/default/scalar.mjs" := by rfl

def modules : List (String × List Char) := [("counter.mjs", characters0), ("./scalar.mjs", characters1)]

/-- The program the shared JsCore parser reads from those bytes. -/
def program : Program := (parseProgramChars modules).getD []

theorem parses : parseProgramChars modules = some program :=
  eq_some_getD (by decide +kernel)

/-- Both exports compute the counter tree Aeneas exported for the Rust source. -/
theorem update_computes : Computes program "counter.mjs" "update" := by decide_closed_kernel

theorem update_mut_computes : Computes program "counter.mjs" "update_mut" := by decide_closed_kernel

theorem update_implements_model (count : U32) (increment : Bool) :
    Implements (CounterModel.update_count count increment)
      (fun fuel => callExport fuel program "counter.mjs" "update" [.num count.val, .bool increment]) :=
  update_implements update_computes count increment

theorem update_mut_implements_model (count : U32) (increment : Bool) :
    Implements (CounterModel.update_mut count increment)
      (fun fuel => callExport fuel program "counter.mjs" "update_mut" [.num count.val, .bool increment]) :=
  update_mut_implements update_mut_computes count increment

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem update_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter.mjs" "update" inputs = .error .thrown :=
  rejects update_computes inputs bad

theorem update_mut_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter.mjs" "update_mut" inputs = .error .thrown :=
  rejects update_mut_computes inputs bad

/-- The bound proved of the model, for the shipped bytes. -/
theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    ∃ n : U32, n.val ≤ 10 ∧ ∃ fuel h,
      callExport fuel program "counter.mjs" "update_mut" [.num count.val, .bool increment] = .ok (.num n.val, h) :=
  CounterSpec.update_mut_bounded update_mut_computes count increment valid

end CounterArtifact
#print axioms CounterArtifact.update_implements_model
#print axioms CounterArtifact.update_mut_implements_model
#print axioms CounterArtifact.update_rejects
#print axioms CounterArtifact.update_mut_rejects
#print axioms CounterArtifact.update_mut_bounded
