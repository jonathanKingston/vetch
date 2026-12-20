import JsCoreParse
import ScannerCheck

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000

namespace ScannerArtifact
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar ScannerCheck

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript0 : String := "// Generated from Charon LLBC.\nimport { addU32 as $add } from \"./scalar-add.mjs\";\n\nfunction $bytes(value) {\n  if (!(value instanceof Uint8Array) || value.length > 0xffffffff) {\n    throw new TypeError(\"Expected a Rust byte slice\");\n  }\n}\n\nfunction $u32(value) {\n  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {\n    throw new RangeError(\"Expected a Rust u32\");\n  }\n}\n\nfunction $rust_scan(chunk, phase, headings) {\n  $bytes(chunk);\n  $u32(phase);\n  $u32(headings);\n  let v0, offset, byte;\n  offset = 0;\n  $loop0: while (offset < chunk.length) {\n    byte = chunk[offset];\n    offset += 1;\n    switch (byte) {\n      case 10: {\n        phase = 0;\n        continue $loop0;\n      }\n      case 35: {\n        if (phase === 0) {\n          phase = 1;\n          continue $loop0;\n        }\n        break;\n      }\n      case 32: {\n        if (phase === 1) {\n          headings = ($add(headings, 1));\n        }\n        break;\n      }\n      default: {\n        break;\n      }\n    }\n    phase = 2;\n  }\n  return { phase: phase, headings: headings };\n}\n\nexport { $rust_scan as scan };\n"

def characters0 : List Char := ['/', '/', ' ', 'G', 'e', 'n', 'e', 'r', 'a', 't', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', 'C', 'h', 'a', 'r', 'o', 'n',
 ' ', 'L', 'L', 'B', 'C', '.', '\n', 'i', 'm', 'p', 'o', 'r', 't', ' ', '{', ' ', 'a', 'd', 'd', 'U', '3', '2', ' ',
 'a', 's', ' ', '$', 'a', 'd', 'd', ' ', '}', ' ', 'f', 'r', 'o', 'm', ' ', '\"', '.', '/', 's', 'c', 'a', 'l', 'a',
 'r', '-', 'a', 'd', 'd', '.', 'm', 'j', 's', '\"', ';', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$',
 'b', 'y', 't', 'e', 's', '(', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', ' ', ' ', 'i', 'f', ' ', '(', '!', '(',
 'v', 'a', 'l', 'u', 'e', ' ', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', 'o', 'f', ' ', 'U', 'i', 'n', 't', '8', 'A', 'r',
 'r', 'a', 'y', ')', ' ', '|', '|', ' ', 'v', 'a', 'l', 'u', 'e', '.', 'l', 'e', 'n', 'g', 't', 'h', ' ', '>', ' ', '0',
 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', 't', 'h', 'r', 'o', 'w', ' ',
 'n', 'e', 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd',
 ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'b', 'y', 't', 'e', ' ', 's', 'l', 'i', 'c', 'e', '\"', ')', ';', '\n', ' ',
 ' ', '}', '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'u', '3', '2', '(', 'v', 'a', 'l',
 'u', 'e', ')', ' ', '{', '\n', ' ', ' ', 'i', 'f', ' ', '(', '!', 'N', 'u', 'm', 'b', 'e', 'r', '.', 'i', 's', 'I',
 'n', 't', 'e', 'g', 'e', 'r', '(', 'v', 'a', 'l', 'u', 'e', ')', ' ', '|', '|', ' ', 'v', 'a', 'l', 'u', 'e', ' ', '<',
 ' ', '0', ' ', '|', '|', ' ', 'v', 'a', 'l', 'u', 'e', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f',
 ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e',
 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ',
 'u', '3', '2', '\"', ')', ';', '\n', ' ', ' ', '}', '\n', '}', '\n', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ',
 '$', 'r', 'u', 's', 't', '_', 's', 'c', 'a', 'n', '(', 'c', 'h', 'u', 'n', 'k', ',', ' ', 'p', 'h', 'a', 's', 'e', ',',
 ' ', 'h', 'e', 'a', 'd', 'i', 'n', 'g', 's', ')', ' ', '{', '\n', ' ', ' ', '$', 'b', 'y', 't', 'e', 's', '(', 'c',
 'h', 'u', 'n', 'k', ')', ';', '\n', ' ', ' ', '$', 'u', '3', '2', '(', 'p', 'h', 'a', 's', 'e', ')', ';', '\n', ' ',
 ' ', '$', 'u', '3', '2', '(', 'h', 'e', 'a', 'd', 'i', 'n', 'g', 's', ')', ';', '\n', ' ', ' ', 'l', 'e', 't', ' ',
 'v', '0', ',', ' ', 'o', 'f', 'f', 's', 'e', 't', ',', ' ', 'b', 'y', 't', 'e', ';', '\n', ' ', ' ', 'o', 'f', 'f',
 's', 'e', 't', ' ', '=', ' ', '0', ';', '\n', ' ', ' ', '$', 'l', 'o', 'o', 'p', '0', ':', ' ', 'w', 'h', 'i', 'l',
 'e', ' ', '(', 'o', 'f', 'f', 's', 'e', 't', ' ', '<', ' ', 'c', 'h', 'u', 'n', 'k', '.', 'l', 'e', 'n', 'g', 't', 'h',
 ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', 'b', 'y', 't', 'e', ' ', '=', ' ', 'c', 'h', 'u', 'n', 'k', '[', 'o', 'f',
 'f', 's', 'e', 't', ']', ';', '\n', ' ', ' ', ' ', ' ', 'o', 'f', 'f', 's', 'e', 't', ' ', '+', '=', ' ', '1', ';',
 '\n', ' ', ' ', ' ', ' ', 's', 'w', 'i', 't', 'c', 'h', ' ', '(', 'b', 'y', 't', 'e', ')', ' ', '{', '\n', ' ', ' ',
 ' ', ' ', ' ', ' ', 'c', 'a', 's', 'e', ' ', '1', '0', ':', ' ', '{', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ',
 'p', 'h', 'a', 's', 'e', ' ', '=', ' ', '0', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'c', 'o', 'n', 't',
 'i', 'n', 'u', 'e', ' ', '$', 'l', 'o', 'o', 'p', '0', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ',
 ' ', ' ', ' ', ' ', 'c', 'a', 's', 'e', ' ', '3', '5', ':', ' ', '{', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ',
 'i', 'f', ' ', '(', 'p', 'h', 'a', 's', 'e', ' ', '=', '=', '=', ' ', '0', ')', ' ', '{', '\n', ' ', ' ', ' ', ' ',
 ' ', ' ', ' ', ' ', ' ', ' ', 'p', 'h', 'a', 's', 'e', ' ', '=', ' ', '1', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ',
 ' ', ' ', ' ', ' ', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ' ', '$', 'l', 'o', 'o', 'p', '0', ';', '\n', ' ', ' ',
 ' ', ' ', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'b', 'r', 'e', 'a', 'k', ';', '\n',
 ' ', ' ', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', ' ', ' ', 'c', 'a', 's', 'e', ' ', '3', '2', ':', ' ',
 '{', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'i', 'f', ' ', '(', 'p', 'h', 'a', 's', 'e', ' ', '=', '=', '=',
 ' ', '1', ')', ' ', '{', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'h', 'e', 'a', 'd', 'i', 'n', 'g',
 's', ' ', '=', ' ', '(', '$', 'a', 'd', 'd', '(', 'h', 'e', 'a', 'd', 'i', 'n', 'g', 's', ',', ' ', '1', ')', ')', ';',
 '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'b', 'r', 'e', 'a',
 'k', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', ' ', ' ', 'd', 'e', 'f', 'a', 'u', 'l',
 't', ':', ' ', '{', '\n', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'b', 'r', 'e', 'a', 'k', ';', '\n', ' ', ' ', ' ',
 ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', '}', '\n', ' ', ' ', ' ', ' ', 'p', 'h', 'a', 's', 'e', ' ', '=', ' ',
 '2', ';', '\n', ' ', ' ', '}', '\n', ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', '{', ' ', 'p', 'h', 'a', 's', 'e',
 ':', ' ', 'p', 'h', 'a', 's', 'e', ',', ' ', 'h', 'e', 'a', 'd', 'i', 'n', 'g', 's', ':', ' ', 'h', 'e', 'a', 'd', 'i',
 'n', 'g', 's', ' ', '}', ';', '\n', '}', '\n', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 'r', 'u', 's',
 't', '_', 's', 'c', 'a', 'n', ' ', 'a', 's', ' ', 's', 'c', 'a', 'n', ' ', '}', ';', '\n']

theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match0 : javascript0 = include_str "../../dist/scanner.mjs" := by rfl

def javascript1 : String := "// Generated by the Lean scalar emitter.\nfunction a(x, y) {\n  const value = x + y;\n  if (value > 4294967295) throw new Error(\"Rust panic\");\n  return value;\n}\nexport { a as addU32 };\n"

def characters1 : List Char := ['/', '/', ' ', 'G', 'e', 'n', 'e', 'r', 'a', 't', 'e', 'd', ' ', 'b', 'y', ' ', 't', 'h', 'e', ' ', 'L', 'e', 'a', 'n',
 ' ', 's', 'c', 'a', 'l', 'a', 'r', ' ', 'e', 'm', 'i', 't', 't', 'e', 'r', '.', '\n', 'f', 'u', 'n', 'c', 't', 'i',
 'o', 'n', ' ', 'a', '(', 'x', ',', ' ', 'y', ')', ' ', '{', '\n', ' ', ' ', 'c', 'o', 'n', 's', 't', ' ', 'v', 'a',
 'l', 'u', 'e', ' ', '=', ' ', 'x', ' ', '+', ' ', 'y', ';', '\n', ' ', ' ', 'i', 'f', ' ', '(', 'v', 'a', 'l', 'u',
 'e', ' ', '>', ' ', '4', '2', '9', '4', '9', '6', '7', '2', '9', '5', ')', ' ', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e',
 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n',
 ' ', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'e', 'x', 'p', 'o', 'r',
 't', ' ', '{', ' ', 'a', ' ', 'a', 's', ' ', 'a', 'd', 'd', 'U', '3', '2', ' ', '}', ';', '\n']

theorem characters_match1 : String.ofList characters1 = javascript1 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match1 : javascript1 = include_str "../../dist/scalar-add.mjs" := by rfl

def modules : List (String × List Char) := [("scanner.mjs", characters0), ("./scalar-add.mjs", characters1)]

/-- The program the shared JsCore parser reads from those bytes. -/
def program : Program := (parseProgramChars modules).getD []

theorem parses : parseProgramChars modules = some program :=
  eq_some_getD (by decide +kernel)

/-- The `scan` export computes the scanner tree. -/
theorem scan_computes : Computes program "scanner.mjs" := by decide +kernel

/-- For every byte chunk and `u32` state, the shipped module computes the
    heading-marker state machine, or throws on heading-count overflow. -/
theorem scan_implements_spec (bytes : List Nat) (phase headings : Nat)
    (small : bytes.length ≤ u32Max) (isBytes : ∀ b ∈ bytes, b ≤ 255)
    (validPhase : phase ≤ u32Max) (validHeadings : headings ≤ u32Max) :
    Behaves program "scanner.mjs" bytes phase headings (ScannerJs.scanBytes bytes phase headings) :=
  implements_spec scan_computes bytes phase headings small isBytes validPhase validHeadings

/-- The shipped module implements the Aeneas model of `src/scanner.rs`. -/
theorem scan_implements_model (chunk : Slice U8) (phase headings : U32)
    (small : chunk.length ≤ U32.max) :
    ModelRel program "scanner.mjs" chunk phase headings (MarkdownModel.scan chunk phase headings) :=
  implements_model scan_computes chunk phase headings small

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem scan_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 3 (allocateAll [] inputs).1) [.bytes, .u32, .u32] = false) :
    ∃ fuel, callExport fuel program "scanner.mjs" "scan" inputs = .error .thrown :=
  rejects scan_computes inputs bad

/-- With a valid phase and room for one heading per byte, the shipped module
    returns normally with a phase in `0..=2`. -/
theorem scan_bounded (chunk : Slice U8) (phase headings : U32)
    (small : chunk.length ≤ U32.max) (valid : phase.val ≤ 2)
    (room : headings.val + chunk.length ≤ U32.max) :
    ∃ p h : Nat, p ≤ 2 ∧ Returns program "scanner.mjs" (ScannerValidation.bytesOf chunk) phase.val headings.val p h :=
  bounded scan_computes chunk phase headings small valid room

/-- Feeding each returned state into the next call, any chunking of a stream
    gives the result of scanning the concatenated bytes. -/
theorem stream_implements_spec (chunks : List (List Nat)) (phase headings : Nat)
    (ok : ∀ c ∈ chunks, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255)
    (validPhase : phase ≤ u32Max) (validHeadings : headings ≤ u32Max) :
    Stream program "scanner.mjs" chunks phase headings (ScannerJs.scanBytes chunks.flatten phase headings) := by
  rw [← ScannerSpec.scanChunks_flatten]
  exact stream_spec scan_computes chunks phase headings ok validPhase validHeadings

/-- From the initial state, the shipped module counts exactly the line-start
    `# ` markers of the whole stream, however it is chunked. -/
theorem stream_counts_markers (chunks : List (List Nat))
    (ok : ∀ c ∈ chunks, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255) :
    Stream program "scanner.mjs" chunks 0 0
      (if ScannerSpec.markers true chunks.flatten ≤ u32Max then
        some (ScannerSpec.endPhase 0 chunks.flatten, ScannerSpec.markers true chunks.flatten)
      else none) :=
  ScannerCheck.stream_counts_markers scan_computes chunks ok

end ScannerArtifact

#print axioms ScannerArtifact.scan_implements_spec
#print axioms ScannerArtifact.scan_implements_model
#print axioms ScannerArtifact.scan_rejects
#print axioms ScannerArtifact.scan_bounded
#print axioms ScannerArtifact.stream_implements_spec
#print axioms ScannerArtifact.stream_counts_markers
