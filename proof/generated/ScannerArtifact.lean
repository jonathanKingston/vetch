import JsCore.Reflect
import JsCoreDecide
import ScannerCheck

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000

namespace ScannerArtifact
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar ScannerCheck

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript0 : String := "function $a($b) {\n\tif (Number.isInteger($b)) {\n\t\tif ($b < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t\tif ($b > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\nfunction $d($e) {\n\treturn {\n\t\t[\"phase\"]: $e[0],\n\t\t[\"headings\"]: $e[1]\n\t};\n}\nfunction $f($g, $h) {\n\tconst $i = $g + $h;\n\tif ($i > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $i;\n}\nfunction $j($k, $l, $m) {\n\tlet $n = $k;\n\tlet $o = $l;\n\tlet $p = $m;\n\tlet $q = 0;\n\twhile (true) {\n\t\tconst $r = $n.length;\n\t\tconst $s = $q < $r;\n\t\tif (!$s) {\n\t\t\treturn [$o, $p];\n\t\t}\n\t\tlet $t = $q;\n\t\tif (!(typeof $t === \"bigint\" || Number.isInteger($t)) || $t < 0 || $t >= 0xffffffff) {\n\t\t\tthrow new Error(\"Rust panic\");\n\t\t}\n\t\tif (typeof $t === \"bigint\") {\n\t\t\t$t = Number($t);\n\t\t}\n\t\tconst $u = $n[$t];\n\t\tconst $v = $f($q, 1);\n\t\tif ($u === 10) {\n\t\t\t$o = 0;\n\t\t\t$q = $v;\n\t\t\tcontinue;\n\t\t}\n\t\tif ($u === 35) {\n\t\t\tconst $w = $o === 0;\n\t\t\tif ($w) {\n\t\t\t\t$o = 1;\n\t\t\t\t$q = $v;\n\t\t\t\tcontinue;\n\t\t\t}\n\t\t\t$o = 2;\n\t\t\t$q = $v;\n\t\t\tcontinue;\n\t\t}\n\t\tif (!($u === 32)) {\n\t\t\t$o = 2;\n\t\t\t$q = $v;\n\t\t\tcontinue;\n\t\t}\n\t\tconst $x = $o === 1;\n\t\tif (!$x) {\n\t\t\t$o = 2;\n\t\t\t$q = $v;\n\t\t\tcontinue;\n\t\t}\n\t\tconst $y = $f($p, 1);\n\t\t$o = 2;\n\t\t$p = $y;\n\t\t$q = $v;\n\t\tcontinue;\n\t}\n}\nfunction $z($A, $B, $C) {\n\tif (!($A instanceof Uint8Array) || $A.length > 0xffffffff) {\n\t\tthrow new TypeError(\"Expected a Rust byte slice\");\n\t}\n\t$a($B);\n\t$a($C);\n\treturn $d($j($A, $B, $C));\n}\nexport { $z as scan };\n"

def characters0 : List Char := ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'a', '(', '$', 'b', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(',
 'N', 'u', 'm', 'b', 'e', 'r', '.', 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', '$', 'b', ')', ')', ' ', '{',
 '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 'b', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h',
 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p',
 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '\t', '}',
 '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 'b', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')',
 ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r',
 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3',
 '2', '\"', ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 't',
 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x',
 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '}',
 '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'd', '(', '$', 'e', ')', ' ', '{', '\n', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '{', '\n', '\t', '\t', '[', '\"', 'p', 'h', 'a', 's', 'e', '\"', ']', ':', ' ', '$', 'e',
 '[', '0', ']', ',', '\n', '\t', '\t', '[', '\"', 'h', 'e', 'a', 'd', 'i', 'n', 'g', 's', '\"', ']', ':', ' ', '$', 'e',
 '[', '1', ']', '\n', '\t', '}', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 'f', '(', '$',
 'g', ',', ' ', '$', 'h', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'i', ' ', '=', ' ', '$', 'g',
 ' ', '+', ' ', '$', 'h', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 'i', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f',
 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r',
 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l',
 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 'i', ';', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 'j', '(', '$', 'k', ',', ' ', '$', 'l', ',', ' ', '$', 'm', ')', ' ', '{', '\n',
 '\t', 'l', 'e', 't', ' ', '$', 'n', ' ', '=', ' ', '$', 'k', ';', '\n', '\t', 'l', 'e', 't', ' ', '$', 'o', ' ', '=',
 ' ', '$', 'l', ';', '\n', '\t', 'l', 'e', 't', ' ', '$', 'p', ' ', '=', ' ', '$', 'm', ';', '\n', '\t', 'l', 'e', 't',
 ' ', '$', 'q', ' ', '=', ' ', '0', ';', '\n', '\t', 'w', 'h', 'i', 'l', 'e', ' ', '(', 't', 'r', 'u', 'e', ')', ' ',
 '{', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'r', ' ', '=', ' ', '$', 'n', '.', 'l', 'e', 'n', 'g', 't',
 'h', ';', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', ' ', '=', ' ', '$', 'q', ' ', '<', ' ', '$', 'r',
 ';', '\n', '\t', '\t', 'i', 'f', ' ', '(', '!', '$', 's', ')', ' ', '{', '\n', '\t', '\t', '\t', 'r', 'e', 't', 'u',
 'r', 'n', ' ', '[', '$', 'o', ',', ' ', '$', 'p', ']', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'l', 'e', 't',
 ' ', '$', 't', ' ', '=', ' ', '$', 'q', ';', '\n', '\t', '\t', 'i', 'f', ' ', '(', '!', '(', 't', 'y', 'p', 'e', 'o',
 'f', ' ', '$', 't', ' ', '=', '=', '=', ' ', '\"', 'b', 'i', 'g', 'i', 'n', 't', '\"', ' ', '|', '|', ' ', 'N', 'u',
 'm', 'b', 'e', 'r', '.', 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', '$', 't', ')', ')', ' ', '|', '|', ' ', '$',
 't', ' ', '<', ' ', '0', ' ', '|', '|', ' ', '$', 't', ' ', '>', '=', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f',
 'f', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r',
 '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t',
 'i', 'f', ' ', '(', 't', 'y', 'p', 'e', 'o', 'f', ' ', '$', 't', ' ', '=', '=', '=', ' ', '\"', 'b', 'i', 'g', 'i',
 'n', 't', '\"', ')', ' ', '{', '\n', '\t', '\t', '\t', '$', 't', ' ', '=', ' ', 'N', 'u', 'm', 'b', 'e', 'r', '(', '$',
 't', ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'u', ' ', '=', ' ', '$',
 'n', '[', '$', 't', ']', ';', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'v', ' ', '=', ' ', '$', 'f', '(',
 '$', 'q', ',', ' ', '1', ')', ';', '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 'u', ' ', '=', '=', '=', ' ', '1', '0',
 ')', ' ', '{', '\n', '\t', '\t', '\t', '$', 'o', ' ', '=', ' ', '0', ';', '\n', '\t', '\t', '\t', '$', 'q', ' ', '=',
 ' ', '$', 'v', ';', '\n', '\t', '\t', '\t', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ';', '\n', '\t', '\t', '}', '\n',
 '\t', '\t', 'i', 'f', ' ', '(', '$', 'u', ' ', '=', '=', '=', ' ', '3', '5', ')', ' ', '{', '\n', '\t', '\t', '\t',
 'c', 'o', 'n', 's', 't', ' ', '$', 'w', ' ', '=', ' ', '$', 'o', ' ', '=', '=', '=', ' ', '0', ';', '\n', '\t', '\t',
 '\t', 'i', 'f', ' ', '(', '$', 'w', ')', ' ', '{', '\n', '\t', '\t', '\t', '\t', '$', 'o', ' ', '=', ' ', '1', ';',
 '\n', '\t', '\t', '\t', '\t', '$', 'q', ' ', '=', ' ', '$', 'v', ';', '\n', '\t', '\t', '\t', '\t', 'c', 'o', 'n', 't',
 'i', 'n', 'u', 'e', ';', '\n', '\t', '\t', '\t', '}', '\n', '\t', '\t', '\t', '$', 'o', ' ', '=', ' ', '2', ';', '\n',
 '\t', '\t', '\t', '$', 'q', ' ', '=', ' ', '$', 'v', ';', '\n', '\t', '\t', '\t', 'c', 'o', 'n', 't', 'i', 'n', 'u',
 'e', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'i', 'f', ' ', '(', '!', '(', '$', 'u', ' ', '=', '=', '=', ' ',
 '3', '2', ')', ')', ' ', '{', '\n', '\t', '\t', '\t', '$', 'o', ' ', '=', ' ', '2', ';', '\n', '\t', '\t', '\t', '$',
 'q', ' ', '=', ' ', '$', 'v', ';', '\n', '\t', '\t', '\t', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ';', '\n', '\t',
 '\t', '}', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'x', ' ', '=', ' ', '$', 'o', ' ', '=', '=', '=', ' ',
 '1', ';', '\n', '\t', '\t', 'i', 'f', ' ', '(', '!', '$', 'x', ')', ' ', '{', '\n', '\t', '\t', '\t', '$', 'o', ' ',
 '=', ' ', '2', ';', '\n', '\t', '\t', '\t', '$', 'q', ' ', '=', ' ', '$', 'v', ';', '\n', '\t', '\t', '\t', 'c', 'o',
 'n', 't', 'i', 'n', 'u', 'e', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 'y',
 ' ', '=', ' ', '$', 'f', '(', '$', 'p', ',', ' ', '1', ')', ';', '\n', '\t', '\t', '$', 'o', ' ', '=', ' ', '2', ';',
 '\n', '\t', '\t', '$', 'p', ' ', '=', ' ', '$', 'y', ';', '\n', '\t', '\t', '$', 'q', ' ', '=', ' ', '$', 'v', ';',
 '\n', '\t', '\t', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c',
 't', 'i', 'o', 'n', ' ', '$', 'z', '(', '$', 'A', ',', ' ', '$', 'B', ',', ' ', '$', 'C', ')', ' ', '{', '\n', '\t',
 'i', 'f', ' ', '(', '!', '(', '$', 'A', ' ', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', 'o', 'f', ' ', 'U', 'i', 'n', 't',
 '8', 'A', 'r', 'r', 'a', 'y', ')', ' ', '|', '|', ' ', '$', 'A', '.', 'l', 'e', 'n', 'g', 't', 'h', ' ', '>', ' ', '0',
 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e',
 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a',
 ' ', 'R', 'u', 's', 't', ' ', 'b', 'y', 't', 'e', ' ', 's', 'l', 'i', 'c', 'e', '\"', ')', ';', '\n', '\t', '}', '\n',
 '\t', '$', 'a', '(', '$', 'B', ')', ';', '\n', '\t', '$', 'a', '(', '$', 'C', ')', ';', '\n', '\t', 'r', 'e', 't', 'u',
 'r', 'n', ' ', '$', 'd', '(', '$', 'j', '(', '$', 'A', ',', ' ', '$', 'B', ',', ' ', '$', 'C', ')', ')', ';', '\n',
 '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 'z', ' ', 'a', 's', ' ', 's', 'c', 'a', 'n', ' ', '}',
 ';', '\n']

theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match0 : javascript0 = include_str "../../dist/scanner.mjs" := by rfl

def modules : List (String × List Char) := [("scanner.mjs", characters0)]

/-- The program the shared JsCore parser reads from those bytes. -/
def program : Program := [("scanner.mjs", jsCoreModule! javascript0)]

theorem parses : parseProgramChars modules = some program :=
  by check_js_parse

/-- The `scan` export computes the scanner tree. -/
theorem scan_computes : Computes program "scanner.mjs" := by decide_closed_kernel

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
#print axioms ScannerArtifact.parses
