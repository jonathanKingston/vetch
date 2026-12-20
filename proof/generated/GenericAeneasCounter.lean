import JsCoreParse
import AeneasJsCoreCheck
import AeneasScalarArtifact

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000

namespace GenericAeneasCounter
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript0 : String := "function $s0_checkU32($s1_value) {\n\tif (Number.isInteger($s1_value)) {\n\t\tif ($s1_value < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t\tif ($s1_value > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\nfunction $s2_checkBool($s3_value) {\n\tif (typeof $s3_value !== \"boolean\") {\n\t\tthrow new TypeError(\"Expected a Rust bool\");\n\t}\n}\nfunction $s4_checkedAddU32($s5_left, $s6_right) {\n\tconst $s7_sum = $s5_left + $s6_right;\n\tif ($s7_sum > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s7_sum;\n}\nfunction $s8_checkedSubU32($s9_left, $s10_right) {\n\tconst $s11_sum = $s9_left - $s10_right;\n\tif ($s11_sum < 0) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s11_sum;\n}\nfunction $s12_block($s13_argument, $s14_argument) {\n\treturn $s13_argument;\n}\nfunction $s15_block($s16_argument, $s17_argument) {\n\tconst $s18_value = 1;\n\tconst $s19_value = $s8_checkedSubU32($s16_argument, $s18_value);\n\treturn $s19_value;\n}\nfunction $s20_block($s21_argument, $s22_argument) {\n\tconst $s23_value = 0;\n\tconst $s24_value = $s21_argument > $s23_value;\n\tif ($s24_value) {\n\t\treturn $s15_block($s21_argument, $s22_argument);\n\t} else {\n\t\treturn $s12_block($s21_argument, $s22_argument);\n\t}\n}\nfunction $s25_block($s26_argument, $s27_argument) {\n\treturn $s26_argument;\n}\nfunction $s28_block($s29_argument, $s30_argument) {\n\tconst $s31_value = 1;\n\tconst $s32_value = $s4_checkedAddU32($s29_argument, $s31_value);\n\treturn $s32_value;\n}\nfunction $s33_block($s34_argument, $s35_argument) {\n\tconst $s36_value = 10;\n\tconst $s37_value = $s34_argument < $s36_value;\n\tif ($s37_value) {\n\t\treturn $s28_block($s34_argument, $s35_argument);\n\t} else {\n\t\treturn $s25_block($s34_argument, $s35_argument);\n\t}\n}\nfunction $s38_block($s39_argument, $s40_argument) {\n\tif ($s40_argument) {\n\t\treturn $s33_block($s39_argument, $s40_argument);\n\t} else {\n\t\treturn $s20_block($s39_argument, $s40_argument);\n\t}\n}\nfunction $s41_entry($s42_argument, $s43_argument) {\n\t$s0_checkU32($s42_argument);\n\t$s2_checkBool($s43_argument);\n\treturn $s38_block($s42_argument, $s43_argument);\n}\nfunction $s44_entry($s45_argument, $s46_argument) {\n\t$s0_checkU32($s45_argument);\n\t$s2_checkBool($s46_argument);\n\treturn $s38_block($s45_argument, $s46_argument);\n}\nexport { $s41_entry as update };\nexport { $s44_entry as update_mut };\n"

def characters0 : List Char := ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2', '(', '$', 's',
 '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 'N', 'u', 'm', 'b', 'e', 'r', '.',
 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ')', ' ', '{',
 '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '<', ' ', '0', ')', ' ', '{',
 '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o',
 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"',
 ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e',
 ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r',
 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e',
 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '\t', '}', '\n',
 '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R',
 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R',
 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o',
 'n', ' ', '$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '3', '_', 'v', 'a', 'l', 'u',
 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 't', 'y', 'p', 'e', 'o', 'f', ' ', '$', 's', '3', '_', 'v', 'a',
 'l', 'u', 'e', ' ', '!', '=', '=', ' ', '\"', 'b', 'o', 'o', 'l', 'e', 'a', 'n', '\"', ')', ' ', '{', '\n', '\t', '\t',
 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x',
 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'b', 'o', 'o', 'l', '\"', ')', ';', '\n', '\t',
 '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e',
 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$', 's', '5', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '6', '_', 'r', 'i',
 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '_', 's', 'u', 'm', ' ', '=',
 ' ', '$', 's', '5', '_', 'l', 'e', 'f', 't', ' ', '+', ' ', '$', 's', '6', '_', 'r', 'i', 'g', 'h', 't', ';', '\n',
 '\t', 'i', 'f', ' ', '(', '$', 's', '7', '_', 's', 'u', 'm', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f',
 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r',
 '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e',
 ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '7', '_', 's', 'u', 'm', ';', '\n', '}', '\n',
 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U',
 '3', '2', '(', '$', 's', '9', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ')',
 ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's',
 '9', '_', 'l', 'e', 'f', 't', ' ', '-', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i',
 'f', ' ', '(', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', 't', 'h',
 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n',
 'i', 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r',
 'n', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ',
 '$', 's', '1', '2', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '1', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't',
 ',', ' ', '$', 's', '1', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'r', 'e', 't',
 'u', 'r', 'n', ' ', '$', 's', '1', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '}', '\n', 'f', 'u',
 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '1', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '1', '6', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '1', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ',
 '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '8', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '1',
 ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '9', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$',
 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2', '(', '$', 's', '1', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '1', '8', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '9', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '2', '3', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '0', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '2', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '2', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ' ', '>', ' ', '$', 's', '2', '3', '_', 'v', 'a', 'l', 'u', 'e',
 ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '2', '4', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', '\t',
 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';',
 '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1',
 '2', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';',
 '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '8', '_', 'b', 'l', 'o', 'c', 'k', '(',
 '$', 's', '2', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '0', '_', 'a', 'r', 'g', 'u',
 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '1', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '1', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '2', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$',
 's', '2', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '1', '_', 'v', 'a', 'l', 'u', 'e',
 ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '2', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n',
 '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '3', '3', '_', 'b', 'l', 'o', 'c', 'k', '(', '$',
 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '6', '_', 'v', 'a', 'l', 'u',
 'e', ' ', '=', ' ', '1', '0', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '7', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ' ', '<', ' ', '$', 's', '3',
 '6', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '3', '7', '_', 'v', 'a', 'l', 'u',
 'e', ')', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r', 'e',
 't', 'u', 'r', 'n', ' ', '$', 's', '2', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '4', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n',
 '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '0', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '4', '0', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '3', '_',
 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4',
 '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n',
 '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3',
 '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n',
 't', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '1', '_',
 'e', 'n', 't', 'r', 'y', '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4',
 '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e', 'c',
 'k', 'U', '3', '2', '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '$',
 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '4', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e',
 'n', 't', ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c', 'k',
 '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '3', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '4',
 '_', 'e', 'n', 't', 'r', 'y', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's',
 '4', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e',
 'c', 'k', 'U', '3', '2', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t',
 '$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '4', '6', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 's', '4',
 '1', '_', 'e', 'n', 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd', 'a', 't', 'e', ' ', '}', ';', '\n', 'e', 'x',
 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 's', '4', '4', '_', 'e', 'n', 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd',
 'a', 't', 'e', '_', 'm', 'u', 't', ' ', '}', ';', '\n']

theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match0 : javascript0 = include_str "../../dist/counter-aeneas.mjs" := by rfl

def modules : List (String × List Char) := [("counter-aeneas.mjs", characters0)]

/-- The program the shared JsCore parser reads from those bytes. -/
def program : Program := (parseProgramChars modules).getD []

theorem parses : parseProgramChars modules = some program :=
  eq_some_getD (by decide +kernel)

/-- Record field names, the functions calls may inline, and whether JavaScript `+`
may stand for a checked Rust addition (then overflow is not claimed to throw). -/
def tab : AeneasJsCoreCheck.Tab where
  names := fun _ => none
  fns := fun _ => none
  lax := false

/-- The tree the symbolic executor reads from the export `update`. -/
def e0_update_tree : Tree := ((symExport 1000 program "counter-aeneas.mjs" "update" [.u32, .bool]).map Tree.canon).getD Tree.panic

theorem e0_update_computes :
    (symExport 1000 program "counter-aeneas.mjs" "update" [.u32, .bool]).map Tree.canon = some e0_update_tree.canon := by
  decide +kernel

/-- The checker relates that tree to the tree Aeneas exported for `CounterModel.update_count`. -/
theorem e0_update_checks : AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)
    (AeneasJsCoreCheck.params 2) AeneasScalarArtifact.program e0_update_tree = true :=
  AeneasJsCoreCheck.of_kernelOnly (by decide +kernel)

/-- Calling `update` returns what `CounterModel.update_count` returns, and throws where it panics. -/
theorem e0_update_agrees (p0 : U32) (p1 : Bool) :
    (∀ r, _root_.CounterModel.update_count p0 p1 = .ok r →
      ∃ fuel w h, callExport fuel program "counter-aeneas.mjs" "update" ([AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1].map AeneasJsCoreRead.input) = .ok (w, h) ∧
        AeneasJsCoreCheck.Returns tab (AeneasScalar.Value.uint r) w h) ∧
    (∀ err, _root_.CounterModel.update_count p0 p1 = .fail err → AeneasJsCoreCheck.Claim tab.lax err →
      ∃ fuel, callExport fuel program "counter-aeneas.mjs" "update" ([AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1].map AeneasJsCoreRead.input) = .error .thrown) :=
  AeneasJsCoreCheck.export_agrees_single e0_update_computes tab (fun _ => rfl) 1 e0_update_checks [AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1]
    (by simp [AeneasJsCoreRead.Good]) rfl AeneasScalar.Value.uint (AeneasScalarArtifact.source_eq p0 p1)

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem e0_update_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter-aeneas.mjs" "update" inputs = .error .thrown :=
  rejects_of e0_update_computes inputs bad

/-- The tree the symbolic executor reads from the export `update_mut`. -/
def e0_update_mut_tree : Tree := ((symExport 1000 program "counter-aeneas.mjs" "update_mut" [.u32, .bool]).map Tree.canon).getD Tree.panic

theorem e0_update_mut_computes :
    (symExport 1000 program "counter-aeneas.mjs" "update_mut" [.u32, .bool]).map Tree.canon = some e0_update_mut_tree.canon := by
  decide +kernel

/-- The checker relates that tree to the tree Aeneas exported for `CounterModel.update_count`. -/
theorem e0_update_mut_checks : AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)
    (AeneasJsCoreCheck.params 2) AeneasScalarArtifact.program e0_update_mut_tree = true :=
  AeneasJsCoreCheck.of_kernelOnly (by decide +kernel)

/-- Calling `update_mut` returns what `CounterModel.update_count` returns, and throws where it panics. -/
theorem e0_update_mut_agrees (p0 : U32) (p1 : Bool) :
    (∀ r, _root_.CounterModel.update_count p0 p1 = .ok r →
      ∃ fuel w h, callExport fuel program "counter-aeneas.mjs" "update_mut" ([AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1].map AeneasJsCoreRead.input) = .ok (w, h) ∧
        AeneasJsCoreCheck.Returns tab (AeneasScalar.Value.uint r) w h) ∧
    (∀ err, _root_.CounterModel.update_count p0 p1 = .fail err → AeneasJsCoreCheck.Claim tab.lax err →
      ∃ fuel, callExport fuel program "counter-aeneas.mjs" "update_mut" ([AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1].map AeneasJsCoreRead.input) = .error .thrown) :=
  AeneasJsCoreCheck.export_agrees_single e0_update_mut_computes tab (fun _ => rfl) 1 e0_update_mut_checks [AeneasScalar.Value.uint p0, AeneasScalar.Value.boolean p1]
    (by simp [AeneasJsCoreRead.Good]) rfl AeneasScalar.Value.uint (AeneasScalarArtifact.source_eq p0 p1)

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem e0_update_mut_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter-aeneas.mjs" "update_mut" inputs = .error .thrown :=
  rejects_of e0_update_mut_computes inputs bad

end GenericAeneasCounter
#print axioms GenericAeneasCounter.e0_update_agrees
#print axioms GenericAeneasCounter.e0_update_rejects
#print axioms GenericAeneasCounter.e0_update_mut_agrees
#print axioms GenericAeneasCounter.e0_update_mut_rejects
