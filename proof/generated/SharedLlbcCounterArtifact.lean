import JsCore.Reflect
import JsCoreDecide
import CounterSpec

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000

namespace SharedLlbcCounterArtifact
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar CounterSpec

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript0 : String := "function $s0_checkU32($s1_value) {\n\tif (Number.isInteger($s1_value)) {\n\t\tif ($s1_value < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t\tif ($s1_value > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\nfunction $s2_checkBool($s3_value) {\n\tif (typeof $s3_value !== \"boolean\") {\n\t\tthrow new TypeError(\"Expected a Rust bool\");\n\t}\n}\nfunction $s4_recordObject($s5_record) {\n\treturn { [\"count\"]: $s5_record[0] };\n}\nfunction $s6_recordCopy($s7_record) {\n\treturn [$s7_record[0]];\n}\nfunction $s11_checkedAddU32($s12_left, $s13_right) {\n\tconst $s14_sum = $s12_left + $s13_right;\n\tif ($s14_sum > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s14_sum;\n}\nfunction $s15_checkedSubU32($s16_left, $s17_right) {\n\tconst $s18_sum = $s16_left - $s17_right;\n\tif ($s18_sum < 0) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s18_sum;\n}\nfunction $s19_block($s20_argument, $s21_argument, $s22_argument, $s23_argument, $s24_argument) {\n\tconst $s25_value = $s20_argument;\n\tconst $s26_value = 1;\n\tconst $s27_value = $s11_checkedAddU32($s25_value, $s26_value);\n\tconst $s28_value = $s27_value;\n\treturn $s28_value;\n}\nfunction $s29_block($s30_argument, $s31_argument, $s32_argument, $s33_argument, $s34_argument) {\n\tconst $s35_value = $s30_argument;\n\treturn $s35_value;\n}\nfunction $s36_block($s37_argument, $s38_argument, $s39_argument) {\n\tconst $s40_value = $s37_argument;\n\tconst $s41_value = 10;\n\tconst $s42_value = $s40_value < $s41_value;\n\tif ($s42_value) {\n\t\treturn $s19_block($s37_argument, $s38_argument, $s39_argument, $s42_value, $s40_value);\n\t} else {\n\t\treturn $s29_block($s37_argument, $s38_argument, $s39_argument, $s42_value, $s40_value);\n\t}\n}\nfunction $s43_block($s44_argument, $s45_argument, $s46_argument, $s47_argument, $s48_argument) {\n\tconst $s49_value = $s44_argument;\n\tconst $s50_value = 1;\n\tconst $s51_value = $s15_checkedSubU32($s49_value, $s50_value);\n\tconst $s52_value = $s51_value;\n\treturn $s52_value;\n}\nfunction $s53_block($s54_argument, $s55_argument, $s56_argument, $s57_argument, $s58_argument) {\n\tconst $s59_value = $s54_argument;\n\treturn $s59_value;\n}\nfunction $s60_block($s61_argument, $s62_argument, $s63_argument) {\n\tconst $s64_value = $s61_argument;\n\tconst $s65_value = 0;\n\tconst $s66_value = $s64_value > $s65_value;\n\tif ($s66_value) {\n\t\treturn $s43_block($s61_argument, $s62_argument, $s63_argument, $s66_value, $s64_value);\n\t} else {\n\t\treturn $s53_block($s61_argument, $s62_argument, $s63_argument, $s66_value, $s64_value);\n\t}\n}\nfunction $s8_kernel($s67_argument, $s68_argument) {\n\tconst $s69_value = $s68_argument;\n\tif ($s69_value) {\n\t\treturn $s36_block($s67_argument, $s68_argument, $s69_value);\n\t} else {\n\t\treturn $s60_block($s67_argument, $s68_argument, $s69_value);\n\t}\n}\nfunction $s9_kernel($s70_argument, $s71_argument) {\n\tconst $s72_value = $s70_argument;\n\tconst $s73_value = [$s72_value];\n\tconst $s74_value = $s6_recordCopy($s73_value);\n\tconst $s75_value = $s71_argument;\n\tconst $s76_value = $s10_kernel($s74_value, $s75_value);\n\tconst $s77_value = $s74_value[0];\n\tconst $s78_value = $s77_value;\n\treturn $s78_value;\n}\nfunction $s10_kernel($s79_argument, $s80_argument) {\n\tconst $s81_value = $s79_argument[0];\n\tconst $s82_value = $s81_value;\n\tconst $s83_value = $s80_argument;\n\tconst $s84_value = $s8_kernel($s82_value, $s83_value);\n\tconst $s85_value = $s84_value;\n\t$s79_argument[0] = $s85_value;\n\tconst $s86_value = void 0;\n\tconst $s87_value = void 0;\n\treturn $s87_value;\n}\nfunction $s88_entry($s89_argument, $s90_argument) {\n\t$s0_checkU32($s89_argument);\n\t$s2_checkBool($s90_argument);\n\treturn $s8_kernel($s89_argument, $s90_argument);\n}\nfunction $s91_entry($s92_argument, $s93_argument) {\n\t$s0_checkU32($s92_argument);\n\t$s2_checkBool($s93_argument);\n\treturn $s9_kernel($s92_argument, $s93_argument);\n}\nexport { $s88_entry as update };\nexport { $s91_entry as update_mut };\n"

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
 '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '_', 'r', 'e', 'c', 'o', 'r', 'd',
 'O', 'b', 'j', 'e', 'c', 't', '(', '$', 's', '5', '_', 'r', 'e', 'c', 'o', 'r', 'd', ')', ' ', '{', '\n', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '{', ' ', '[', '\"', 'c', 'o', 'u', 'n', 't', '\"', ']', ':', ' ', '$', 's', '5', '_',
 'r', 'e', 'c', 'o', 'r', 'd', '[', '0', ']', ' ', '}', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n',
 ' ', '$', 's', '6', '_', 'r', 'e', 'c', 'o', 'r', 'd', 'C', 'o', 'p', 'y', '(', '$', 's', '7', '_', 'r', 'e', 'c', 'o',
 'r', 'd', ')', ' ', '{', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '[', '$', 's', '7', '_', 'r', 'e', 'c', 'o',
 'r', 'd', '[', '0', ']', ']', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '1', '1',
 '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$', 's', '1', '2', '_', 'l', 'e', 'f', 't',
 ',', ' ', '$', 's', '1', '3', '_', 'r', 'i', 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ',
 '$', 's', '1', '4', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's', '1', '2', '_', 'l', 'e', 'f', 't', ' ', '+', ' ', '$',
 's', '1', '3', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '4', '_', 's', 'u',
 'm', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r',
 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i',
 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n',
 ' ', '$', 's', '1', '4', '_', 's', 'u', 'm', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$',
 's', '1', '5', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2', '(', '$', 's', '1', '6', '_', 'l',
 'e', 'f', 't', ',', ' ', '$', 's', '1', '7', '_', 'r', 'i', 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n',
 's', 't', ' ', '$', 's', '1', '8', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's', '1', '6', '_', 'l', 'e', 'f', 't', ' ',
 '-', ' ', '$', 's', '1', '7', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '8',
 '_', 's', 'u', 'm', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w',
 ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', '\t',
 '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '8', '_',
 's', 'u', 'm', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '1', '9', '_', 'b', 'l',
 'o', 'c', 'k', '(', '$', 's', '2', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '1', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',',
 ' ', '$', 's', '2', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '4', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '2', '5', '_', 'v', 'a',
 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '2', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c',
 'o', 'n', 's', 't', ' ', '$', 's', '2', '6', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '1', ';', '\n', '\t', 'c',
 'o', 'n', 's', 't', ' ', '$', 's', '2', '7', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '1', '1', '_', 'c',
 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$', 's', '2', '5', '_', 'v', 'a', 'l', 'u', 'e', ',',
 ' ', '$', 's', '2', '6', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's',
 '2', '8', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '2', '7', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n',
 '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '8', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f',
 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '9', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '0', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',',
 ' ', '$', 's', '3', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '3', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '5', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '3', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's',
 '3', '5', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's',
 '3', '6', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ',
 '$', 's', '3', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '9', '_', 'a', 'r', 'g', 'u',
 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '4', '0', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '$', 's', '3', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o',
 'n', 's', 't', ' ', '$', 's', '4', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '1', '0', ';', '\n', '\t', 'c',
 'o', 'n', 's', 't', ' ', '$', 's', '4', '2', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '4', '0', '_', 'v',
 'a', 'l', 'u', 'e', ' ', '<', ' ', '$', 's', '4', '1', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', 'i', 'f', ' ',
 '(', '$', 's', '4', '2', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n',
 ' ', '$', 's', '1', '9', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n',
 't', ',', ' ', '$', 's', '3', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '9', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '2', '_', 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '4',
 '0', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '9', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '7', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '2', '_', 'v', 'a', 'l', 'u', 'e',
 ',', ' ', '$', 's', '4', '0', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '3', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '4', '4', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '4', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '7', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ',', ' ', '$', 's', '4', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t',
 'c', 'o', 'n', 's', 't', ' ', '$', 's', '4', '9', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '4', '4', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '5', '0', '_', 'v',
 'a', 'l', 'u', 'e', ' ', '=', ' ', '1', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '5', '1', '_', 'v',
 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '1', '5', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3',
 '2', '(', '$', 's', '4', '9', '_', 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '5', '0', '_', 'v', 'a', 'l', 'u', 'e',
 ')', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '5', '2', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ',
 '$', 's', '5', '1', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '5',
 '2', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '5',
 '3', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '5', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '5', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '5', '6', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ',', ' ', '$', 's', '5', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '5', '8',
 '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '5',
 '9', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '5', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';',
 '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '5', '9', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n',
 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '6', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '6', '1',
 '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't',
 ',', ' ', '$', 's', '6', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n',
 's', 't', ' ', '$', 's', '6', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '6', '1', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '6', '5', '_', 'v', 'a', 'l', 'u',
 'e', ' ', '=', ' ', '0', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '6', '6', '_', 'v', 'a', 'l', 'u',
 'e', ' ', '=', ' ', '$', 's', '6', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '>', ' ', '$', 's', '6', '5', '_', 'v', 'a',
 'l', 'u', 'e', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '6', '6', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{',
 '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '4', '3', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's',
 '6', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e',
 'n', 't', ',', ' ', '$', 's', '6', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '6', '_',
 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '6', '4', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', '}', ' ',
 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '5', '3', '_', 'b', 'l',
 'o', 'c', 'k', '(', '$', 's', '6', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '2', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',',
 ' ', '$', 's', '6', '6', '_', 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '6', '4', '_', 'v', 'a', 'l', 'u', 'e', ')',
 ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '8', '_', 'k', 'e', 'r',
 'n', 'e', 'l', '(', '$', 's', '6', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '8', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '6', '9',
 '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '6', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';',
 '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '6', '9', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '6', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '6', '7', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '6', '9', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t',
 '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '6', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '6', '7',
 '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '6', '8', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't',
 ',', ' ', '$', 's', '6', '9', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '9', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$', 's', '7', '0', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '7', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '2', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '7', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7',
 '3', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '[', '$', 's', '7', '2', '_', 'v', 'a', 'l', 'u', 'e', ']', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '6', '_', 'r', 'e', 'c', 'o', 'r', 'd', 'C', 'o', 'p', 'y', '(', '$', 's', '7', '3', '_', 'v', 'a', 'l', 'u', 'e', ')',
 ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '5', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$',
 's', '7', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's',
 '7', '6', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '1', '0', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$',
 's', '7', '4', '_', 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '7', '5', '_', 'v', 'a', 'l', 'u', 'e', ')', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '7', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '7', '4', '_', 'v', 'a', 'l', 'u', 'e', '[', '0', ']', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7',
 '8', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '7', '7', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t',
 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '7', '8', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u',
 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '1', '0', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$', 's', '7', '9', '_',
 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '8', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')',
 ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '8', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ',
 '$', 's', '7', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', '[', '0', ']', ';', '\n', '\t', 'c', 'o', 'n', 's',
 't', ' ', '$', 's', '8', '2', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '8', '1', '_', 'v', 'a', 'l', 'u',
 'e', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '8', '3', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ',
 '$', 's', '8', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$',
 's', '8', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's', '8', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$',
 's', '8', '2', '_', 'v', 'a', 'l', 'u', 'e', ',', ' ', '$', 's', '8', '3', '_', 'v', 'a', 'l', 'u', 'e', ')', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '8', '5', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '8', '4', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', '$', 's', '7', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n',
 't', '[', '0', ']', ' ', '=', ' ', '$', 's', '8', '5', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', 'c', 'o', 'n',
 's', 't', ' ', '$', 's', '8', '6', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', 'v', 'o', 'i', 'd', ' ', '0', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '8', '7', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', 'v', 'o',
 'i', 'd', ' ', '0', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '8', '7', '_', 'v', 'a', 'l', 'u',
 'e', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '8', '8', '_', 'e', 'n', 't', 'r',
 'y', '(', '$', 's', '8', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '9', '0', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2',
 '(', '$', 's', '8', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '$', 's', '2', '_', 'c',
 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '9', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';',
 '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '8', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$', 's', '8',
 '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '9', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n',
 't', ')', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '9', '1', '_', 'e', 'n', 't',
 'r', 'y', '(', '$', 's', '9', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '9', '3', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3',
 '2', '(', '$', 's', '9', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '$', 's', '2', '_',
 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '9', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')',
 ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '9', '_', 'k', 'e', 'r', 'n', 'e', 'l', '(', '$', 's',
 '9', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '9', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e',
 'n', 't', ')', ';', '\n', '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 's', '8', '8', '_', 'e', 'n',
 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd', 'a', 't', 'e', ' ', '}', ';', '\n', 'e', 'x', 'p', 'o', 'r', 't',
 ' ', '{', ' ', '$', 's', '9', '1', '_', 'e', 'n', 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd', 'a', 't', 'e', '_',
 'm', 'u', 't', ' ', '}', ';', '\n']

theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match0 : javascript0 = include_str "../../dist/counter-shared-llbc.mjs" := by rfl

def modules : List (String × List Char) := [("counter-shared-llbc.mjs", characters0)]

/-- The program the shared JsCore parser reads from those bytes. -/
def program : Program := [("counter-shared-llbc.mjs", jsCoreModule! javascript0)]

theorem parses : parseProgramChars modules = some program :=
  by check_js_parse

/-- Both exports compute the counter tree Aeneas exported for the Rust source. -/
theorem update_computes : Computes program "counter-shared-llbc.mjs" "update" := by decide_closed_kernel

theorem update_mut_computes : Computes program "counter-shared-llbc.mjs" "update_mut" := by decide_closed_kernel

theorem update_implements_model (count : U32) (increment : Bool) :
    Implements (CounterModel.update_count count increment)
      (fun fuel => callExport fuel program "counter-shared-llbc.mjs" "update" [.num count.val, .bool increment]) :=
  update_implements update_computes count increment

theorem update_mut_implements_model (count : U32) (increment : Bool) :
    Implements (CounterModel.update_mut count increment)
      (fun fuel => callExport fuel program "counter-shared-llbc.mjs" "update_mut" [.num count.val, .bool increment]) :=
  update_mut_implements update_mut_computes count increment

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem update_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter-shared-llbc.mjs" "update" inputs = .error .thrown :=
  rejects update_computes inputs bad

theorem update_mut_rejects (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel program "counter-shared-llbc.mjs" "update_mut" inputs = .error .thrown :=
  rejects update_mut_computes inputs bad

/-- The bound proved of the model, for the shipped bytes. -/
theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    ∃ n : U32, n.val ≤ 10 ∧ ∃ fuel h,
      callExport fuel program "counter-shared-llbc.mjs" "update_mut" [.num count.val, .bool increment] = .ok (.num n.val, h) :=
  CounterSpec.update_mut_bounded update_mut_computes count increment valid

end SharedLlbcCounterArtifact
#print axioms SharedLlbcCounterArtifact.update_implements_model
#print axioms SharedLlbcCounterArtifact.update_mut_implements_model
#print axioms SharedLlbcCounterArtifact.update_rejects
#print axioms SharedLlbcCounterArtifact.update_mut_rejects
#print axioms SharedLlbcCounterArtifact.update_mut_bounded
#print axioms SharedLlbcCounterArtifact.parses
