"""Certify Aeneas fixture units with the generic checker, as emitted by the
compact-control emitter and by the default emitter.

usage: certify_aeneas_units.py ROOT BUNDLE OUT EMITTER DEFAULT_EMITTER_PATH SCALAR_MJS [--only NAME[,NAME...]]

For each fixture below, compiles the Rust source with Charon and Aeneas,
exports each listed function with proof/RunAeneasScalar.lean, emits it with
EMITTER (the compact-control scalar-unit-emit) and runs
proof/ValidateAeneasJsMain.lean. Every listed export must be certified and its
certificate must pass Lean's kernel. Then each applicable edit in MUTATIONS is
applied to each module, and the kernel must refute the edited certificate.

Each fixture in DEFAULT_EMITTER is instead emitted by DEFAULT_EMITTER_PATH
(llbc-emit-js, as tools/compile_crate.sh compiles a user's crate), one module per
export: Charon starts from that function, so the module holds it and what it
calls, and imports SCALAR_MJS (the Lean-generated scalar runtime). Every listed
export must be certified against its Aeneas tree in the same way, and the edits
in DEFAULT_MUTATIONS must be refuted.
Fixtures in PER_EXPORT_AENEAS are also translated by Aeneas one export at a time.

--only certifies just the named fixtures, so one construct can be checked alone.
Run with the build's oleans and the Aeneas library on LEAN_PATH.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic

from test_validation import require_rejection

# name, Rust source, crate, Aeneas namespace, exports that must certify[, extra exporter flags]
FIXTURES = [
    ("Sections", "tools/aeneas_sections.rs", "sections", "SectionsSource",
     ["flip", "one", "put", "difference"]),
    ("Stores", "tools/aeneas_field_stores.rs", "stores", "StoresSource",
     ["put", "reload", "exchange", "reverse", "flip", "copy_tag", "fresh", "ignore", "identity", "plus"]),
    ("Paths", "tools/aeneas_field_paths.rs", "paths", "PathsSource",
     ["choose", "plus", "nested", "from_right"]),
    ("Projections", "tools/aeneas_word_projection.rs", "word_projection", "WordProjection",
     ["first", "second"]),
    ("Fields", "tools/aeneas_field_arithmetic.rs", "fields", "FieldsSource",
     ["difference", "plus", "across", "offset", "sum"]),
    ("VecSort", "tools/vec_sort.rs", "vec_sort", "VecSortSource", ["sorted", "sorted_signed"]),
    ("Loops", "tools/aeneas_loop_fixture.rs", "loop_proof_source", "LoopProof",
     ["rotate", "flip", "classify", "record", "calls", "captured", "nested", "guarded", "snapshot"]),
    ("Options", "tools/llbc_optional_scalar_fixture.rs", "optional_scalar_fixture", "OptionSource",
     ["read", "wrap", "either"]),
    ("ByteMatches", "tools/aeneas_byte_matches_fixture.rs", "aeneas_byte_matches_fixture", "ByteMatchSource",
     ["boundary", "grouped", "returning", "looping", "local"]),
    ("DefaultLoops", "tools/default_emitter_fixture.rs", "default_emitter_fixture", "DefaultSource",
     ["pick", "clamp", "rotate", "captured", "flip", "classify", "calls", "nested"]),
    ("MutString", "tools/mut_string.rs", "mut_string", "MutStringSource", ["append", "decorate"], ["--mut-string"]),
    ("Branching", "tools/branching.rs", "branching", "BranchingSource",
     ["equal_u32", "different_u32", "equal_bool", "different_bool", "both", "either"]),
    ("GuardOrder", "tools/guard_order.rs", "guard_order", "GuardOrderSource",
     ["comparison_order", "false_only"]),
    ("DecimalStep", "tools/decimal_step.rs", "decimal_step", "DecimalStepSource", ["decimal_step"]),
    ("VecMacro", "tools/vec_macro.rs", "vec_macro", "VecMacroSource", ["list", "repeated", "empty"], ["--vec-macro"]),
    ("CheckedAdd", "tools/checked_add.rs", "checked_add", "CheckedAddSource", ["checked_add"]),
    ("CompareNot", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u32", "ge_u32", "not", "outside", "clamp"]),
    ("ConstItems", "tools/const_items.rs", "const_items", "ConstItemsSource", ["capped", "enabled", "tier"]),
    ("Enums", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["zero", "empty_filter", "owned_zero", "refuse_drop"]),
    ("Unsigned", "tools/aeneas_unsigned_fixture.rs", "aeneas_unsigned_fixture", "UnsignedSource",
     ["byte_identity", "byte_constant", "widen", "narrow", "byte_equal", "byte_different", "byte_less",
      "byte_less_equal", "byte_greater", "byte_greater_equal", "call_narrow", "snapshot"]),
    ("Nested", "tools/aeneas_nested_record_fixture.rs", "aeneas_nested_record_fixture", "NestedSource",
     ["pair", "choose"]),
    # Field-less enum matches are exported only on request (--scalar-enum-match), as are
    # `e as u32` and helpers taking an enum (`OwnedAction::discriminant`, `borrowed`).
    ("EnumMatches", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["dispatch", "code", "owned_method", "owned_free", "borrowed_owned"], ["--scalar-enum-match"]),
    ("Closures", "tools/aeneas_closure_fixture.rs", "aeneas_closure_fixture", "ClosureSource",
     ["direct", "captured", "chained", "picked"]),
    ("Iterators", "tools/iterators.rs", "iterators", "IteratorsSource", ["classify", "halves", "parity_code"]),
    ("Results", "tools/aeneas_result_fixture.rs", "aeneas_result_fixture", "ResultSource",
     ["or_zero", "code", "either"]),
    # `TryFrom<u32>` for a field-less enum: a `Result<Enum, ()>` matched in the caller.
    ("TryFrom", "tools/try_from_enum.rs", "try_from_enum", "TryFromSource",
     ["classify", "remapped"], ["--scalar-enum-match"]),
    # Payload enums inside a function, lowered to tagged records (`tag` + one slot per field),
    # taken and returned at the boundary as the default emitter's `{ $tag: "Variant", field: value }`.
    # `pair` (two payload arguments, nine dispatch arms) exhausts the kernel's memory for now.
    ("PayloadEnum", "tools/payload_enum.rs", "payload_enum", "PayloadSource",
     ["tagged_size", "shape", "perimeter", "reshape"], ["--scalar-enum-match"]),
    ("Try", "tools/aeneas_try_fixture.rs", "aeneas_try_fixture", "TrySource",
     ["sum_or", "sum_code", "is_zero"]),
    ("Unwrap", "tools/unwrap.rs", "unwrap", "UnwrapSource",
     ["parse_unwrap", "parse_expect", "parse_or"]),
    ("ResultTry", "tools/result_try.rs", "result_try", "ResultTrySource",
     ["recover", "checked_sub", "chain"]),
    ("BitOps", "tools/aeneas_bit_ops_fixture.rs", "aeneas_bit_ops_fixture", "BitOpsSource",
     ["mask", "merge", "toggle", "high_bits", "shared", "bumped"]),
    ("ScalarBitOps", "tools/bit_ops.rs", "bit_ops", "ScalarBitOpsSource",
     ["and_u32", "or_u32", "xor_u32", "not_u32", "low_byte", "shl_u32", "shr_u32", "pack"]),
    ("Wrapping", "tools/wrapping_checked.rs", "wrapping_checked", "WrappingSource",
     ["wrapping_add_u32", "wrapping_sub_u32", "wrapping_shl_u32", "wrapping_shr_u32"]),
    # The u8 comparisons of a default-emitter fixture (#437 certifies the rest
    # through the default emitter).
    ("CompareNotU8", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u8", "lt_u8"]),
    ("Moves", "tools/aeneas_text_moves.rs", "moves", "MoveSource", ["keep", "plus", "minus"]),
    ("Bytes", "tools/aeneas_literal_bytes.rs", "bytes", "ByteSource",
     ["bytes_head", "second", "large", "at_max", "table_const", "table_arg"]),
    ("U8Ops", "tools/u8_ops.rs", "u8_ops", "U8OpsSource",
     ["id_u8", "widen_u8", "narrow_u32", "less_u8", "at_most_u8", "same_u8", "larger_u8",
      "add_u8", "sub_u8", "spread_u8", "mul_u8", "div_u8", "rem_u8"]),
    ("U64Ops", "tools/u64_ops.rs", "u64_ops", "U64OpsSource",
     ["id_u64", "less_u64", "at_most_u64", "same_u64", "larger_u64", "add_u64", "sub_u64", "spread_u64",
      "add_literal_u64"]),
    ("Generics", "tools/generics.rs", "generics", "GenericsModel",
     ["pick_u32", "pick_bool", "sides_total", "square_total", "rect_total", "mixed", "scores", "chosen_total",
      "swapped_left", "swapped_flag", "tiles"],
     ["--inline-record-calls"]),
    # The default emitter's own monomorphisation (emitter/src/monomorphise.rs).
    # Struct receivers: the emitter calls `area()` twice where Aeneas binds it once,
    # which the checker reads through `Tree.reuse`. `tiles` (a branching helper
    # called twice) is not covered yet.
    ("DefaultGenerics", "tools/generics.rs", "generics", "GenericsModel",
     ["pick_u32", "pick_bool", "sides_total", "swapped_left", "swapped_flag",
      "square_total", "rect_total", "mixed", "scores", "chosen_total"],
     ["--inline-record-calls"]),
    ("GenericDispatch", "tools/aeneas_generics_fixture.rs", "aeneas_generics_fixture", "GenericDispatch",
     ["sizes", "padded"]),
    ("BitOpsArith", "tools/bit_ops.rs", "bit_ops", "BitOpsArithSource", ["mul_u32", "div_u32", "rem_u32", "even"]),
    ("ClosureCalls", "tools/closures.rs", "closures", "ClosureCallsSource", ["direct", "captured"]),
    # Record parameters cross the boundary as objects of their named fields; the
    # emitter guards each field and copies it into the internal record.
    ("RecordParams", "tools/record_params.rs", "record_params", "RecordParamsSource",
     ["difference", "wider", "admitted", "grown", "borrowed"]),
    # `to_string` of a u32 or i32 through the standard Display, against JavaScript `"" + x`.
    ("IntegerToString", "tools/integer_to_string.rs", "integer_to_string", "IntegerToStringSource",
     ["unsigned_decimal", "signed_decimal"], ["--decimal-text"]),
    # `BTreeMap<String, u32>` behind a token: JavaScript holds a `Map` in `$maps.u32`.
    ("TextMaps", "tools/text_maps.rs", "text_maps", "TextMapsSource",
     ["definitions", "definition_slot", "replace"], ["--borrowed-text", "--text-maps"]),
    ("FormatMacro", "tools/format_macro.rs", "format_macro", "FormatMacroSource",
     ["format_label"], ["--format-text"]),
    ("StrParse", "tools/str_parse.rs", "str_parse", "StrParseSource", ["parse_u32", "parse_i32"], ["--parse-text"]),
]

# Fixtures above emitted by the default emitter (llbc-emit-js) instead of the compact-control one.
DEFAULT_EMITTER = {"VecMacro", "VecSort", "MutString", "DefaultLoops", "Branching", "GuardOrder", "CheckedAdd", "CompareNot", "ConstItems", "Closures", "Iterators",
                   "BitOpsArith", "ClosureCalls", "DefaultGenerics", "U8Ops", "U64Ops", "IntegerToString",
                   "TextMaps", "FormatMacro", "StrParse", "DecimalStep"}

# Default-emitter fixtures that Aeneas translates only one export at a time (`const_items.rs`
# has `f64` constants, which Aeneas refuses).
PER_EXPORT_AENEAS = {"ConstItems", "Iterators", "BitOpsArith", "ClosureCalls", "DecimalStep"}

# Both closed claims use the same kernel proof, with no elaborator retry.
# Only a mismatch at the expected decidable proposition is a refusal.
KERNEL_REJECTION = re.compile(
    r"^\s*\(kernel\) application type mismatch\s+id \(Eq\.refl true\)\s+"
    r"argument has type\s+true = true\s+but function has type\s+"
    r"decide\s*\((Option\.map Tree\.canon(?: |\r?\n[ \t]+)\(symExport|AeneasJsCoreCheck\.chkTopK?"
    r"|AeneasJsCoreMaps\.(?:chk|newMapShape)|AeneasJsCoreCells\.chkK?)\b")

# label: (pattern, replacement); applied once, to the first match, where the pattern matches.
MUTATIONS = {
    "negation flipped": (r"=== false", "=== true"),
    "loop bound": (r"> 0\b", "> 1"),
    "assigned state": (r"(\$\w+ = )(\d+);(\s*continue)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};{m.group(3)}"),
    "result order": (r"\[(\$\w+), (\$\w+)\];\n(\s*)return", r"[\2, \1];\n\3return"),
    "hex constant changed": (r"(const \$\w+ = )(0x[0-9a-f]+);",
                             lambda m: f"{m.group(1)}{hex(int(m.group(2), 16) ^ 1)};"),
    "constant changed": (r"(const \$\w+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "state updates swapped": (r"(\$\w+) = (\$\w+);\n(\s*)(\$\w+) = (\$\w+);\n(\s*)continue",
                              r"\1 = \5;\n\3\4 = \2;\n\6continue"),
    "null test flipped": (r"([!=])== null", lambda m: ("===" if m.group(1) == "!" else "!==") + " null"),
    "payload field renamed": (r'\["value"\]:', '["other"]:'),
    "none made some": (r"(const \$\w+ = )null;", r'\1{ ["value"]: 0 };'),
    "u8 guard widened": (r"> 255\b", "> 256"),
    "unit made a number": (r"(const \$\w+ = )void 0;(\s*return)", r"\g<1>0;\2"),
    "join break dropped": (r"\n\s*break \$\w+_join;", ""),
    "u8 cast narrowed": (r"% 256;", "% 255;"),
    "nested field renamed": (r'\["before"\]:', '["first"]:'),
    "nested fields swapped": (r"(\$\w+_record)\[0\]\),\n", r"\1[1]),\n"),
    "enum arm result": (r"= 71;", "= 72;"),
    # `OwnedAction::End` / `Filter::Completed` is `u32::MAX`.
    "enum discriminant changed": (r"(const \$\w+ = )0xffffffff;", r"\g<1>0xfffffffe;"),
    # The nested helper's assert!: `99` is the rejected code.
    "assert code": (r"= 99;", "= 98;"),
    "result arm flipped": (r"\[true, ", "[false, "),
    "result test inverted": (r"if \((!?)(\$\w+)\[0\]\)", lambda m: f"if ({'' if m.group(1) else '!'}{m.group(2)}[0])"),
    "result payload slot": (r"(\$\w+)\[1\];", r"\1[0];"),
    # `Rect { w, h }` reads slots 2 and 3; read the `Circle` slot instead of `w`.
    "payload slot moved": (r"(\$\w+_argument)\[2\];(\s*const \$\w+ = \$\w+_argument\[3\];)", r"\1[1];\2"),
    # The `Empty` arm compares the tag with 1 (`Rect`) before falling through.
    "payload tag changed": (r"(const \$\w+ = )1;(\s*const \$\w+ = \$\w+ === \$\w+;)", r"\g<1>2;\2"),
    # At the boundary: the variant name, a field name, the slot a field shows and the tag tested.
    "boundary variant renamed": (r'\["\$tag"\]: "Rect"', '["$tag"]: "Rectangle"'),
    "boundary field renamed": (r'\["w"\]:', '["width"]:'),
    "boundary slot moved": (r'(\["w"\]: \$\w+)\[2\]', r"\1[3]"),
    "boundary tag test": (r"(\$\w+_record\[0\] === )1\)", r"\g<1>2)"),
    "packed key renamed": (r'\["ok"\]:', '["okay"]:'),
    # Record parameters: the fields copied in the wrong order, a field left unguarded,
    # and a guard reading a property the record does not have.
    "argument fields swapped": (r'\[(\$\w+)\["w"\], \1\["h"\]\]', r'[\1["h"], \1["w"]]'),
    "argument guard dropped": (r'\$\w+_checkU32\(\$\w+\["h"\]\);\n\s*', ''),
    "argument key renamed": (r'(_check\w+\(\$\w+)\["count"\]\)', r'\1["total"])'),
    # Payload enum parameters: a variant tested under the wrong name, a variant
    # passed with another variant's tag, and two fields copied into each other's slots.
    "argument variant renamed": (r'(\["\$tag"\] === )"Rect"', r'\1"Rectangle"'),
    "argument tag changed": (r'(return \$\w+_kernel\(\[\n\s*)1,', r'\g<1>2,'),
    "argument slots swapped": (r'(\$\w+_argument)\["w"\],(\s*)(\$\w+_argument)\["h"\]', r'\3["h"],\2\1["w"]'),
    "exponent literal": (r"= (\d)e(\d+);", lambda m: f"= {m.group(1)}e{int(m.group(2)) + 1};"),
    "try residual made ok": (r"(const \$\w+ = )\[false, (\$\w+_argument)\];", r"\1[true, \2];"),
    "bitwise and made or": (r"& (\$\w+)\) >>> 0", r"| \1) >>> 0"),
    "bitwise or made xor": (r"\| (\$\w+)\) >>> 0", r"^ \1) >>> 0"),
    "bitwise xor made and": (r"\^ (\$\w+)\) >>> 0", r"& \1) >>> 0"),
    "unsigned read dropped": (r"\((\$\w+ [&|^] \$\w+)\) >>> 0;", r"\1;"),
    "wrapping add made sub": (r"(\$\w+) \+ (\$\w+) >>> 0", r"\1 - \2 >>> 0"),
    "wrapping operands swapped": (r"(\$\w+) - (\$\w+) >>> 0", r"\2 - \1 >>> 0"),
    "wrapping read dropped": (r"(\$\w+ [-+] \$\w+) >>> 0;", r"\1;"),
    "shift guard widened": (r">= 32\)", ">= 33)"),
    "left shift made right": (r"(\$\w+) << (\$\w+) >>> 0", r"\1 >>> \2 >>> 0"),
    "right shift made left": (r"= (\$\w+) >>> (\$\w+);", r"= \1 << \2 >>> 0;"),
    "shift read dropped": (r"(\$\w+ << \$\w+) >>> 0;", r"\1;"),
    "shift mask widened": (r"(const \$\w+ = )31;", r"\g<1>63;"),
    "comparison changed": (r"(= \$\w+ )(<=|>=|===|!==|<|>)( \$\w+;)", lambda m: m.group(1) + {
        "<=": "<", ">=": ">", "===": "!==", "!==": "===", "<": "<=", ">": ">="}[m.group(2)] + m.group(3)),
    "branch arms swapped": (r"return (\$\w+);\n(\s*)\} else \{\n(\s*)return (\$\w+);",
                            r"return \4;\n\2} else {\n\3return \1;"),
    # A default method can call the same instance twice before the
    # other receiver is used. Swap distinct callees and keep each argument
    # in place. Intervening straight-line bindings must survive unchanged.
    "trait instances swapped": (
        r"(\$\w+_kernel)\((\$\w+)\);"
        r"((?:\n[ \t]+const \$\w+ = [^;{}\n]+;)*?\n[ \t]+const \$\w+ = )"
        r"(?!\1\()(\$\w+_kernel)\((?!\2\))(\$\w+)\);", r"\4(\2);\3\1(\5);",
    ),
    "returned field swapped": (r"(function \$\w+_block\((\$\w+), (\$\w+)\) \{\n\s*return )\$\w+;",
                               lambda m: m.group(1) + (m.group(2) if m.group(0).endswith(m.group(3) + ";") else m.group(3)) + ";"),
    # Match the call, never the formal parameters. Both inputs can denote
    # the same value (e.g. sides_total adds 4 and 4), so change the operand.
    "sum operand changed": (r"(= \$\w+_checkedAddU32\(\$\w+, )\$\w+\)", r"\g<1>17)"),
}


# Edits that keep the module's meaning, so the kernel rightly accepts them.
EQUIVALENT = {
    # Every text-map module carries all of its map helpers; an export that does not call one
    # is unchanged by editing it.
    ("TextMaps", "definitions", "map insert keeps the old value"),
    ("TextMaps", "definition_slot", "new map made weak"),
    ("TextMaps", "definition_slot", "new map not stored"),
    ("TextMaps", "replace", "new map made weak"),
    ("TextMaps", "replace", "new map not stored"),
    # These return no record: the renamed `Size` result converter is never called.
    ("RecordParams", "difference", "boundary field renamed"),
    ("RecordParams", "wider", "boundary field renamed"),
    ("RecordParams", "borrowed", "boundary field renamed"),
    # These return a number: the edited `Shape` result converter is never called.
    *((("PayloadEnum", fn, label) for fn in ("perimeter",) for label in
       ("boundary variant renamed", "boundary field renamed", "boundary slot moved", "boundary tag test"))),
    # `Rect { w, h }` is read as `w + h` (and reshaped to `Circle(w + h)`): swapping the fields changes nothing.
    ("PayloadEnum", "perimeter", "argument slots swapped"),
    ("PayloadEnum", "reshape", "argument slots swapped"),
    # `reshape` returns `Rect { w: r, h: r }`: both slots hold the same value.
    ("PayloadEnum", "reshape", "boundary slot moved"),
    # Wrong payload enum arguments are not claimed to be refused (only scalar and
    # byte-slice parameters have a refusal theorem), so a dropped field guard keeps every claim.
    *((("PayloadEnum", fn, "argument guard dropped") for fn in ("perimeter", "reshape"))),
    # Both fields of `Snapshot` hold the argument, so swapping them changes nothing.
    ("Unsigned", "snapshot", "result order"),
    # `flag` returns Ok(true) or Err(false): each payload equals its tag.
    ("Results", "either", "result payload slot"),
    # `classify` and `remapped` never read the `Err` payload (a unit), so which slot it copies changes nothing.
    ("TryFrom", "classify", "result payload slot"),
    # The unit returned by `check_rejection` is discarded by its caller.
    ("TryFrom", "remapped", "unit made a number"),
    ("TryFrom", "remapped", "result payload slot"),
    # `dispatch` sends `Completed` to its last arm, which any value but 0 and 8 also reaches.
    ("EnumMatches", "dispatch", "enum discriminant changed"),
    # The first payload read is the unused Err payload before the panic.
    ("Unwrap", "parse_expect", "result payload slot"),
    # A wrapping shift masks its count to five bits, so its `>= 32` guard never
    # fires; testing `>= 33` instead changes nothing.
    ("Wrapping", "wrapping_shl_u32", "shift guard widened"),
    ("Wrapping", "wrapping_shr_u32", "shift guard widened"),
    # Charon keeps every method of an impl a module reaches. These exports never
    # call Rect's overriding `doubled`, the first `+ 1` in their modules.
    *(("DefaultGenerics", fn, "checked add dropped")
      for fn in ["sides_total", "swapped_left", "swapped_flag", "mixed"]),
    # The first numeric literal in these modules is in an unused method (`sides()` or `label()`).
    *(("DefaultGenerics", fn, "literal changed")
      for fn in ["square_total", "rect_total", "mixed", "scores", "chosen_total"]),
}

# The default emitter's spellings: checked helpers from scalar.mjs and numbered locals.
# Helper edits skip the module's own `function $u32_*` definitions and change call sites.
DEFAULT_MUTATIONS = {
    "vector order": (r"(v\d+ = \[)(v\d+), (v\d+), (v\d+)\];", r"\1\3, \2, \4];"),
    # Edit the call's value argument: the checked JavaScript reads only this
    # exact arrow function, so its body stays as emitted.
    "repeat value": (r"(Array\(n\)\.fill\(v\)\)\()v\d+, ", r"\g<1>0, "),
    "empty vector": (r"v0 = \[\];", "v0 = [0];"),
    "decimal limit excluded": (r"if \(value > limit\)", "if (value >= limit)"),
    "parse sign dropped": (r"return negative \? 0 - value : value;", "return value;"),
    "decimal conversion dropped": (r'v0 = \("" \+ (v\d+)\);', r"v0 = \1;"),
    "decimal text prefixed": (r'\("" \+ (v\d+)\)', r'("+" + \1)'),
    "sort reversed": (r"\(a, b\) => a - b", "(a, b) => b - a"),
    "string append dropped": (r"(\w+\.value = \w+\.value) \+ \w+;", r"\1;"),
    "loop bound": (r"\$gt\((\w+), 0\)", r"$gt(\1, 1)"),
    "step changed": (r"\$sub\((\w+), 1\)", r"$sub(\1, 2)"),
    "checked add dropped": (r"\$add\((\w+), 1\)", r"\1"),
    "negation dropped": (r"= !\((\w+)\);", r"= \1;"),
    "literal changed": (r"(\bv\d+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "condition negated": (r"if \((v\d+)\) \{", r"if (!\1) {"),
    "returned a constant": (r"(v0 = )(v\d+);(\s*return v0;\n\})", r"\g<1>12345;\3"),
    "chosen arms swapped": (r"\? (v\d+) : (v\d+)\)", r"? \2 : \1)"),
    "clamp bound swapped": (r"value < low \? low", "value < low ? high"),
    "clamp check dropped": (r"\n  if \(low > high\) throw new Error\(\"Rust panic\"\);", ""),
    "subtract made add": (r"\$sub\(", "$add("),
    "comparison flipped": (r"\$lt\(", "$gt("),
    "division made remainder": (r"(?<!function )\$u32_div\(", "$u32_rem("),
    "multiplication made addition": (r"(?<!function )\$u32_mul\(", "$add("),
    "remainder made division": (r"(?<!function )\$u32_rem\(", "$u32_div("),
    "divisor changed": (r"(\$u32_(?:div|rem)\(\w+, )(\d+)\)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1})"),
    "u8 guard widened": (r"> 255\)", "> 256)"),
    "u8 cast narrowed": (r"% 256\)", "% 255)"),
    "u8 add bound widened": (r"if \(value > 255\) throw new Error", "if (value > 256) throw new Error"),
    "u8 subtraction made addition": (r"\$sub\(", "$add("),
    "u8 product bound widened": (r"if \(product > 255\) throw new Error", "if (product > 256) throw new Error"),
    "u64 guard widened": (r"value > 18446744073709551615n\)", "value > 18446744073709551616n)"),
    "u64 sum bound widened": (r"if \(sum > 18446744073709551615n\)", "if (sum > 18446744073709551616n)"),
    "u64 difference bound moved": (r"if \(difference < 0n\)", "if (difference < 1n)"),
    "u64 sum made difference": (r"(?<!function )\$u64_add\(", "$u64_sub("),
    "u64 relation flipped": (r"= \((v\d+) <(=?) (v\d+)\);", r"= (\1 >\2 \3);"),
    "format separator changed": (r'"\} × "', '"} + "'),
    "format argument dropped": (r'(= "" \+ v\d+ \+ " \{" \+ )v\d+', r'\g<1>""'),
    "u64 literal changed": (r"(\$u64_\w+\(\w+, )(\d+)n\)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1}n)"),
    "map insert dropped": (r"(\bv\d+ = )\$mapInsert\([^;]*\);", r"\1null;"),
    "map key and value swapped": (r"(?<!function )\$mapInsert\(([^,]+), (\w+), (\w+)\)", r"$mapInsert(\1, \3, \2)"),
    "map insert keeps the old value": (r"map\.set\(key, value\);", "map.set(key, old);"),
    "new map made weak": (r"store\.set\(token, new Map\(\)\);", "store.set(token, new WeakMap());"),
    "new map not stored": (r"\n  store\.set\(token, new Map\(\)\);", ""),
}


def default_edits(name, fn, text):
    edits = {}
    for label, (pattern, replacement) in DEFAULT_MUTATIONS.items():
        edited, count = re.subn(pattern, replacement, text, count=1)
        if count and edited != text and (name, fn, label) not in EQUIVALENT:
            edits[label] = edited
    if (name, fn) == ("DefaultLoops", "nested"):
        missing = {"loop bound", "step changed", "checked add dropped", "condition negated"} - edits.keys()
        if missing:
            raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    if name == "U8Ops" and fn in {"add_u8", "sub_u8", "spread_u8"}:
        required = set()
        if fn != "sub_u8":
            required.add("u8 add bound widened")
        if fn != "add_u8":
            required.add("u8 subtraction made addition")
        if missing := required - edits.keys():
            raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    if name == "IntegerToString":
        if missing := {"decimal conversion dropped", "decimal text prefixed"} - edits.keys():
            raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    if name == "FormatMacro":
        if missing := {"format separator changed", "format argument dropped"} - edits.keys():
            raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    if name == "Iterators":
        required = {"literal changed", "condition negated", "remainder made division", "divisor changed"}
        if fn in {"classify", "halves"}:
            required.add("division made remainder")
        if fn == "halves":
            required.add("returned a constant")
        if missing := required - edits.keys():
            raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    return edits.items()


# These fixtures require the original target header as well as the exact
# LLBC and Lean text. RunAeneasScalar checks the platform width itself.
BYTE_SOURCES = {"tools/aeneas_literal_bytes.rs"}
TEXT_MOVES = {("tools/aeneas_text_moves.rs", "keep")}

# The scalar-only companion uses the general symbolic executor. Every
# record export additionally needs matching original field order and access.
FIELD_READS = {("tools/aeneas_field_arithmetic.rs", fn)
               for fn in ("difference", "sum", "offset", "across")}
FIELD_MUTATIONS = {
    "rejects zero": (r"(\$\w+_number >= )0\b", r"\g<1>1"),
    "wrong field": (r'(\$\w+_observed = \$\w+_receiver\[")([xy])("\];)',
                    lambda m: m[1] + ("y" if m[2] == "x" else "x") + m[3]),
    "wrong operator": (r"(\$\w+_left )([+-])( \$\w+_right;)",
                       lambda m: m[1] + ("-" if m[2] == "+" else "+") + m[3]),
}

# Swapping the reads in sum preserves ordinary integer addition but changes
# the order in which an aliased input, an accessor or a throw is observed.
TWO_READ_MUTATIONS = {
    **FIELD_MUTATIONS,
    "operands read in reverse": (
        r"(const \$\w+_value = )(\$\w+_observe\(\$\w+_argument\))"
        r"(;\s*const \$\w+_value = )(\$\w+_observe\(\$\w+_argument\));", r"\1\4\3\2;"),
}
# The original Charon place distinguishes the two exchange orders and
# separates writes from the two functions that return the same pure terms.
STORE_SOURCE = "tools/aeneas_field_stores.rs"
STORES = {(STORE_SOURCE, fn) for fn in ("put", "reload", "exchange", "reverse", "flip", "copy_tag")}
RETURNS = {(STORE_SOURCE, fn) for fn in ("fresh", "ignore", "identity")}
PATHS = {("tools/aeneas_field_paths.rs", fn) for fn in ("choose", "nested", "from_right")}
SECTION_SOURCE = "tools/aeneas_sections.rs"
SECTION_READS = {(SECTION_SOURCE, fn) for fn in ("one", "difference")}
STORES |= {(SECTION_SOURCE, fn) for fn in ("flip", "put")}
SHARED_RECORDS = SECTION_READS | {(STORE_SOURCE, "copy_tag"), ("tools/aeneas_field_arithmetic.rs", "across")}
# These direct live projections do not need Charon place or target-width metadata.
PROJECTIONS = {("tools/aeneas_word_projection.rs", fn) for fn in ("first", "second")}
RECORDS = FIELD_READS | SECTION_READS | STORES | RETURNS | PATHS
# Map functions borrow `&str` keys, whose bytes are bound to the 64-bit target.
TEXT_MAP_SOURCES = {"tools/text_maps.rs"}
TARGET64_SOURCES = BYTE_SOURCES | TEXT_MAP_SOURCES | {source for source, _ in TEXT_MOVES | RECORDS}


def record_edits(source, fn):
    if (source, fn) in PROJECTIONS:
        return {
            **{key: FIELD_MUTATIONS[key] for key in ("wrong field", "rejects zero")},
            "wrong observer receiver": (r'(_observe\()\$\w+_argument(\);)', r'\g<1>0\2'),
            "wrong worker result": (r'return \$\w+_value;', 'return 0;'),
            "skipped decoder": (r'\$\w+_decode\((\$\w+_argument)\);', r'\1;'),
        }
    if (source, fn) in SECTION_READS:
        return {
            **TWO_READ_MUTATIONS,
            "wrong field": (r'(_observed = \$\w+_receiver\[")tag("\];)', r'\1active\2'),
            "Boolean guard changed": (r'(typeof \$\w+_product\["active"\] === )"boolean"', r'\1"number"'),
        }
    if (source, fn) in PATHS:
        edits = {key: FIELD_MUTATIONS[key] for key in ("wrong field", "rejects zero")}
        if fn == "choose":
            edits["wrong selector type"] = (r'(typeof \$\w+ !== )"boolean"', r'\1"number"')
            edits["inverted branch"] = (r'if \((\$\w+_argument)\)', r'if (!\1)')
            edits["sibling observer substituted"] = (
                r'(= )(\$\w+_observe)(\(\$\w+_argument\);[\s\S]+?= )(\$\w+_observe)(\(\$\w+_argument\);)',
                r'\1\4\3\2\5')
            edits["wrong observer receiver"] = (r'(_observe\()\$\w+_argument(\);)', r'\g<1>0\2')
        else:
            edits["wrong operator"] = FIELD_MUTATIONS["wrong operator"]
            edits["wrong parent"] = (r'(_observed = \$\w+_receiver\[")([ab])("\];)',
                                     lambda m: m[1] + ("b" if m[2] == "a" else "a") + m[3])
            edits["weakened child guard"] = (r'(Object.hasOwn\(\$\w+_product\["a"\], )"y"', r'\1"x"')
        return edits
    if (source, fn) in FIELD_READS:
        return FIELD_MUTATIONS if fn == "offset" else TWO_READ_MUTATIONS
    edits = {"null test flipped": MUTATIONS["null test flipped"]}
    if (source, fn) in STORES:
        if source == SECTION_SOURCE:
            edits["Boolean guard changed"] = (r'(typeof \$\w+_argument\["active"\] === )"boolean"', r'\1"number"')
        edits["wrong store destination"] = (
            r'(\$\w+_argument\[")(\w+)("\] = )', r'\1other\3')
        if fn == "reload":
            edits["read sibling after store"] = (r'(_observed = \$\w+_argument\[")x("\])', r'\1y\2')
        elif fn == "flip":
            edits["negation flipped"] = MUTATIONS["negation flipped"]
        elif fn in ("exchange", "reverse"):
            edits["writes reordered"] = (
                r'(\$\w+_argument\["[xy]"\] = \$\w+_value;)(\s*const \$\w+ = void 0;\s*)'
                r'(\$\w+_argument\["[xy]"\] = \$\w+_value;)', r'\3\2\1')
        elif fn == "copy_tag":
            edits["source field changed"] = (r'(_observed = \$\w+_argument\[")tag("\])', r'\1active\2')
        else:
            edits["unit made a number"] = MUTATIONS["unit made a number"]
    elif fn == "fresh":
        edits["fresh fields swapped"] = (r'(\["x"\]: \$\w+\[)0(\])', r'\g<1>1\2')
    elif fn == "identity":
        edits["lost receiver"] = (
            r'(function \$\w+_kernel\(\$\w+\) \{\s*return )\$\w+;', r'\g<1>null;')
    elif fn == "ignore":
        edits["returned receiver"] = (
            r'(function \$\w+_kernel\()(\$\w+)(, \$\w+\) \{\s*return )\$\w+;', r'\1\2\3\2;')
    else:
        raise AssertionError(f"no record mutation inventory for {source}/{fn}")
    return edits


PRIVATE_TABLES = {("tools/aeneas_literal_bytes.rs", fn) for fn in ("table_const", "table_arg")}


def target64(out, name, llbc):
    module = out / f"{name}.lean"
    raw, source = llbc.read_bytes(), module.read_bytes()
    target, = json.loads(raw)["translated"]["target_information"]
    if target["value"]["target_pointer_size"] != 8:
        raise AssertionError("bound fixture requires a 64-bit Charon target")
    header = out / "target.json"
    header.write_text(json.dumps({
        "version": 1, "module_name": name, "target_key": target["key"],
        "pointer_bytes": 8, "lean_pointer_bits": 64,
        "llbc_bytes": len(raw), "llbc_sha256": sha256(raw).hexdigest(),
        "lean_bytes": len(source), "lean_sha256": sha256(source).hexdigest()}))
    return ["--source-target64", header, llbc, module], {
        "source_artifacts": {"module_name": name, "llbc": raw.decode(), "lean_module": source.decode()}}


# These tests target the independent out-of-bounds theorem. Require an
# actual refutation at the guard claim even when the in-bounds checker passes.
BYTE_MUTATIONS = {
    "missing length guard": (
        r"if \(\$\w+ >= \$\w+\.length\) \{\s*throw new Error\(\"Rust panic\"\);\s*\} else \{\}", ""),
    "different read index": (r"(\$\w+)\[\$\w+\];", r"\1[2];"),
    "different dynamic index": (r"(const \$\w+ = \$\w+)\[\$\w+\];",
                                r"const $changedIndex = 2;\n\t\1[$changedIndex];"),
    "off by one": (r"(\$\w+) >= (\$\w+\.length)", r"\1 > \2"),
}
GUARD_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+AeneasJsCoreCheck\.guardedLiteral"
    r"|\(kernel\) application type mismatch.*?decide\s*\(AeneasJsCoreCheck\.guardedLiteral", re.S)


# A private table read only observes the selected element. Editing the
# first constant, for example, can be invisible. Change the actual slot
# and substitute a different table element in the result instead.
TABLE_MUTATIONS = {
    "wrong slot": (r"(\$\w+)\[[12]\];", r"\1[0];"),
    "wrong element": (r"(\[\s*)(\$\w+)(,\s*)\$\w+(,\s*)\$\w+(\s*\];)", r"\1\2\3\2\4\2\5"),
}


# These edits keep the input parseable. A refusal must be at the
# resolved wrapper/worker claim, never a stale byte or syntax error.
TEXT_MUTATIONS = {
    "well-formedness skipped": (r"[\w$]+\.isWellFormed\(\)", "true"),
    "wrong type guard": (r'=== "string"', '=== "boolean"'),
    "wrong argument": (r"(return [\w$]+\()[\w$]+(\);)", r'\1""\2'),
    "wrong return": (r"return [\w$]+;", 'return "";'),
    "recursive redirect": (r"(function ([\w$]+)\([\w$]+\) \{\s*if \(!\(typeof [^}]+\} else \{\}\s*return )[\w$]+\(",
                           r"\1\2("),
}


def payload_views(llbc, unit):
    """The payload enums a unit's root takes or returns, shown as the Rust enum the LLBC
    declares: variants in declaration order with their field names (`_0`, … when positional)."""
    enums = {}
    for slot in json.loads(llbc.read_text())["translated"]["type_decls"]:
        decl = slot.get("Ok")
        if decl and isinstance(decl.get("kind"), dict) and "Enum" in decl["kind"]:
            short = decl["item_meta"]["name"]["Untagged"]["elem"]["Ident"][0]
            enums[short] = [[v["name"], [f.get("name") or f"_{i}" for i, f in enumerate(v["fields"])]]
                            for v in decl["kind"]["Enum"]]
    views = []
    document = json.loads(unit.read_text())
    # Only the root's parameters and result cross the boundary.
    root = document["functions"][0]
    shown = [root["result"], *root["parameters"]]
    for index, record in enumerate(document.get("records", [])):
        if {"record": index} not in shown:
            continue
        variants = enums.get(record["name"].split(".")[-1])
        slots = [f"{v}_{i}" for v, keys in variants or [] for i in range(len(keys))]
        if variants and [f["name"] for f in record["fields"]] == ["tag", *slots]:
            views.append({"record": index, "variants": variants})
    return views


# The pinned Aeneas release leaves the blanket `ToString::to_string` opaque. Link
# exactly that declaration to the decimal model in proof/AeneasDecimal.lean; the
# exporter then reads only applications at the model's `u32`/`i32` instances.
DECIMAL_AXIOM = ('@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]\n'
                 "axiom alloc.string.ToString.Blanket.to_string\n"
                 "  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String\n")
DECIMAL_DEF = ('@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]\n'
               "def alloc.string.ToString.Blanket.to_string\n"
               "  {T : Type} [AeneasDecimal.Render T] (corefmtDisplayInst : core.fmt.Display T) :\n"
               "    T → Result String :=\n"
               "  AeneasDecimal.toString corefmtDisplayInst\n")


def bind_decimal(text):
    """Link the generated blanket `to_string`, if it is used, to `AeneasDecimal`."""
    if "alloc.string.ToString.Blanket.to_string" not in text:
        return text
    header = "\npublic import Aeneas\n"
    if text.count(DECIMAL_AXIOM) != 1 or text.count(header) != 1 or text.count("axiom alloc.string.ToString") != 1:
        raise AssertionError("unexpected opaque to_string declaration")
    return text.replace(DECIMAL_AXIOM, DECIMAL_DEF).replace(header, header + "public import AeneasDecimal\n")


# `BTreeMap<K, V>` and the operations a text-map fixture uses, which Aeneas
# leaves opaque, bound to the model in proof/AeneasTextMap.lean. Each entry is
# the exact generated declaration and its replacement; nothing else is edited.
TEXT_MAP_BINDINGS = [
    ("axiom alloc.collections.btree.map.BTreeMap (K : Type _) (V : Type _) (A :\n  Type _) : Type\n",
     "abbrev alloc.collections.btree.map.BTreeMap (K : Type) (V : Type) (A : Type) : Type :=\n"
     "  AeneasTextMap.Map K V\n"),
    ("axiom alloc.collections.btree.map.BTreeMapKVGlobal.new\n  (K : Type _) (V : Type _) :\n"
     "  Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global)\n",
     "def alloc.collections.btree.map.BTreeMapKVGlobal.new\n  (K : Type) (V : Type) :\n"
     "  Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=\n  AeneasTextMap.new K V\n"),
    ("axiom alloc.collections.btree.map.BTreeMap.contains_key\n"
     "  {K : Type _} {V : Type _} {A : Type _} {Q : Type _}\n"
     "  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A)\n"
     "  (coreborrowBorrowInst : core.borrow.Borrow K Q) (corecmpOrdInst :\n"
     "  core.cmp.Ord K) (corecmpOrdInst1 : core.cmp.Ord Q) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → Q → Result Bool\n",
     "def alloc.collections.btree.map.BTreeMap.contains_key\n"
     "  {K : Type} {V : Type} {A : Type} {Q : Type}\n"
     "  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A)\n"
     "  (coreborrowBorrowInst : core.borrow.Borrow K Q) (corecmpOrdInst :\n"
     "  core.cmp.Ord K) (corecmpOrdInst1 : core.cmp.Ord Q) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → Q → Result Bool :=\n"
     "  AeneasTextMap.containsKey coreborrowBorrowInst.borrow corecmpOrdInst1.cmp\n"),
    ("axiom alloc.collections.btree.map.BTreeMap.insert\n"
     "  {K : Type _} {V : Type _} {A : Type _} (coreallocAllocatorCloneInst :\n"
     "  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord K) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → K → V → Result ((Option V)\n"
     "    × (alloc.collections.btree.map.BTreeMap K V A))\n",
     "def alloc.collections.btree.map.BTreeMap.insert\n"
     "  {K : Type} {V : Type} {A : Type} (coreallocAllocatorCloneInst :\n"
     "  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord K) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → K → V → Result ((Option V)\n"
     "    × (alloc.collections.btree.map.BTreeMap K V A)) :=\n"
     "  AeneasTextMap.insert corecmpOrdInst.cmp\n"),
    ("axiom alloc.collections.btree.map.BTreeMap.len\n"
     "  {K : Type _} {V : Type _} {A : Type _} (coreallocAllocatorCloneInst :\n"
     "  core.alloc.AllocatorClone A) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → Result Std.Usize\n",
     "def alloc.collections.btree.map.BTreeMap.len\n"
     "  {K : Type} {V : Type} {A : Type} (coreallocAllocatorCloneInst :\n"
     "  core.alloc.AllocatorClone A) :\n"
     "  alloc.collections.btree.map.BTreeMap K V A → Result Std.Usize :=\n"
     "  AeneasTextMap.len\n"),
    ("axiom alloc.string.String.Insts.CoreBorrowBorrowStr.borrow\n  : String → Result Str\n",
     "def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow\n  : String → Result Str :=\n"
     "  AeneasTextMap.borrowString\n"),
    ("axiom Str.Insts.AllocBorrowToOwnedString.to_owned : Str → Result String\n",
     "def Str.Insts.AllocBorrowToOwnedString.to_owned : Str → Result String :=\n"
     "  AeneasBorrowedText.toOwned\n"),
    ("axiom Str.Insts.CoreCmpOrd.cmp : Str → Str → Result Ordering\n",
     "def Str.Insts.CoreCmpOrd.cmp : Str → Str → Result Ordering :=\n  AeneasTextMap.compareStr\n"),
    ("axiom alloc.string.String.Insts.CoreCmpOrd.cmp\n  : String → String → Result Ordering\n",
     "def alloc.string.String.Insts.CoreCmpOrd.cmp\n  : String → String → Result Ordering :=\n"
     "  AeneasTextMap.compareString\n"),
    # The equality and partial order the `Ord` instances carry: unused by the
    # modelled operations, bound to the same byte-wise order so the
    # instances (and so the source functions) are computable.
    ("axiom Str.Insts.CoreCmpPartialOrdStr.partial_cmp\n  : Str → Str → Result (Option Ordering)\n",
     "def Str.Insts.CoreCmpPartialOrdStr.partial_cmp\n  : Str → Str → Result (Option Ordering) :=\n"
     "  AeneasTextMap.partialStr\n"),
    ("axiom Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool\n",
     "def Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool :=\n  AeneasTextMap.equalStr\n"),
    ("axiom alloc.string.String.Insts.CoreCmpPartialEqString.eq\n  : String → String → Result Bool\n",
     "def alloc.string.String.Insts.CoreCmpPartialEqString.eq\n  : String → String → Result Bool :=\n"
     "  AeneasTextMap.equalString\n"),
    ("axiom alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp\n"
     "  : String → String → Result (Option Ordering)\n",
     "def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp\n"
     "  : String → String → Result (Option Ordering) :=\n  AeneasTextMap.partialString\n"),
]


def bind_text_maps(text):
    """Bind a generated `BTreeMap` and its operations to `AeneasTextMap`, if it is used."""
    if "alloc.collections.btree.map.BTreeMap" not in text:
        return text
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1:
        raise AssertionError("unexpected generated module header")
    text = text.replace(header, header + "public import AeneasBorrowedText\npublic import AeneasTextMap\n")
    for axiom, definition in TEXT_MAP_BINDINGS:
        if text.count(axiom) == 1:
            text = text.replace(axiom, definition)
        elif axiom.split("\n")[0] in text:
            raise AssertionError(f"unexpected opaque declaration: {axiom.splitlines()[0]}")
    if "\naxiom " in text:
        raise AssertionError("an opaque declaration is left unbound in a text-map module")
    return text
# The pinned Aeneas release models `core::fmt::Arguments` and `rt::Argument` as
# `Unit`, so `format!` cannot be linked by giving `alloc::fmt::format` a body.
# Rename exactly the three calls of rustc's `format_args!` expansion to the model
# in proof/AeneasFormat.lean, and give the opaque `Display` impls of `bool`,
# `str` and `&T` (which the model never calls) the library's write-nothing body.
FORMAT_AXIOMS = {
    ("axiom alloc.fmt.format : core.fmt.Arguments → Result String\n"):
        "def alloc.fmt.format : String → Result String := AeneasFormat.format\n",
    ("axiom core.hint.must_use {T : Type _} : T → Result T\n"):
        "def core.hint.must_use {T : Type _} : T → Result T := AeneasFormat.mustUse\n",
}
FORMAT_IMPLS = [
    ("axiom Shared0T.Insts.CoreFmtDisplay.fmt\n"
     "  {T : Type _} (DisplayInst : core.fmt.Display T) :\n"
     "  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error)\n"
     "    × core.fmt.Formatter)\n"),
    ("axiom Bool.Insts.CoreFmtDisplay.fmt\n"
     "  :\n"
     "  Bool → core.fmt.Formatter → Result ((core.result.Result Unit\n"
     "    core.fmt.Error) × core.fmt.Formatter)\n"),
    ("axiom Str.Insts.CoreFmtDisplay.fmt\n"
     "  :\n"
     "  Str → core.fmt.Formatter → Result ((core.result.Result Unit\n"
     "    core.fmt.Error) × core.fmt.Formatter)\n"),
]
FORMAT_RESULTS = {"alloc.fmt.format": "AeneasFormat.format",
                  "core.hint.must_use": "AeneasFormat.mustUse"}
FORMAT_CALLS = {"core.fmt.rt.Argument.new_display": "AeneasFormat.display",
                "core.fmt.Arguments.new": "AeneasFormat.arguments"}


def bind_format(text):
    """Link a generated `format!` expansion, if there is one, to `AeneasFormat`."""
    if "alloc.fmt.format" not in text:
        return text
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1:
        raise AssertionError("unexpected generated header")
    for axiom, definition in FORMAT_AXIOMS.items():
        if text.count(axiom) > 1:
            raise AssertionError("duplicate opaque format declaration")
        text = text.replace(axiom, definition)
    for impl in FORMAT_IMPLS:
        if text.count(impl) > 1:
            raise AssertionError("duplicate opaque Display impl")
        text = text.replace(impl, impl.replace("axiom ", "def ", 1) + "  := AeneasFormat.unwritten\n")
    for call, model in FORMAT_CALLS.items():
        text = text.replace(call, model)
    # The bodies call the model directly; the linked definitions stay for
    # anything else that names them.
    for call, model in FORMAT_RESULTS.items():
        text = re.sub(r"(?<!def )\b" + re.escape(call) + r"\b", model, text)
    if "axiom alloc.fmt" in text or "core.fmt.rt.Argument.new" in text or "core.fmt.Arguments" in text:
        raise AssertionError("unexpected format! expansion")
    return text.replace(header, header + "public import AeneasFormat\n")


# `str::parse` is `FromStr::from_str`; the pinned Aeneas release leaves it,
# `ParseIntError` and the `u32`/`i32` `FromStr` impls opaque. Give each its
# meaning: `parse` calls the instance, the impls are the model in
# proof/AeneasParse.lean, and the error is `Unit` (`unwrap_or` discards it).
# The bodies then call the model directly, as `bind_format` does.
PARSE_AXIOMS = {
    "axiom core.num.error.ParseIntError : Type\n":
        "abbrev core.num.error.ParseIntError : Type := Unit\n",
    ("axiom core.str.Str.parse\n"
     "  {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst :\n"
     "  core.str.traits.FromStr F Clause0_Err) :\n"
     "  Str → Result (core.result.Result F Clause0_Err)\n"):
        ("def core.str.Str.parse\n"
         "  {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst :\n"
         "  core.str.traits.FromStr F Clause0_Err) :\n"
         "  Str → Result (core.result.Result F Clause0_Err) := traitsFromStrInst.from_str\n"),
    ("axiom U32.Insts.CoreStrTraitsFromStrParseIntError.from_str\n"
     "  : Str → Result (core.result.Result Std.U32 core.num.error.ParseIntError)\n"):
        ("def U32.Insts.CoreStrTraitsFromStrParseIntError.from_str\n"
         "  : Str → Result (core.result.Result Std.U32 core.num.error.ParseIntError) := AeneasParse.fromStrU32\n"),
    ("axiom I32.Insts.CoreStrTraitsFromStrParseIntError.from_str\n"
     "  : Str → Result (core.result.Result Std.I32 core.num.error.ParseIntError)\n"):
        ("def I32.Insts.CoreStrTraitsFromStrParseIntError.from_str\n"
         "  : Str → Result (core.result.Result Std.I32 core.num.error.ParseIntError) := AeneasParse.fromStrI32\n"),
}
PARSE_CALLS = {"core.str.Str.parse U32.Insts.CoreStrTraitsFromStrParseIntError": "AeneasParse.fromStrU32",
               "core.str.Str.parse I32.Insts.CoreStrTraitsFromStrParseIntError": "AeneasParse.fromStrI32"}


def bind_parse(text):
    """Link a generated `str::parse` of `u32` or `i32`, if there is one, to `AeneasParse`."""
    if "core.str.Str.parse" not in text:
        return text
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1:
        raise AssertionError("unexpected generated header")
    for axiom, definition in PARSE_AXIOMS.items():
        if text.count(axiom) > 1:
            raise AssertionError("duplicate opaque parse declaration")
        text = text.replace(axiom, definition)
    for call, model in PARSE_CALLS.items():
        text = text.replace(call, model)
    if "axiom core.str" in text or "axiom core.num" in text or re.search(r"(?<!def )core\.str\.Str\.parse", text):
        raise AssertionError("unexpected str::parse use")
    return text.replace(header, header + "public import AeneasParse\n")


SORT_AXIOM = ("axiom alloc.slice.Slice.sort\n"
              "  {T : Type _} (corecmpOrdInst : core.cmp.Ord T) : Slice T → Result (Slice T)\n")
SORT_DEFINITION = ("def alloc.slice.Slice.sort\n"
                   "  {T : Type} (corecmpOrdInst : core.cmp.Ord T) : Slice T → Result (Slice T) :=\n"
                   "  AeneasSort.sort corecmpOrdInst\n")
# Rust sort exports and whether their elements are i32. The default emitter
# sorts the argument array in place; proof/AeneasSortJs.lean ties the two.
SORTS = {("tools/vec_sort.rs", "sorted"): False, ("tools/vec_sort.rs", "sorted_signed"): True}


def bind_sort(text):
    """Link a generated `<[T]>::sort`, if there is one, to `AeneasSort.sort`."""
    if "alloc.slice.Slice.sort" not in text:
        return text
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1 or text.count(SORT_AXIOM) != 1:
        raise AssertionError("unexpected generated sort declaration")
    text = text.replace(SORT_AXIOM, SORT_DEFINITION)
    if "axiom alloc.slice" in text:
        raise AssertionError("unexpected slice axiom")
    return text.replace(header, header + "public import AeneasSort\n")


# `String` editing methods a `&mut String` goes through: the pinned Aeneas
# release leaves them opaque. Give each its model in proof/AeneasMutString.lean
# and have the bodies call the model directly.
MUT_STRING_AXIOMS = {
    "axiom alloc.string.String.clear : String → Result String\n":
        "def alloc.string.String.clear : String → Result String := AeneasMutString.clear\n",
    "axiom alloc.string.String.push_str : String → Str → Result String\n":
        "def alloc.string.String.push_str : String → Str → Result String := AeneasMutString.pushStr\n",
    "axiom alloc.string.String.push : String → Char → Result String\n":
        "def alloc.string.String.push : String → Char → Result String := AeneasMutString.push\n",
    ("axiom alloc.string.String.Insts.CoreOpsArithAddAssignShared0Str.add_assign\n"
     "  : String → Str → Result String\n"):
        ("def alloc.string.String.Insts.CoreOpsArithAddAssignShared0Str.add_assign\n"
         "  : String → Str → Result String := AeneasMutString.pushStr\n"),
    "axiom alloc.string.String.Insts.CoreCloneClone.clone : String → Result String\n":
        "def alloc.string.String.Insts.CoreCloneClone.clone : String → Result String := AeneasMutString.clone\n",
    ("axiom alloc.string.String.Insts.CoreOpsDerefDerefStr.deref\n"
     "  : String → Result Str\n"):
        ("def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref\n"
         "  : String → Result Str := AeneasMutString.deref\n"),
}
MUT_STRING_CALLS = {
    "alloc.string.String.clear": "AeneasMutString.clear",
    "alloc.string.String.push_str": "AeneasMutString.pushStr",
    "alloc.string.String.push": "AeneasMutString.push",
    "alloc.string.String.Insts.CoreOpsArithAddAssignShared0Str.add_assign": "AeneasMutString.pushStr",
    "alloc.string.String.Insts.CoreCloneClone.clone": "AeneasMutString.clone",
    "alloc.string.String.Insts.CoreOpsDerefDerefStr.deref": "AeneasMutString.deref",
}


def bind_mut_string(text):
    """Link a generated module's `String` edits, if it makes any, to `AeneasMutString`."""
    if not any(axiom in text for axiom in MUT_STRING_AXIOMS):
        return text
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1:
        raise AssertionError("unexpected generated header")
    for axiom, definition in MUT_STRING_AXIOMS.items():
        if text.count(axiom) > 1:
            raise AssertionError("duplicate opaque String declaration")
        text = text.replace(axiom, definition)
    for call, model in MUT_STRING_CALLS.items():
        text = re.sub(r"(?<!def )\b" + re.escape(call) + r"\b(?![._])", model, text)
    return text.replace(header, header + "public import AeneasMutString\n")


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise AssertionError(f"{cmd[0]} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def invoke_driver(root, env, out, fn, js, extra=()):
    """Run the certificate generator on a fresh path and retain both streams."""
    certificate = js.with_name(f"G{fn}.lean")
    if certificate.exists():
        raise AssertionError(f"certificate already exists: {certificate}")
    modules = [js.name, js, js.name]
    for spec, file in extra:
        modules += [spec, file, file.name]
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean",
                  "--direct-kernel", f"G{fn}",
                  certificate, f"{fn}Artifact", out / f"{fn}Artifact.lean", out / f"{fn}.json",
                  out / f"{fn}.manifest.json", js.name, *modules], env, check=False)
    return result, certificate


def driver(root, env, out, fn, js, extra=()):
    result, certificate = invoke_driver(root, env, out, fn, js, extra)
    expected = f"Aeneas exports certified: 1 ({fn}); not certified: 0.\n"
    if (result.returncode != 0 or result.stderr or result.stdout != expected
            or not certificate.is_file()):
        raise AssertionError(f"{fn} certificate generation failed (exit {result.returncode})\n"
                             f"{result.stdout}{result.stderr}")
    return certificate


def reject_duplicate_formal(root, env, out, fn, js, text):
    """Keep the original malformed helper as a parser control, outside the kernel inventory."""
    bad, count = re.subn(r"(function \$\w+_checkedAddU32\()(\$\w+), \$\w+\)", r"\1\2, \2)", text)
    if count != 1 or bad == text:
        raise AssertionError(f"{fn}: expected one checked-add helper declaration")
    reject_malformed(root, env, out, fn, js, bad, "duplicate formal")


def reject_malformed(root, env, out, fn, js, bad, label, extra=()):
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        edited = Path(scratch) / js.name
        edited.write_text(bad)
        result, certificate = invoke_driver(root, env, out, fn, edited, copy_imports(edited, extra))
        diagnostic = "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore."
        require_rejection(result, f"{fn} {label}", diagnostic)
        if result.stdout or result.stderr != diagnostic + "\n" or os.path.lexists(certificate):
            raise AssertionError(f"{fn}: unexpected parser output or partial certificate")
    print(f"  {fn}: {label} rejected by parser", flush=True)


def kernel(env, out, certificate):
    return run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                certificate], env, check=False)


def require_kernel_refusal(checked, certificate, label, *, guard=None, require_guard=False, move=None, field=None,
                           sort=None):
    diagnostic = require_rejection(checked, label)
    # Require the exact symbolic execution, translation or byte guard proof.
    # A parser, import or exact-byte error is not a refuted translation.
    lines = certificate.read_text().splitlines()
    failures = list(re.finditer(r"^(.+?\.lean):(\d+):\d+: error:", diagnostic, re.M))
    if not failures or diagnostic.count("error:") != len(failures):
        raise AssertionError(f"{label}: unexpected certificate errors\n{diagnostic}")
    guard_refused = False
    for i, failure in enumerate(failures):
        number = int(failure[2])
        end = failures[i + 1].start() if i + 1 < len(failures) else len(diagnostic)
        if Path(failure[1]).resolve() != certificate.resolve() or not 3 <= number <= len(lines):
            raise AssertionError(f"{label}: unexpected proof failure site\n{diagnostic}")
        tactic = lines[number - 1].strip()
        theorem = lines[number - 3]
        message = diagnostic[failure.end():end]
        if field is not None:
            prop = f"e0_{field}_valid = true"
            expected = ("(kernel) application type mismatch id (Eq.refl true) "
                        "argument has type true = true but function has type "
                        f"decide ({prop}) = true → decide ({prop}) = true")
            if (tactic != "decide_closed_kernel" or theorem != f"theorem e0_{field}_record :"
                    or lines[number - 2] != f"    {prop} := by"
                    or not " ".join(message.split()).startswith(expected)):
                raise AssertionError(f"{label}: expected a refuted record boundary check\n{diagnostic}")
            continue
        if sort is not None:
            if (tactic != "decide +kernel" or theorem != f"theorem e0_{sort}_sort : (JsCore.SortExport.check"
                    or not re.fullmatch(rf'    program "{sort}\.mjs" "{sort}"\)\.map \(·\.signed\) = some (true|false) := by',
                                        lines[number - 2])
                    or not " ".join(message.split()).startswith("Tactic `decide` proved that the proposition")):
                raise AssertionError(f"{label}: expected a refuted sort shape claim\n{diagnostic}")
            continue
        if move is not None:
            prop = f'(TextMove.check program "{move}.mjs" "{move}").isSome = true'
            if (tactic != "decide +kernel" or theorem != f"theorem e0_{move}_move : (JsCore.TextMove.check"
                    or lines[number - 2] != f'    program "{move}.mjs" "{move}").isSome = true := by'
                    or not " ".join(message.split()).startswith(
                        f"Tactic `decide` proved that the proposition {prop} is false")):
                raise AssertionError(f"{label}: expected a refuted String move claim\n{diagnostic}")
            continue
        if (tactic == "decide +kernel" and guard is not None
                and theorem == f"theorem e0_{guard}_guard : AeneasJsCoreCheck.guardedLiteral"
                and GUARD_REJECTION.search(message)):
            guard_refused = True
            continue
        claim = re.fullmatch(r"theorem e0_\w+_(computes|checks) :.*", theorem)
        mismatch = KERNEL_REJECTION.match(message)
        if (tactic != "decide_closed_kernel" or not claim or not mismatch
                or (claim[1] == "computes") != mismatch[1].startswith("Option.map")):
            raise AssertionError(f"{label}: expected a kernel refutation of the translation\n{diagnostic}")
    if require_guard and not guard_refused:
        raise AssertionError(f"{label}: guard disagreement was not proved")


def prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports, flags=(), start_from=None):
    """Compile `source` with Charon and Aeneas and export each listed function's tree.
    With `start_from`, Charon translates only that function and what it calls.
    Returns the LLBC and the Lean environment that sees the artifacts."""
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{out}:{os.environ.get('LEAN_PATH', '')}")
    llbc = out / f"{name}.llbc"
    start = [f"--start-from=crate::{start_from}"] if start_from else []
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", *start,
         f"--dest-file={llbc}", "--", f"--crate-name={crate}", "--crate-type=lib", "--edition=2024",
         "-C", "overflow-checks=on", root / source], rust_env)
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", out, "-namespace", namespace], rust_env)
    generated = out / f"{name}.lean"
    generated.write_text(bind_mut_string(bind_sort(bind_parse(bind_text_maps(bind_format(bind_decimal(generated.read_text())))))))
    run(["lean", "-DwarningAsError=true", f"--root={out}", "-o", out / f"{name}.olean", out / f"{name}.lean"], env)
    target_flags, bindings = target64(out, name, llbc) if source in TARGET64_SOURCES else ([], {})
    for fn in exports:
        move = (source, fn) in TEXT_MOVES
        bound = source in BYTE_SOURCES or move or (source, fn) in RECORDS
        unit, artifact = out / f"{fn}.json", out / f"{fn}Artifact.lean"
        if (source, fn) in SORTS:
            # A sort has no scalar tree: the certificate names the Rust function and
            # proves it equal to the sort model, and the JavaScript by shape.
            signed = SORTS[(source, fn)]
            unit.write_text(json.dumps({"functions": [{"name": f"{namespace}.{fn}", "parameters": [],
                                                       "result": "vector", "body": None}]}))
            artifact.write_text(f"import {name}\n")
            run(["lean", "-DwarningAsError=true", f"--root={out}", "-o", out / f"{fn}Artifact.olean", artifact], env)
            (out / f"{fn}.manifest.json").write_text(json.dumps({
                "roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
                "boundary": "checked_rust_vector", "sort": {"element": "i32" if signed else "u32"}}))
            continue
        # The text-map mode reads the target header before its flags.
        modes = ([*target_flags, *flags] if source in TEXT_MAP_SOURCES
                 else [*flags, *(target_flags if bound else [])])
        run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunAeneasScalar.lean", name,
             f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls", *modes], env)
        run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
             "-o", out / f"{fn}Artifact.olean", artifact], env)
        manifest = {"roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
                    "boundary": "checked_rust_text" if move else "checked_rust_scalars",
                    **(bindings if bound else {})}
        views = payload_views(llbc, unit)
        if views:
            manifest["payload_views"] = views
        (out / f"{fn}.manifest.json").write_text(json.dumps(manifest))
    return llbc, env


def certify(root, env, out, label, fn, js, extra=(), *, literal=False, move=False, field=False, shared=False,
            sort=False):
    certificate = driver(root, env, out, fn, js, extra)
    checked = kernel(env, out, certificate)
    if checked.returncode != 0:
        raise AssertionError(f"{label} certificate failed (exit {checked.returncode})\n"
                             f"{checked.stdout}{checked.stderr}")
    if (move or field) and (checked.stderr or "sorryAx" in checked.stdout or any(
            f"'G{fn}.e0_{fn}_{claim}' depends on axioms:" not in checked.stdout
            for claim in (("agrees", "rejects", "shared") if shared else ("agrees", "rejects")))):
        raise AssertionError(f"{label}: incomplete source-bound boundary proof")
    if sort and (checked.stderr or "sorryAx" in checked.stdout
                 or f"'G{fn}.e0_{fn}_agrees' depends on axioms:" not in checked.stdout):
        raise AssertionError(f"{label}: incomplete sort proof")
    if literal and f"'G{fn}.e0_{fn}_short' depends on axioms:" not in checked.stdout:
        raise AssertionError(f"{label}: short-slice proof missing")
    print(f"{label}: certified", flush=True)


def copy_imports(edited, extra):
    imports = []
    for spec, runtime in extra:
        copy = edited.with_name(runtime.name)
        copy.write_bytes(runtime.read_bytes())
        imports.append((spec, copy))
    return imports


def refuted(root, env, out, label, fn, js, text, mutated, extra=(), *, literal=False, move=False, field=False,
            sort=False):
    """The kernel must refute the certificate of the edited module."""
    if mutated == text:
        raise AssertionError(f"{fn} mutation {label} left the bytes unchanged")
    # include_str resolves each module relative to the certificate. Give
    # mutations their own complete byte set and leave positive files intact.
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        edited = Path(scratch) / js.name
        edited.write_text(mutated)
        certificate = driver(root, env, out, fn, edited, copy_imports(edited, extra))
        checked = kernel(env, edited.parent, certificate)
        require_kernel_refusal(checked, certificate, f"{fn} mutation {label}",
                               guard=fn if literal else None, require_guard=label in BYTE_MUTATIONS,
                               move=fn if move else None, field=fn if field else None, sort=fn if sort else None)
    print(f"  {fn}: {label}: refused", flush=True)


# All and Completed both return 23. Only Active (8) returns 71.
DISPATCH_ACTIVE = (MUTATIONS["enum discriminant changed"][0], r"\g<1>0x8;")


def equivalent_dispatch_edit(text):
    """Require both historical edits to produce the same control in the Filter fixture."""
    pattern, replacement = MUTATIONS["enum discriminant changed"]
    same, count = re.subn(pattern, replacement, text)
    previous = re.sub(*MUTATIONS["hex constant changed"], text, count=1)
    if count != 1 or previous != same or same == text:
        raise AssertionError("dispatch: expected one Completed discriminant as the first hex constant")
    return same


def certify_dispatch_control(root, env, out, js, text):
    same = equivalent_dispatch_edit(text)
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        edited = Path(scratch) / js.name
        edited.write_text(same)
        certificate = driver(root, env, out, "dispatch", edited)
        checked = kernel(env, edited.parent, certificate)
        if (checked.returncode != 0 or checked.stderr or "sorryAx" in checked.stdout or any(
                f"'Gdispatch.e0_dispatch_{claim}' depends on axioms:" not in checked.stdout
                for claim in ("agrees", "rejects"))):
            raise AssertionError(f"dispatch equivalent tag failed (exit {checked.returncode})\n"
                                 f"{checked.stdout}{checked.stderr}")
    print("  dispatch: equivalent low-bit edit preserved both claims", flush=True)


def certify_fixture(root, bundle, out_root, emitter, default_emitter, scalar, rust_env, fixture):
    name, source, crate, namespace, exports, *flags = fixture
    certified, refused = [], []
    if name not in DEFAULT_EMITTER:
        out = out_root / name
        _, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports, *flags)
        for fn in exports:
            table = (source, fn) in PRIVATE_TABLES
            literal = source in BYTE_SOURCES and not table
            move = (source, fn) in TEXT_MOVES
            field = (source, fn) in RECORDS or (source, fn) in PROJECTIONS
            store = (source, fn) in STORES
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", out / f"{fn}.json", out / f"{fn}.manifest.json", js,
                 *(["--text-values"] if move else []), *(["--live-record-updates" if store else "--live-products"] if field else [])])
            certify(root, env, out, f"{name}.{fn}", fn, js, literal=literal, move=move,
                    field=field, shared=(source, fn) in SHARED_RECORDS)
            certified.append(fn)
            text = js.read_text()
            if "checkedAddU32(" in text:
                reject_duplicate_formal(root, env, out, fn, js, text)
                if not re.search(MUTATIONS["sum operand changed"][0], text):
                    raise AssertionError(f"{fn}: missing checked-add call mutation")
            mutations = {**MUTATIONS, **BYTE_MUTATIONS} if literal else MUTATIONS
            if table:
                mutations = TABLE_MUTATIONS
            if move:
                mutations = TEXT_MUTATIONS
            if field:
                mutations = record_edits(source, fn)
            if (name, fn) == ("EnumMatches", "dispatch"):
                certify_dispatch_control(root, env, out, js, text)
                mutations = {**mutations, "hex constant changed": DISPATCH_ACTIVE}
            for label, (pattern, replacement) in mutations.items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0:
                    if (table or move or field or label in BYTE_MUTATIONS or
                            (name == "GenericDispatch" and label == "trait instances swapped")):
                        raise AssertionError(f"{name}.{fn}: missing mutation target for {label}")
                    continue
                if (name, fn, label) in EQUIVALENT:
                    continue
                refuted(root, env, out, label, fn, js, text, mutated, literal=literal, move=move, field=field)
                refused.append([fn, label])
    else:
        if name not in PER_EXPORT_AENEAS:
            _, env = prepare(root, bundle, rust_env, out_root / name, name, source, crate, namespace, exports, *flags)
        for fn in exports:
            out = out_root / name
            if name in PER_EXPORT_AENEAS:
                out = out / fn
                llbc, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, [fn], start_from=fn)
            else:
                # The export and what it calls, as compile_crate.sh would compile a crate holding only those.
                llbc = out / f"{fn}.llbc"
                run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
                     f"--start-from=crate::{fn}", f"--dest-file={llbc}", "--", f"--crate-name={crate}",
                     "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / source], rust_env)
            runtime = out / "scalar.mjs"
            runtime.write_bytes(scalar.read_bytes())
            extra = [("./scalar.mjs", runtime)]
            bindings = out / f"{fn}.bindings.json"
            bindings.write_text(json.dumps({"exports": {fn: fn}, "imports": {}}))
            js = out / f"{fn}.mjs"
            run([default_emitter, llbc, js, bindings])
            certify(root, env, out, f"{name}.{fn} (default emitter)", fn, js, extra, sort=(source, fn) in SORTS)
            certified.append(fn)
            text = js.read_text()
            if name == "Iterators":
                # Retain the historical malformed module as a separate parser control.
                declaration = "function $u32_div("
                if text.count(declaration) != 1 or text.count("function $u32_rem(") != 1:
                    raise AssertionError(f"{fn}: expected both unsigned helpers")
                bad = text.replace(declaration, "function $u32_rem(")
                reject_malformed(root, env, out, fn, js, bad, "duplicate helper", extra)
            if name == "DecimalStep":
                # The generic certificate proves agreement. Also require totality
                # and the decimal specification of the same generated Rust model.
                run(["lean", "-DwarningAsError=true", root / "proof/DecimalStepSpec.lean"], env)
                for label, old, new in [
                    ("digit offset", "$add(48,", "$add(49,"),
                    ("u32 guard", "value > 0xffffffff", "value > 0xfffffffe"),
                ]:
                    if text.count(old) != 1:
                        raise AssertionError(f"{fn}: expected one {label} mutation site")
                    refuted(root, env, out, label, fn, js, text, text.replace(old, new), extra)
                    refused.append([fn, label])
            edits = default_edits(name, fn, text)
            if (source, fn) in SORTS and "sort reversed" not in dict(edits):
                raise AssertionError(f"{name}.{fn}: missing mutation target for sort reversed")
            for label, mutated in edits:
                refuted(root, env, out, label, fn, js, text, mutated, extra, sort=(source, fn) in SORTS)
                refused.append([fn, label])
    return {"fixture": name, "exports": certified, "mutations": refused}


def main():
    root, bundle, out_root, emitter, default_emitter, scalar = map(Path, sys.argv[1:7])
    only = None
    if sys.argv[7:8] == ["--only"] and len(sys.argv) == 9:
        only = set(sys.argv[8].split(","))
        unknown = only - {fixture[0] for fixture in FIXTURES}
        if unknown:
            raise SystemExit(f"unknown fixtures: {', '.join(sorted(unknown))}")
    elif len(sys.argv) != 7:
        raise SystemExit(__doc__)
    toolchain = re.search(r'channel = "([^"]+)"', (root / "rust-toolchain.toml").read_text()).group(1)
    rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    # Preserve the serial order even when several fixtures complete out of order.
    selected = [f for default in (False, True) for f in FIXTURES
                if (f[0] in DEFAULT_EMITTER) == default and (only is None or f[0] in only)]
    names = [f[0] for f in selected]
    if not names or len(names) != len(set(names)):
        raise AssertionError("fixture names must be nonempty and unique")
    workers = int(os.environ.get("VETCH_AENEAS_FIXTURE_WORKERS", "1"))
    if workers not in (1, 2):
        raise ValueError("VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2")
    manifest = os.environ.get("VETCH_AENEAS_FIXTURE_MANIFEST")
    if manifest and Path(manifest).exists():
        raise FileExistsError(manifest)

    def check(fixture):
        return certify_fixture(root, bundle, out_root, emitter, default_emitter, scalar, rust_env, fixture)

    started = monotonic()
    if workers == 1:
        results = list(map(check, selected))
    else:
        # Each fixture writes to its own directory; all cross-fixture inputs
        # are read-only. Wait for both workers and propagate every failure.
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(check, selected))
    if [(r["fixture"], r["exports"]) for r in results] != [(f[0], list(f[4])) for f in selected]:
        raise AssertionError("fixture export inventory is incomplete or reordered")
    if manifest:
        with Path(manifest).open("x") as output:
            output.write(json.dumps(results, indent=2) + "\n")
    certified = sum(len(r["exports"]) for r in results)
    refused = sum(len(r["mutations"]) for r in results)
    print(f"aeneas units: {certified} exports certified, {refused} mutations refused.", flush=True)
    print(f"aeneas fixtures: {monotonic() - started:.1f}s with {workers} worker(s).", flush=True)



if __name__ == "__main__":
    main()
