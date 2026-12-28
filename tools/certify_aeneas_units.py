"""Certify exact shared Core/Oxc output from the Aeneas and LLBC frontends.

usage: certify_aeneas_units.py ROOT BUNDLE OUT AENEAS_EMITTER LLBC_EMITTER [--preflight [--lake-driver MODULE]] [--only SELECTOR[,SELECTOR...]]

For each fixture below, compiles the Rust source with Charon and Aeneas,
exports each listed function with AeneasExport.fromEnvironment, emits it with
AENEAS_EMITTER (the compact-control scalar-unit-emit) and runs
proof/ValidateAeneasJsMain.lean. Every listed export must be certified and its
certificate must pass Lean's kernel. Then each applicable edit in MUTATIONS is
applied to each module, and the kernel must refute the edited certificate.

Each scalar fixture in DEFAULT_EMITTER is emitted by LLBC_EMITTER (the compact-control
build of llbc-emit-js), one standalone module per export. Charon starts from
that function, so the module holds it and what it calls. Every listed
export must be certified against its Aeneas tree in the same way, and the edits
in DEFAULT_MUTATIONS must be refuted.
Fixtures in PER_EXPORT_AENEAS are also translated by Aeneas one export at a time.
REGISTRY_FIXTURES reuse the LLBC and combined module from an offline native
comparison. These exports are tracked separately from the local source ledger.
VsimdHex uses a table invariant and an exhaustive byte proof instead of a
scalar export tree. Both target models and their emitted bytes must agree.
PhfDisplace, SignedBitwise, SignedCasts, SignedWrapping, CheckedBits and CollectionText
each use one LLBC and shared module to prove all-input agreement with
fresh Aeneas definitions and explicit standard-library models.
Each altered file must have a wrong result. CheckedBits proves the guarded
body in JsCore directly, including integer overflow on invalid counts.
CollectionPop proves the extracted Vec::pop loop against its shared module,
including both checked arithmetic operations and their overflow paths.
ConstArithmetic, SignedArithmetic, SignedOrder, SignedDivision, SignedPick and ClosureOnce check their guarded
entries and prove exact results, overflow or division by zero directly in JsCore.
SignedPair checks a generic swap, both private arrays and the returned named fields.
CheckedOptions, CheckedUnsigned and CheckedDivision prove the private Option cell
and public scalar result, including zero divisors, signed division overflow and
unsigned products beyond exact binary64 integers. SignedProduct and CheckedProduct
check signed products before conversion to a 32-bit result. SignedUnwrap checks
a checked product with a different fallback and an explicit Result panic.
GenericClosure checks the captured sum, two doublings and final checked addition.
WrappingShifts checks signed results for every unsigned shift count after masking.
WordNegation binds the three opaque negation methods to the checked and wrapping
subtraction models, with LLBC identity checks before any proof is generated.

--only accepts fixture names and individual NAME.export selectors, for example
--only Moves.keep,VecMacro. Each selection uses the fixture's usual source model.
Run with the build's oleans and the Aeneas library on LEAN_PATH.
The kernel gate compiles its untrusted generator once per invocation. Each
source artifact, generated certificate and mutant keeps its own kernel check.

--preflight uses the same extraction, emission and edit inventory but only
interprets the diagnostic checks. It cannot write a certification receipt.
The fixture runner can pass --lake-driver MODULE after --preflight while
holding the checker lock over its rehashed Lake build.
"""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from hashlib import sha256
from itertools import groupby
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import shlex
import subprocess
import sys
import tempfile
from threading import Lock
from time import monotonic

import crate_parity
import certificate_preflight
import certify_displace
import certify_oxc_hints
import certify_signed
import certify_signed_arithmetic
import certify_collection_pop
import certify_collection_text
import certify_vsimd
from aeneas_export_batch import run_export_batch
from certify_crate import parser_checked, reflected_binding
from check_trie_bounds import check_bounds
from test_validation import require_rejection
from validation_timing import TIMINGS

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
    ("OptionPredicates", "tools/option_predicates.rs", "option_predicates", "OptionPredicateSource",
     ["present", "absent", "copied"]),
    ("OrdMethods", "tools/ord_methods.rs", "ord_methods", "OrdMethodsSource",
     ["min_u32", "max_u32", "clamp_u32"]),
    ("ByteMatches", "tools/aeneas_byte_matches_fixture.rs", "aeneas_byte_matches_fixture", "ByteMatchSource",
     ["boundary", "grouped", "returning", "looping", "local"]),
    ("DefaultLoops", "tools/default_emitter_fixture.rs", "default_emitter_fixture", "DefaultSource",
     ["pick", "clamp", "rotate", "captured", "flip", "classify", "calls", "nested"]),
    ("MutString", "tools/mut_string.rs", "mut_string", "MutStringSource", ["append", "decorate"], ["--mut-string"]),
    ("Branching", "tools/branching.rs", "branching", "BranchingSource",
     ["equal_u32", "different_u32", "equal_bool", "different_bool", "both", "either"]),
    ("GuardOrder", "tools/guard_order.rs", "guard_order", "GuardOrderSource",
     ["comparison_order", "false_only"]),
    ("GuardSlices", "tools/guard_order.rs", "guard_order", "GuardOrderSource",
     ["guard_order", "other_slice"]),
    ("DecimalStep", "tools/decimal_step.rs", "decimal_step", "DecimalStepSource", ["decimal_step"]),
    ("VecMacro", "tools/vec_macro.rs", "vec_macro", "VecMacroSource", ["list", "repeated", "empty"], ["--vec-macro"]),
    ("CheckedAdd", "tools/checked_add.rs", "checked_add", "CheckedAddSource", ["checked_add"]),
    ("CompareNot", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u32", "ge_u32", "not", "outside", "clamp"]),
    # The public arguments are u32. Only the two local casts depend on the target.
    ("CompareNotUsize", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["ge_usize", "gt_usize"]),
    ("Assertions", "tools/assertions.rs", "assertions", "AssertionsSource",
     ["assert_below", "debug_enabled", "unreachable_code"]),
    ("ConstItems", "tools/const_items.rs", "const_items", "ConstItemsSource",
     ["capped", "doubled", "enabled", "tier", "max_distance", "bit_index", "byte_limit", "long_limit", "bit_width"]),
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
    # taken and returned at the boundary as `{ $tag: "Variant", field: value }`.
    # `pair` (two payload arguments, nine dispatch arms) exhausts the kernel's memory for now.
    ("PayloadEnum", "tools/payload_enum.rs", "payload_enum", "PayloadSource",
     ["tagged_size", "shape", "perimeter", "reshape"], ["--scalar-enum-match"]),
    ("Try", "tools/aeneas_try_fixture.rs", "aeneas_try_fixture", "TrySource",
     ["sum_or", "sum_code", "is_zero"]),
    ("Unwrap", "tools/unwrap.rs", "unwrap", "UnwrapSource",
     ["parse_unwrap", "parse_expect", "parse_or"]),
    ("DefaultUnwrap", "tools/unwrap.rs", "unwrap", "UnwrapSource",
     ["half_unwrap", "half_expect", "half_or"]),
    ("ResultTry", "tools/result_try.rs", "result_try", "ResultTrySource",
     ["recover", "checked_sub", "chain"]),
    ("BitOps", "tools/aeneas_bit_ops_fixture.rs", "aeneas_bit_ops_fixture", "BitOpsSource",
     ["mask", "merge", "toggle", "high_bits", "shared", "bumped"]),
    ("ScalarBitOps", "tools/bit_ops.rs", "bit_ops", "ScalarBitOpsSource",
     ["and_u32", "or_u32", "xor_u32", "not_u32", "low_byte", "shl_u32", "shr_u32", "pack"]),
    ("Wrapping", "tools/wrapping_checked.rs", "wrapping_checked", "WrappingSource",
     ["wrapping_add_u32", "wrapping_sub_u32", "wrapping_shl_u32", "wrapping_shr_u32"]),
    ("DefaultWrapping", "tools/wrapping_checked.rs", "wrapping_checked", "DefaultWrappingSource",
     ["wrapping_mul_u32"]),
    # The u8 comparisons use shared Aeneas lowering. The other comparisons use LLBC.
    ("CompareNotU8", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u8", "lt_u8"]),
    ("Moves", "tools/aeneas_text_moves.rs", "moves", "MoveSource", ["keep", "plus", "minus"]),
    ("Bytes", "tools/aeneas_literal_bytes.rs", "bytes", "ByteSource",
     ["bytes_head", "second", "large", "at_max", "table_const", "table_arg"]),
    ("ByteEmpty", "tools/byte_empty.rs", "byte_empty", "ByteEmptySource", ["byte_empty"]),
    # The generic agreement claim excludes out-of-bounds errors. Each emitter
    # applies export_bad_offset to its own parsed bytes in a separate proof.
    ("ByteIndex", "tools/byte_index.rs", "byte_index", "ByteIndexSource", ["read_byte"]),
    ("U8Ops", "tools/u8_ops.rs", "u8_ops", "U8OpsSource",
     ["id_u8", "widen_u8", "narrow_u32", "less_u8", "at_most_u8", "same_u8", "larger_u8",
      "add_u8", "sub_u8", "spread_u8", "mul_u8", "div_u8", "rem_u8"]),
    ("U64Ops", "tools/u64_ops.rs", "u64_ops", "U64OpsSource",
     ["id_u64", "less_u64", "at_most_u64", "same_u64", "larger_u64", "add_u64", "sub_u64", "spread_u64",
      "add_literal_u64", "shl_u64", "shr_u64", "shl_literal_u64", "shr_literal_u64", "mul_u64",
      "wrapping_mul_u64", "xor_u64",
      "byte_to_u64", "word_to_u64", "u64_to_byte", "u64_to_word", "byte_from", "word_from", "upper_product"]),
    ("Generics", "tools/generics.rs", "generics", "GenericsModel",
     ["pick_u32", "pick_bool", "sides_total", "square_total", "rect_total", "mixed", "scores", "chosen_total",
      "swapped_left", "swapped_flag", "tiles"],
     ["--inline-record-calls"]),
    # Shared LLBC monomorphisation, independent of the Aeneas-side specialisation above.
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
    ("CollectionPop", "tools/collections.rs", "collections", "PopModel", ["pop_twice"]),
    ("CollectionText", "tools/collections.rs", "collections", "CollectionModel",
     ["copies", "different", "same", "shout"]),
    ("SignedBitwise", "tools/bit_ops.rs", "bit_ops", "SignedModel", ["and_i32", "or_i32", "xor_i32"]),
    ("CheckedBits", "tools/bit_ops.rs", "bit_ops", "SignedModel", ["not_i32", "shl_i32", "shr_i32", "shr_by_i32"]),
    ("SignedCasts", "tools/signed_float.rs", "signed_float", "SignedModel",
     ["equal_i32", "i32_to_u32", "u32_to_i32"]),
    # Aeneas rejects the unrelated f64 constant in the whole source file.
    # Keep the original integer globals and their initializers in the proof.
    ("ConstArithmetic", "tools/const_items.rs", "const_items", "SignedModel", ["shifted", "masked"]),
    ("SignedArithmetic", "tools/signed_float.rs", "signed_float", "SignedModel",
     ["add_i32", "sub_i32", "neg_i32", "offset"]),
    ("SignedUnwrap", "tools/unwrap.rs", "unwrap", "SignedModel", ["check_unwrap", "checked"]),
    ("SignedProduct", "tools/signed_float.rs", "signed_float", "SignedModel", ["mul_i32"]),
    ("CheckedProduct", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel", ["checked_mul_i32"]),
    ("SignedDivision", "tools/signed_float.rs", "signed_float", "SignedModel", ["div_i32"]),
    ("SignedOrder", "tools/signed_float.rs", "signed_float", "SignedModel",
     ["less_i32", "at_most_i32", "sign"]),
    ("SignedPick", "tools/generics.rs", "generics", "SignedModel", ["pick_i32"]),
    ("SignedPair", "tools/generics.rs", "generics", "SignedModel", ["make_pair"]),
    ("ClosureOnce", "tools/closures.rs", "closures", "SignedModel", ["once"]),
    ("GenericClosure", "tools/closures.rs", "closures", "SignedModel", ["generic"]),
    ("CheckedOptions", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["checked_add_i32", "checked_sub_i32", "checked_add_u32", "checked_sub_u32"]),
    ("CheckedDivision", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["checked_div_i32"]),
    ("CheckedUnsigned", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["checked_rem_u32", "checked_mul_u32", "checked_div_u32"]),
    ("WrappingShifts", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["wrapping_shl_i32", "wrapping_shr_i32"]),
    ("WordNegation", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["checked_neg_i32", "wrapping_neg_i32", "wrapping_neg_u32"]),
    ("SignedWrapping", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel",
     ["wrapping_add_i32", "wrapping_sub_i32", "wrapping_mul_i32"]),
    ("ClosureCalls", "tools/closures.rs", "closures", "ClosureCallsSource",
     ["direct", "captured", "bumped", "selected_bump", "mapped", "flag"]),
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

# Both drivers use shared Core and compact control flow. These fixtures start from LLBC.
DEFAULT_EMITTER = {"VecMacro", "VecSort", "MutString", "DecimalStep", "DefaultLoops", "Branching", "GuardOrder", "GuardSlices", "CheckedAdd", "CompareNot", "ConstItems", "Closures", "Iterators",
                   "OptionPredicates", "OrdMethods", "DefaultUnwrap", "ByteEmpty", "ByteIndex", "CompareNotUsize",
                   "BitOpsArith", "ClosureCalls", "DefaultGenerics", "U8Ops", "U64Ops", "IntegerToString",
                   "TextMaps", "FormatMacro", "StrParse", "Assertions", "DefaultWrapping", "SignedBitwise", "SignedCasts",
                   "CheckedBits", "SignedWrapping", "CollectionText", "CollectionPop",
                   "ConstArithmetic", "SignedArithmetic", "SignedOrder", "SignedDivision", "SignedPick", "SignedPair", "ClosureOnce",
                   "SignedProduct", "CheckedProduct", "SignedUnwrap", "GenericClosure", "CheckedOptions",
                   "CheckedUnsigned", "CheckedDivision", "WrappingShifts", "WordNegation"}

# Default-emitter fixtures that Aeneas translates only one export at a time (`const_items.rs`
# has `f64` constants, which Aeneas refuses).
# For pointer-aware exports use the very same LLBC bytes for Aeneas and emitted JS.
PER_EXPORT_AENEAS = {"GuardSlices", "ConstItems", "DecimalStep", "Iterators", "BitOpsArith", "ClosureCalls", "ByteEmpty",
                     "ByteIndex", "CompareNotUsize", "DefaultWrapping"}

# Registry packages have no local Rust source in the feature-function ledger.
# Preserve the combined module used for native parity, even for a single export.
REGISTRY_FIXTURES = [
    ("MinimalLexical", None, "minimal-lexical", "Masks.mask", list(crate_parity.MASKS)),
    ("PhfPtrhash", None, "ptrhash", "PhfModel.ptrhash", ["fast_reduct32", "hash_pilot"]),
    ("NomPredicates", None, "nom", "NomPredicatesModel.character", list(crate_parity.NOM_PREDICATES)),
    certify_displace.FIXTURE,
    certify_vsimd.FIXTURE,
    certify_oxc_hints.FIXTURE,
]
GROUPS = [*FIXTURES, *REGISTRY_FIXTURES]
DEFAULT_GROUPS = DEFAULT_EMITTER | {f[0] for f in REGISTRY_FIXTURES}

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
}

# In shared output every entry returns a helper call, and almost every literal is
# held in a fresh local. Keep these broad negative controls at the exports where
# they were required before the shared transition. Labels with a specific
# semantic target (bounds, operations, fields, etc.) remain independent.
# A group mapped to None covers its entire scalar result inventory. Dedicated
# result mutations (returned comparisons and projections) have priority.
CONSTANT_RESULT_CONTROLS = {
    "DefaultLoops": {"pick", "clamp", "rotate", "flip", "classify", "calls"},
    "CompareNot": {"clamp"}, "ConstItems": {"doubled", "max_distance", "bit_index"},
    "Iterators": {"halves"}, "BitOpsArith": {"mul_u32"},
    "U8Ops": {"id_u8", "widen_u8", "larger_u8", "add_u8", "sub_u8", "spread_u8", "mul_u8"},
    "U64Ops": {"id_u64", "larger_u64", "add_u64", "sub_u64", "spread_u64", "add_literal_u64"},
    **dict.fromkeys(("GuardOrder", "GuardSlices", "CheckedAdd", "Assertions", "Closures", "ByteIndex",
                     "DefaultGenerics", "ClosureCalls", "FormatMacro")),
}
LITERAL_CONTROLS = {
    "OptionPredicates": {"copied"}, "GuardOrder": {"comparison_order"}, "Iterators": None,
    "ConstItems": {"capped", "tier", "bit_index", "byte_limit", "bit_width"},
    "DefaultGenerics": {"sides_total"}, "TextMaps": {"definition_slot"},
}


# Shared Core's Oxc output uses fresh identifiers. Match the checked operation and
# capture its operands, never a particular symbol number. Each edit starts from
# the exact module accepted by the positive proof.
DEFAULT_MUTATIONS = {
    "decimal limit excluded": (r"if \(value > limit\)", "if (value >= limit)"),
    "parse sign dropped": (r"return negative \? 0 - value : value;", "return value;"),
    "decimal conversion dropped": (r'= "" \+ (\$\w+);', r'= \1;'),
    "decimal text prefixed": (r'= "" \+ (\$\w+)', r'= "+" + \1'),
    "loop bound": (r"(const \$\w+ = \$\w+ > )(?:0|\$\w+);", r"\g<1>1;"),
    "step changed": (r"(= \$\w+_checkedSubU32\(\$\w+, )(?:1|\$\w+)\);", r"\g<1>2);"),
    "checked add dropped": (r"= \$\w+_checkedAddU32\((\$\w+), \$\w+\);", r"= \1;"),
    "negation dropped": (r"= (\$\w+) === false;", r"= \1;"),
    "literal changed": (r"(const \$\w+ = )(\d+);", lambda m: f"{m[1]}{int(m[2]) + 1};"),
    "condition negated": (r"if \((!?)(\$\w+)\)", lambda m: f"if ({'' if m[1] else '!'}{m[2]})"),
    "returned a constant": (r"return \$\w+\([^;\n]*\);(?=\s*\}\s*export \{)", "return 12345;"),
    "subtract made add": (r"(const (\$\w+) = \$\w+) - (\$\w+;\s*if \(\2) < 0\)", r"\1 + \3 > 0xffffffff)"),
    "comparison flipped": (r"= (\$\w+) <(=?) (\$\w+);", r"= \1 >\2 \3;"),
    "division made remainder": (r"return Math.floor\((\$\w+) / (\$\w+)\);", r"return \1 % \2;"),
    "multiplication made addition": (r"= (\$\w+) \* (\$\w+);", r"= \1 + \2;"),
    "remainder made division": (r"return (\$\w+) % (\$\w+);", r"return Math.floor(\1 / \2);"),
    "divisor changed": (r"(= \$\w+_checked(?:Div|Rem)U32\(\$\w+, )\$\w+\);", r"\g<1>3);"),
    "u8 guard widened": (r"> 255\)(?= \{\s*throw new RangeError)", "> 256)"),
    "u8 cast narrowed": (r"% 256;", "% 255;"),
    "u8 add bound widened": (r"> 255\)(?= \{\s*throw new Error)", "> 256)"),
    "u64 guard widened": (r"> 18446744073709551615n\)(?= \{\s*throw new RangeError)", "> 18446744073709551616n)"),
    "u64 sum bound widened": (r"> 18446744073709551615n\)(?= \{\s*throw new Error)", "> 18446744073709551616n)"),
    "u64 difference bound moved": (r"< 0n\)(?= \{\s*throw new Error)", "< 1n)"),
    "u64 shift bound widened": (r"64n <= (\$\w+)", r"65n <= \1"),
    "u64 shift bound narrowed": (r"64n <= (\$\w+)", r"63n <= \1"),
    "u64 shift count masked before guard": (r"64n <= (\$\w+)", r"64n <= (\1 % 64n)"),
    "u64 shift modulus changed": (r"% 18446744073709551616n", "% 18446744073709551615n"),
    "u64 shift direction changed": (r" (<<|>>) ", lambda m: " >> " if m[1] == "<<" else " << "),
    "u64 sum made difference": (r"= (\$\w+) \+ (\$\w+);(?=\s*if \(\$\w+ > 18446744073709551615n)", r"= \1 - \2;"),
    "u64 literal changed": (r"(const \$\w+ = )(\d+)n;", lambda m: f"{m[1]}{int(m[2]) + 1}n;"),
    "format separator changed": (r'"} × "', '"} + "'),
    "format argument dropped": (r'(= "" \+ \$\w+ \+ " \{" \+ )\$\w+', r'\g<1>""'),
    "map insert dropped": (r"(const \$\w+ = )\$\w+_mapInsert\([^;]*\);", r"\1null;"),
    "map key and value swapped": (r"(= \$\w+_mapInsert\([^,]+), (\$\w+), (\$\w+)\)", r"\1, \3, \2)"),
    "map insert keeps the old value": (
        r"(const (\$\w+) = (\$\w+)\.get\((\$\w+)\);\s*\3\.set\(\4, )\$\w+\);", r"\1\2);"),
    "sort reversed": (r"\(a, b\) => a - b", "(a, b) => b - a"),
    "string append dropped": (r"(\w+\.value = \w+\.value) \+ \w+;", r"\1;"),
    "new map made weak": (r"store\.set\(token, new Map\(\)\);", "store.set(token, new WeakMap());"),
    "new map not stored": (r"\s+store\.set\(token, new Map\(\)\);", ""),
}


def result_mutation(name, fn):
    """A unique returned comparison or projection, leaving guards and helper reads alone."""
    if name == "DefaultGenerics" and fn in {"swapped_left", "swapped_flag"}:
        slot = int(fn == "swapped_flag")
        return ("pair field switched",
                rf"(const (\$\w+) = \$\w+\[){slot}(\];)(?=\s*const (\$\w+) = \2;\s*return \4;)",
                rf"\g<1>{1 - slot}\3")
    if name == "Branching" and fn in {"equal_u32", "different_u32", "equal_bool", "different_bool"}:
        label = "equality flipped"
        before, after = ("===", "!==") if fn.startswith("equal") else ("!==", "===")
    elif (name, fn) in {("CompareNot", "ge_u32"), ("CompareNotUsize", "ge_usize")}:
        label, before, after = "comparison made strict", ">=", ">"
    elif (name, fn) == ("CompareNotUsize", "gt_usize"):
        label, before, after = "comparison made inclusive", ">", ">="
    else:
        return None
    return label, rf"(const (\$\w+) = \$\w+) {before} (\$\w+;)(?=\s*return \2;)", rf"\1 {after} \3"


U64_EXTEND = {"byte_to_u64", "byte_from", "word_to_u64", "word_from"}
U64_CONVERSIONS = U64_EXTEND | {"u64_to_byte", "u64_to_word", "upper_product"}
U64_CORRESPONDENCE = {"zero extended instead of operand", "narrowing width changed",
                      "upper product changed to square", "upper product shifted by 31"}


def default_edits(name, fn, text):
    edits = {}

    def targets(groups):
        return name in groups and (groups[name] is None or fn in groups[name])

    def unique(label, pattern, replacement):
        changed, count = re.subn(pattern, replacement, text)
        if count != 1 or changed == text:
            raise AssertionError(f"{name}.{fn}: expected one target for {label}, found {count}")
        edits[label] = changed

    if name == "DecimalStep":
        unique("digit offset", r"(\$\w+\()48,(?= \$\w+\))", r"\g<1>49,")
        unique("u32 guard", r"> 0xffffffff\)(?= \{\s*throw new RangeError)", "> 0xfffffffe)")

    if name == "U64Ops" and fn in U64_CONVERSIONS:
        if fn in {"byte_to_u64", "byte_from"}:
            unique("u8 guard widened", *DEFAULT_MUTATIONS["u8 guard widened"])
        elif fn in {"word_to_u64", "word_from", "upper_product"}:
            unique("u32 guard widened", r"> 0xffffffff\)(?= \{\s*throw new RangeError)", "> 0x100000000)")
        else:
            unique("u64 guard widened", *DEFAULT_MUTATIONS["u64 guard widened"])
        if fn in U64_EXTEND:
            unique("zero extended instead of operand", r"return BigInt\(\$\w+\);", "return BigInt(0);")
        else:
            # Change both arms to a complete supported helper. Only the
            # result-width correspondence should fail, not symbolic execution.
            m, other = (256, 4294967296) if fn == "u64_to_byte" else (4294967296, 256)
            unique("narrowing width changed", rf"% {m}n;(?:[^%]*?)% {m};",
                   lambda match: match[0].replace(f"% {m}", f"% {other}"))
            if fn == "upper_product":
                unique("upper product changed to square",
                       r"(= \$\w+_checkedMulU64\()(\$\w+), \$\w+\);", r"\1\2, \2);")
                unique("upper product shifted by 31", r"= 32n;", "= 31n;")
            else:
                unique("BigInt remainder returned", r"return Number\((\$\w+)\);", r"return \1;")
        return edits.items()

    if mutation := result_mutation(name, fn):
        unique(*mutation)
        return edits.items()

    if (name, fn) == ("DefaultWrapping", "wrapping_mul_u32"):
        # Require the exact two-limb expression and the same operands in both products.
        product = r"\((\$\w+) & 65535\) \* (\$\w+) \+ \(\(\1 >>> 16\) \* \2 << 16\) >>> 0;"
        unique("low product mask narrowed", product, lambda m: m[0].replace(" & 65535)", " & 65534)"))
        unique("rounded product", product, r"\1 * \2 >>> 0;")
        unique("product changed to square", product,
               r"(\1 & 65535) * \1 + ((\1 >>> 16) * \1 << 16) >>> 0;")
        return edits.items()

    for label, (pattern, replacement) in DEFAULT_MUTATIONS.items():
        if (name, fn, label) in EQUIVALENT:
            continue
        if label == "returned a constant" and not targets(CONSTANT_RESULT_CONTROLS):
            continue
        if label == "literal changed" and not targets(LITERAL_CONTROLS):
            continue
        if label == "step changed":
            if name not in {"DefaultLoops", "Closures"}:
                continue
            if fn in {"rotate", "classify"}:  # Short symbols on compact loops.
                pattern = r"(= \$\w+\(\$\w+, )1\);"
        if label == "loop bound" and not ((name == "DefaultLoops" and fn != "clamp")
                                           or (name, fn) == ("Assertions", "debug_enabled")):
            continue
        if label == "divisor changed" and name not in {"Iterators", "DefaultUnwrap"} and fn != "even":
            continue
        if name == "U8Ops" and label == "subtract made add":
            label = "u8 subtraction made addition"
        if name == "U8Ops" and fn == "mul_u8" and label == "u8 add bound widened":
            label = "u8 product bound widened"
        if (name, fn) == ("U64Ops", "wrapping_mul_u64") and label == "u64 shift modulus changed":
            label = "u64 wrapping product modulus changed"
        if (name, fn) == ("U64Ops", "mul_u64"):
            if label == "u64 sum bound widened":
                label = "u64 product bound widened"
            elif label == "multiplication made addition":
                label = "u64 product made sum"
        if name == "U64Ops" and label == "comparison flipped":
            label = "u64 relation flipped"
        if label == "u64 literal changed" and name != "U64Ops":
            continue
        edited, count = re.subn(pattern, replacement, text, count=1)
        if count and edited != text:
            edits[label] = edited
    required = set()
    if name == "GuardSlices":
        required.update({"condition negated", "comparison flipped", "returned a constant"})
        if fn == "guard_order":
            # On the failing loop test return the previous count, losing
            # just the check performed before the final length comparison.
            unique("final increment lost", r"(\$\w+) = \$\w+;(?=\s*break \$\w+;)", r"\1 = \1;")
        elif fn == "other_slice":
            # The upper bound belongs to the first slice. Redirect only
            # the captured receiver of the guarded read to that same slice.
            unique("second slice replaced by first",
                   r"(= (\$\w+)\.length;[\s\S]*?const \$\w+ = )\$\w+;"
                   r"(?=\s*const \$\w+ = \$\w+;\s*if \(\$\w+ >= \$\w+\.length\))", r"\1\2;")
    if name == "ClosureCalls" and fn in {"mapped", "flag"}:
        required.update({"condition negated", "returned a constant", "division made remainder",
                         "remainder made division"})
        if fn == "mapped":
            required.add("checked add dropped")
            unique("capture replaced by payload", r"(= \$\w+_kernel\()\$\w+, (\$\w+)\);", r"\1\2, \2);")
        else:
            unique("closure threshold made inclusive", r"(= \$\w+) > (\$\w+;)", r"\1 >= \2")
    if name == "ClosureCalls" and fn in {"bumped", "selected_bump"}:
        required.update({"checked add dropped", "returned a constant"})
        if fn == "selected_bump":
            required.add("condition negated")
    if name == "DefaultLoops":
        if fn != "clamp":
            required.add("step changed")
        if fn not in {"clamp", "pick"}:
            required.add("loop bound")
        if fn == "nested":
            required.update({"checked add dropped", "condition negated"})
        if fn == "classify":
            unique("literal changed", r"(if \(\$\w+ === )0\)", r"\g<1>3)")
    if name == "Assertions":
        # An arithmetic helper's panic precedes the assertion in assert_below.
        panic = 'throw new Error("Rust panic");'
        before, found, after = text.rpartition(panic)
        if not found:
            raise AssertionError(f"{name}.{fn}: missing assertion panic")
        edits["assertion panic dropped"] = before + "return 0;" + after
        if fn == "unreachable_code":
            unique("assertion polarity reversed", r"if \((!?)(\$\w+)\)",
                   lambda m: f"if ({'' if m[1] else '!'}{m[2]})")
            edits.pop("condition negated", None)
    if name == "OrdMethods":
        if fn == "clamp_u32":
            unique("clamp check dropped", r'if \(\$\w+\) \{\s*throw new Error\("Rust panic"\);\s*\}', "")
            unique("clamp bound swapped", r"(\$\w+_slot = )\$\w+(?=;\s*break [^;]+;\s*\}\s*const \$\w+ = \$\w+ > (\$\w+);)", r"\1\2")
        else:
            unique("chosen arms swapped", r"(\$\w+_slot = )(\$\w+)(;\s*break [^;]+;\s*\}\s*\1)(\$\w+);", r"\1\4\3\2;")
    if name == "ByteEmpty":
        unique("empty threshold changed", r"(\.length;\s*const \$\w+ = )0;", r"\g<1>1;")
        unique("empty predicate reversed", r"= (\$\w+) === (\$\w+);", r"= \1 !== \2;")
        unique("byte guard dropped", r'if \(!\((\$\w+) instanceof Uint8Array\) \|\| \1\.length > 0xffffffff\) '
                                     r'\{\s*throw new TypeError\("Expected a Rust byte slice"\);\s*\}', "")
    if name == "ByteIndex":
        unique("byte offset ignored", r"= (\$\w+)\[\$\w+\];", r"= \1[0];")
        unique("bounds check weakened", r"if \((\$\w+) >= (\$\w+)\.length\)", r"if (\1 > \2.length)")
    if name == "VecMacro":
        if fn == "list":
            unique("vector order", r"(return \[\s*)(\$\w+)(,\s*)(\$\w+)(,\s*\2\s*\];)", r"\1\4\3\2\5")
            unique("returned a constant", r"return \[[^;]+\];", "return 12345;")
        elif fn == "empty":
            unique("empty vector", r"return \[\];", "return [0];")
        else:
            unique("repeat value", r"(\.fill\(\$\w+\)\)\()\$\w+, ", r"\g<1>0, ")
    if name == "DefaultUnwrap":
        none_arm = r"(if \(!\(\$\w+ !== null\)\) \{\s*)"
        if fn == "half_or":
            unique("fallback changed", none_arm + r"return \$\w+;", r"\1return 0;")
        else:
            unique("None panic dropped", none_arm + r'throw new Error\("Rust panic"\);', r"\1return 0;")
    if name == "OptionPredicates":
        if fn == "copied":
            unique("copy made None", r"((\$\w+) = \$\w+_kernel\(\$\w+, \$\w+\);\s*const \$\w+ = )\2;", r"\1null;")
        else:
            unique("null test flipped", r"\$\w+ === null", lambda m: m[0].replace("===", "!=="))
    if name == "ConstItems":
        constants = {
            "doubled": [("DOUBLE", "2", "3")],
            "max_distance": [("u32::MAX", "0xffffffff", "0xfffffffe")],
            "bit_index": [("u32::BITS", "32", "31"), ("u32::MIN", "0", "1")],
            "byte_limit": [("u8::MAX", "255", "254"), ("u8::MIN", "0", "1")],
            "long_limit": [("u64::MAX", "18446744073709551615n", "18446744073709551614n"),
                           ("u64::MIN", "0n", "1n")],
            "bit_width": [("u8::BITS", "8", "7"), ("u64::BITS", "64", "65")],
        }
        for label, before, after in constants.get(fn, ()):
            unique(label + " changed", rf"(const \$\w+ = ){before};", rf"\g<1>{after};")
    if name == "TextMaps":
        if fn == "definitions":
            required.update({"new map made weak", "new map not stored"})
        else:
            required.update({"map insert dropped", "map key and value swapped", "map insert keeps the old value"})
            if fn == "definition_slot":
                required.update({"condition negated", "checked add dropped", "literal changed"})
    if name == "StrParse":
        required.update({"decimal limit excluded", "parse sign dropped"})
    if name == "U8Ops":
        if fn in {"add_u8", "spread_u8"}:
            required.add("u8 add bound widened")
        if fn in {"sub_u8", "spread_u8"}:
            required.add("u8 subtraction made addition")
        if fn == "mul_u8":
            required.update({"u8 product bound widened", "multiplication made addition"})
    if name == "U64Ops":
        required.add("u64 guard widened")
        if fn == "wrapping_mul_u64":
            required.add("u64 wrapping product modulus changed")
            unique("u64 wrapping product uses left twice", r"= (\$\w+) \* \$\w+ % 18446744073709551616n;",
                   r"= \1 * \1 % 18446744073709551616n;")
        if fn == "xor_u64":
            unique("u64 xor uses left twice", r"= (\$\w+) \^ \$\w+;", r"= \1 ^ \1;")
            unique("u64 xor changed to or", r"= (\$\w+) \^ (\$\w+);", r"= \1 | \2;")
        if fn == "mul_u64":
            required.update({"u64 product made sum", "u64 product bound widened"})
        if fn.startswith(("shl_", "shr_")):
            required.update({"u64 shift bound widened", "u64 shift bound narrowed",
                             "u64 shift count masked before guard", "u64 shift direction changed"})
        if fn.startswith("shl_"):
            required.add("u64 shift modulus changed")
        if "literal" in fn:
            required.add("u64 literal changed")
    if name == "IntegerToString":
        required.update({"decimal conversion dropped", "decimal text prefixed"})
    if name == "FormatMacro":
        required.update({"format separator changed", "format argument dropped"})
    if name == "Iterators":
        required.update({"literal changed", "condition negated", "remainder made division", "divisor changed"})
        if fn in {"classify", "halves"}:
            required.add("division made remainder")
        if fn == "halves":
            required.add("returned a constant")
    if missing := required - edits.keys():
        raise AssertionError(f"{name}.{fn}: missing mutation targets {sorted(missing)}")
    # A required edit (e.g. empty threshold) can coincide with a general
    # literal change. Keep the specific name and run the proof just once.
    distinct = {changed: label for label, changed in edits.items()}
    return [(label, change) for change, label in distinct.items()]


# These fixtures require the original target header as well as the exact
# LLBC and Lean text. RunAeneasScalar checks the platform width itself.
BYTE_SOURCES = {"tools/aeneas_literal_bytes.rs", "tools/byte_empty.rs", "tools/byte_index.rs"}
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
        raise AssertionError(f"{cmd[0]} failed (exit {result.returncode})\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def stage_driver(root, stage):
    """Share only this run's generator code across the fixture workers."""
    module = stage / "ValidateAeneasJsMain.olean"
    result = run(["lean", "-DwarningAsError=true", f"--root={root / 'proof'}", "-o", module,
                  root / "proof/ValidateAeneasJsMain.lean"])
    if result.stdout or result.stderr:
        raise AssertionError(f"unexpected certificate generator output: {result.stdout}{result.stderr}")
    if not module.is_file():
        raise AssertionError(f"missing compiled certificate generator: {module}")


def invoke_driver(root, env, out, fn, js, extra=()):
    """Run the certificate generator on a fresh path and retain both streams."""
    certificate = js.with_name(f"G{fn}.lean")
    if certificate.exists():
        raise AssertionError(f"certificate already exists: {certificate}")
    modules = [js.name, js, js.name]
    for spec, file in extra:
        modules += [spec, file, file.name]
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunValidateAeneasJs.lean",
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


def reject_duplicate_formal(root, env, out, fn, js, text, *, probe=None):
    """Keep the original malformed helper as a parser control, outside the kernel inventory."""
    bad, count = re.subn(r"(function \$\w+_checkedAddU32\()(\$\w+), \$\w+\)", r"\1\2, \2)", text)
    if count != 1 or bad == text:
        raise AssertionError(f"{fn}: expected one checked-add helper declaration")
    reject = probe.malformed if probe else reject_malformed
    reject(root, env, out, fn, js, bad, "duplicate formal")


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


def kernel(env, out, certificate, *, module=None, memory_mb=8192):
    if memory_mb not in (4096, 8192):
        raise ValueError("invalid kernel memory budget")
    if module is not None and os.path.lexists(module):
        raise AssertionError(f"certificate module already exists: {module}")
    output = ["-o", module] if module is not None else []
    result = run(["lean", "-j1", f"-M{memory_mb}", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                  *output, certificate], env, check=False)
    if (result.returncode == 0 and module is not None
            and (module.is_symlink() or not module.is_file() or not module.stat().st_size)):
        raise AssertionError(f"missing fresh certificate module: {module}")
    return result


def require_kernel_refusal(checked, certificate, label, *, guard=None, require_guard=False, move=None, field=None,
                           translation=None, sort=None):
    diagnostic = require_rejection(checked, label)
    # Require the exact symbolic execution, translation or byte guard proof.
    # A parser, import or exact-byte error is not a refuted translation.
    # Lean counts LF-delimited source lines and reports both ordinary and
    # named errors. An unrelated error(lean.unknownIdentifier) invalidates
    # the proof even if a genuine kernel mismatch follows it.
    lines = certificate.read_bytes().decode("utf-8").replace("\r\n", "\n").split("\n")
    failures = list(re.finditer(r"^(.+?\.lean):(\d+):(\d+): error:", diagnostic, re.M))
    if not failures or len(re.findall(r"error(?:\([^\n)]*\))?:", diagnostic)) != len(failures):
        raise AssertionError(f"{label}: unexpected certificate errors\n{diagnostic}")
    guard_refused = False
    for i, failure in enumerate(failures):
        number = int(failure[2])
        end = failures[i + 1].start() if i + 1 < len(failures) else len(diagnostic)
        if Path(failure[1]).resolve() != certificate.resolve() or not 3 <= number <= len(lines):
            raise AssertionError(f"{label}: unexpected proof failure site\n{diagnostic}")
        line = lines[number - 1]
        if int(failure[3]) != len(line) - len(line.lstrip()):
            raise AssertionError(f"{label}: unexpected proof failure column\n{diagnostic}")
        tactic = line.strip()
        theorem = lines[number - 3]
        message = diagnostic[failure.end():end]
        if translation and (len(failures) != 1 or not theorem.startswith(f"theorem e0_{translation}_checks :")):
            raise AssertionError(f"{label}: expected only the named correspondence check to fail\n{diagnostic}")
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
        export = re.escape(certificate.stem.removeprefix("G"))
        claim = re.fullmatch(rf"theorem e0_{export}_(computes|checks) :.*", theorem)
        mismatch = KERNEL_REJECTION.match(message)
        if (tactic != "decide_closed_kernel" or not claim or not mismatch
                or (claim[1] == "computes") != mismatch[1].startswith("Option.map")):
            raise AssertionError(f"{label}: expected a kernel refutation of the translation\n{diagnostic}")
        if claim[1] == "computes" and not re.match(
                rf'\s+1000\s+(?:program|iprog)\s+"[^"\n]+"\s+"{export}"\s+\[', message[mismatch.end():]):
            raise AssertionError(f"{label}: symbolic execution of a different export\n{diagnostic}")
    if require_guard and not guard_refused:
        raise AssertionError(f"{label}: guard disagreement was not proved")


def export_trees(root, env, requests):
    """Every selected fixture export must succeed."""
    entries = run_export_batch(run, env, requests)
    for request, entry in zip(requests, entries, strict=True):
        if entry["exit_code"]:
            raise AssertionError(f"{request[1]} export failed: {entry!r}")


def prepare(root, bundle, rust_env, driver_dir, out, name, source, crate, namespace,
            exports, flags=(), start_from=None, preflight=False):
    """Compile `source` with Charon and Aeneas and export each listed function's tree.
    With `start_from`, Charon translates only that function and what it calls.
    Returns the LLBC and the Lean environment that sees the artifacts."""
    out.mkdir(parents=True, exist_ok=True)
    llbc = out / f"{name}.llbc"
    start = [f"--start-from=crate::{start_from}"] if start_from else []
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", *start,
         f"--dest-file={llbc}", "--", f"--crate-name={crate}", "--crate-type=lib", "--edition=2024",
         "-C", "overflow-checks=on", root / source], rust_env)
    return prepare_llbc(root, bundle, rust_env, driver_dir, llbc, source, namespace, exports, flags, preflight=preflight)


def prepare_llbc(root, bundle, rust_env, driver_dir, llbc, source, namespace, exports, flags=(), *, preflight=False):
    """Translate one extracted module. Nested functions keep their Lean module path."""
    out, name = llbc.parent, llbc.stem
    env = dict(os.environ, LEAN_PATH=f"{driver_dir}:{out}:{os.environ.get('LEAN_PATH', '')}")
    # Aeneas adds the registry package's Rust submodule path below this namespace.
    base_namespace = namespace if source is not None else namespace.partition(".")[0]
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", out, "-namespace", base_namespace], rust_env)
    generated = out / f"{name}.lean"
    if source is not None:
        generated.write_text(bind_mut_string(bind_sort(bind_parse(bind_text_maps(bind_format(bind_decimal(generated.read_text())))))))
    normalize = (name == "ClosureCalls" and len(exports) == 1
                 and exports[0] in {"selected_bump", "mapped", "flag"})
    if normalize:
        # Keep the original writeback or Option.map and its FnOnce instance.
        # The exporter checks the equation and the artifact must use it.
        proof = (root / "tools/fixtures" / f"{exports[0]}.lean.in").read_text()
        with generated.open("a") as model:
            model.write("\n" + proof)
    run(["lean", "-DwarningAsError=true", f"--root={out}", "-o", out / f"{name}.olean", out / f"{name}.lean"], env)
    # CompareNot and CompareNotU8 share this source without widening to usize.
    target_required = name in {"CompareNotUsize", "GuardSlices"}
    needs_target = target_required or source in TARGET64_SOURCES
    target_flags, bindings = target64(out, name, llbc) if needs_target else ([], {})
    # For direct LLBC emission retain expected hashes before running the Aeneas exporter.
    expected_target = (json.loads((out / "target.json").read_text())
                       if needs_target and name in PER_EXPORT_AENEAS else None)
    requests, artifacts = [], []
    for fn in exports:
        move = (source, fn) in TEXT_MOVES
        bound = target_required or source in BYTE_SOURCES or move or (source, fn) in RECORDS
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
        if normalize:
            modes.append("--normalized-root")
        requests.append([name, f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls", *modes])
        artifacts.append((fn, move, bound, unit, artifact))
    if requests:
        export_trees(root, env, requests)
    for fn, move, bound, unit, artifact in artifacts:
        if expected_target is not None and json.loads(unit.read_bytes()).get("source_target") != expected_target:
            raise AssertionError(f"{name}.{fn}: exported source target does not match the LLBC and Lean inputs")
        if not preflight:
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


def generate_reflected(root, env, folder, requests):
    """Share one generator process. Its output is still untrusted."""
    targets = [Path(row[2]) for row in requests]
    if not targets or len({p.resolve() for p in targets}) != len(targets):
        raise AssertionError("empty or duplicate fixture certificate requests")
    for target in targets:
        if os.path.lexists(target):
            raise AssertionError(f"certificate already exists: {target}")
    manifest = folder / "requests.json"
    manifest.write_text(json.dumps(requests))
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunValidateAeneasJs.lean",
                  "--batch", manifest], env, check=False)
    expected = "".join(f"Aeneas exports certified: 1 ({row[1][1:]}); not certified: 0.\n" for row in requests)
    if (result.returncode or result.stderr or result.stdout != expected
            or any(p.is_symlink() or not p.is_file() for p in targets)):
        raise AssertionError(f"fixture certificate generation failed (exit {result.returncode})\n"
                             f"{result.stdout}{result.stderr}")


# Bound one Lean process to the largest measured edit batch. Large loop
# functions have up to ten controls and can take minutes to check together.
MAX_MUTATIONS_PER_KERNEL = 5


def check_mutation_batch(env, paths):
    """Share imports only. Keep each kernel diagnostic tied to its input."""
    if not 2 <= len(paths) <= MAX_MUTATIONS_PER_KERNEL or len(set(paths)) != len(paths):
        raise AssertionError("expected a bounded batch of distinct mutation certificates")
    header = paths[0].read_text().partition("\n\n")[0]
    if (not header or not all(re.fullmatch(r"import [\w.]+", line) for line in header.splitlines())
            or any(not path.read_text().startswith(header + "\n\n") for path in paths)):
        raise AssertionError("unexpected mutation certificate imports")
    with tempfile.TemporaryDirectory(dir=paths[0].parent.parent) as scratch:
        folder = Path(scratch)
        (folder / "proofs.json").write_text(json.dumps([str(path) for path in paths]))
        wrapper = folder / "CheckMutations.lean"
        body = Path(__file__).with_name("CheckAeneasMutations.lean.in").read_text()
        wrapper.write_text(header + "\n\n" + body)
        result = kernel(env, folder, wrapper)

    output = result.stdout
    if result.returncode != 1 or result.stderr:
        raise AssertionError(f"mutation batch failed (exit {result.returncode})\n{output}{result.stderr}")
    results = []
    for i, path in enumerate(paths):
        start, end = f"VETCH_BEGIN_{i}\n", f"VETCH_END_{i}\n"
        text, found, output = output.partition(end)
        if (not found or not text.startswith(start)
                or re.search(r"^VETCH_(?:BEGIN|END)_", text[len(start):], re.M)):
            raise AssertionError(f"missing or reordered kernel diagnostics for {path}\n{result.stdout}")
        results.append(subprocess.CompletedProcess(result.args, result.returncode, text[len(start):], result.stderr))
    if output:
        raise AssertionError(f"unexpected mutation batch output\n{output}")
    return results


def mutation_obligations(path):
    """Only the reflected JS literal and its character list may change."""
    before, start, rest = path.read_bytes().partition(b"\ndef javascript0 : String := ")
    _, end, after = rest.partition(b"\n\ntheorem characters_match0 : ")
    if not start or not end:
        raise AssertionError(f"{path}: missing reflected byte binding")
    # checked_fixture independently checks both declarations and their
    # binding to the browser file with reflected_binding and the kernel.
    return before, after


class FixtureProofs:
    """One ordered batch per fixture, with a private module directory per edit."""

    def __init__(self):
        self.jobs = []

    def positive(self, root, env, out, label, fn, js, **claims):
        check = partial(certify, root, env, out, label, fn, js, **claims)
        self.jobs.append((out, fn, js, None, env, check))

    def mutation(self, root, env, out, label, fn, js, text, mutated, **claims):
        if text != js.read_text() or mutated == text:
            raise AssertionError(f"{fn}: stale or unchanged mutation {label}")
        check = partial(refuted, root, env, out, label, fn, js, text, mutated, **claims)
        self.jobs.append((out, fn, js, mutated, env, check))

    def verify(self, root, driver_dir, folder, *, batch_mutations=False):
        # The generator reads explicit artifact and module paths. Each kernel
        # still uses its own source environment, including per-export LLBC.
        env = dict(os.environ, LEAN_PATH=f"{driver_dir}:{os.environ.get('LEAN_PATH', '')}")
        with tempfile.TemporaryDirectory(dir=folder) as scratch:
            requests, tasks = [], []
            for index, (out, fn, js, edit, source_env, check) in enumerate(self.jobs):
                if edit is not None:
                    js = Path(scratch) / str(index) / js.name
                    js.parent.mkdir()
                    js.write_text(edit)
                proof = js.with_name(f"G{fn}.lean")
                tasks.append(((out, fn, source_env, edit is not None), proof, check))
                requests.append(["--reflected-kernel", f"G{fn}", str(proof),
                                 f"{fn}Artifact", str(out / f"{fn}Artifact.lean"), str(out / f"{fn}.json"),
                                 str(out / f"{fn}.manifest.json"), js.name, js.name, str(js), js.name])
            generate_reflected(root, env, Path(scratch), requests)
            reference = None
            for (out, fn, source_env, edited), group in groupby(tasks, key=lambda task: task[0]):
                jobs = list(group)
                if batch_mutations and edited:
                    for _, proof, _ in jobs:
                        if reference != (out, fn, source_env, mutation_obligations(proof)):
                            raise AssertionError(
                                f"{fn}: mutation changed the verified certificate outside its JS literals")
                size = MAX_MUTATIONS_PER_KERNEL if batch_mutations and edited else 1
                for offset in range(0, len(jobs), size):
                    batch = jobs[offset:offset + size]
                    if len(batch) == 1:
                        _, proof, check = batch[0]
                        check(prepared=proof)
                        if batch_mutations and not edited:
                            reference = (out, fn, source_env, mutation_obligations(proof))
                        continue
                    failures = check_mutation_batch(source_env, [proof for _, proof, _ in batch])
                    for (_, proof, check), result in zip(batch, failures, strict=True):
                        check(prepared=proof, batch_failure=result)


def checked_fixture(env, fn, js, certificate, *, reflected, module=None, batch_failure=None):
    if reflected and (certificate != js.with_name(f"G{fn}.lean") or certificate.is_symlink()
                      or not reflected_binding(certificate.read_text(), f"G{fn}", js.name, js.name,
                                               artifact=f"{fn}Artifact")):
        raise AssertionError(f"{fn}: missing reflected byte binding")
    if batch_failure is None:
        checked = kernel(env, certificate.parent, certificate, module=module)
    elif reflected and module is None and batch_failure.returncode == 1:
        checked = batch_failure
    else:
        raise AssertionError(f"{fn}: unexpected batched kernel result")
    if reflected and not parser_checked(checked, f"G{fn}"):
        raise AssertionError(f"{fn}: missing parser proof\n{checked.stdout}{checked.stderr}")
    return checked


def certify(root, env, out, label, fn, js, extra=(), *, literal=False, move=False, field=False, shared=False,
            require_claims=False, byte_index=False, prepared=None):
    certificate = prepared if prepared is not None else driver(root, env, out, fn, js, extra)
    checked = checked_fixture(env, fn, js, certificate, reflected=prepared is not None,
                              module=out / "Gread_byte.olean" if byte_index else None)
    if checked.returncode != 0:
        raise AssertionError(f"{label} certificate failed (exit {checked.returncode})\n"
                             f"{checked.stdout}{checked.stderr}")
    claims = ["agrees"]
    if move or field or require_claims:
        claims.append("rejects")
    if shared:
        claims.append("shared")
    if checked.stderr or "sorryAx" in checked.stdout or any(
            f"'G{fn}.e0_{fn}_{claim}' depends on axioms:" not in checked.stdout for claim in claims):
        raise AssertionError(f"{label}: incomplete source-bound boundary proof")
    if literal and f"'G{fn}.e0_{fn}_short' depends on axioms:" not in checked.stdout:
        raise AssertionError(f"{label}: short-slice proof missing")
    if byte_index:
        # Import only the freshly checked positive certificate for this module.
        proof = root / "proof/AeneasDefaultIndex.lean"
        local = dict(env, LEAN_PATH=f"{out}:{env.get('LEAN_PATH', '')}")
        bounds = kernel(local, proof.parent, proof)
        if (bounds.returncode != 0 or bounds.stderr or "sorryAx" in bounds.stdout or any(
                f"'{claim}' depends on axioms:" not in bounds.stdout
                for claim in ("AeneasJsCoreCheck.export_bad_offset", "Gread_byte.index_bounds"))):
            raise AssertionError(f"{label}: default byte bounds proof failed (exit {bounds.returncode})\n"
                                 f"{bounds.stdout}{bounds.stderr}")
    print(f"{label}: certified", flush=True)


def copy_imports(edited, extra):
    imports = []
    for spec, runtime in extra:
        copy = edited.with_name(runtime.name)
        copy.write_bytes(runtime.read_bytes())
        imports.append((spec, copy))
    return imports


def refuted(root, env, out, label, fn, js, text, mutated, extra=(), *, literal=False, move=False, field=False,
            require_translation=False, prepared=None, sort=False, batch_failure=None):
    """The kernel must refute the certificate of the edited module."""
    if mutated == text:
        raise AssertionError(f"{fn} mutation {label} left the bytes unchanged")

    def check(edited, certificate):
        checked = checked_fixture(env, fn, edited, certificate, reflected=prepared is not None,
                                  batch_failure=batch_failure)
        require_kernel_refusal(checked, certificate, f"{fn} mutation {label}",
                               guard=fn if literal else None, require_guard=label in BYTE_MUTATIONS,
                               translation=fn if require_translation else None,
                               move=fn if move else None, field=fn if field else None, sort=fn if sort else None)

    if prepared is not None:
        edited = prepared.with_name(js.name)
        if edited.parent == js.parent or edited.is_symlink() or edited.read_bytes() != mutated.encode():
            raise AssertionError(f"{fn} mutation {label}: wrong edited bytes")
        check(edited, prepared)
    else:
        # Imported modules use the direct driver with private runtime copies.
        with tempfile.TemporaryDirectory(dir=out) as scratch:
            edited = Path(scratch) / js.name
            edited.write_text(mutated)
            check(edited, driver(root, env, out, fn, edited, copy_imports(edited, extra)))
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


# Each pattern must select one active operation in the combined public module.
# The last flag requires translation failure for operations the checker models.
# BigInt OR is outside the fragment and can also fail symbolic execution.
PTRHASH_EDITS = {
    "fast_reduct32": {
        "reduction shift changed": (r"(const \$\w+ = )32n;", r"\g<1>31n;", True),
        "reduction product made sum": (r"(const \$\w+_result = \$\w+_left) \* (\$\w+_right);",
                                       r"\1 + \2;", True),
        "reduction product changed to square": (
            r"(= \$\w+_checkedMulU64\()(\$\w+), \$\w+\);", r"\1\2, \2);", True),
    },
    "hash_pilot": {
        "pilot constant changed": (r"(const \$\w+ = )5871781006564002453n;",
                                   r"\g<1>5871781006564002454n;", True),
        "pilot xor changed to or": (r"= (\$\w+) \^ (\$\w+);", r"= \1 | \2;", False),
        "pilot xor uses left twice": (r"= (\$\w+) \^ \$\w+;", r"= \1 ^ \1;", True),
        "pilot product changed to square": (r"= (\$\w+) \* \$\w+ % 18446744073709551616n;",
                                            r"= \1 * \1 % 18446744073709551616n;", True),
    },
}


def mask_edits(fn, text):
    """Follow the enabled debug assertion, ignoring its unchecked twin.

    Compact shared output inlines an arm. Ordinary shared output tail-calls
    a block, sometimes another conditional. Restrict each lookup to the
    chosen function or arm and keep offsets into the original module.
    """
    ident = r"\$\w+"

    def one(pattern, scope=(0, len(text))):
        matches = list(re.compile(pattern, re.M | re.S).finditer(text, *scope))
        if len(matches) != 1:
            raise AssertionError(f"{fn}: expected exactly one target for {pattern}")
        return matches[0]

    def body(name):
        return one(rf"^function {re.escape(name)}\([^()\n]*\) \{{\n((?:[ \t][^\n]*\n)*)^\}}$").span(1)

    def kernel(name):
        entry = one(rf"^export \{{ ({ident}) as {re.escape(name)} \}};$")[1]
        return one(rf"return ({ident}_kernel)\(", body(entry))[1]

    def arm(scope, condition, side="yes"):
        # Oxc indents nested braces. A sibling arm cannot supply a missing literal.
        branch = one(rf"^(?P<i>[ \t]+)if \({re.escape(condition)}\) \{{\n"
                     r"(?P<yes>.*?)^(?P=i)\} else \{\n(?P<no>.*?)^(?P=i)\}$", scope)
        span = branch.span(side)
        tail = re.compile(rf"\s*return ({ident}_block)\([^()]*\);\s*").fullmatch(text, *span)
        if tail is None:
            return span
        one(rf"return {re.escape(tail[1])}\(")
        return body(tail[1])

    def compare(literal, op, scope, suffix=""):
        return one(rf"const ({ident}) = (?P<value>{literal});\s*"
                   rf"const (?P<test>{ident}) = {ident} {op} \1;{suffix}", scope)

    def checked(name):
        root = body(kernel(name))
        flag = one(rf"const ({ident}) = true;\s*const ({ident}) = \1;", root)
        active = arm(root, flag[2])
        message = re.escape(f'"{name}() overflow in shl."')
        limit = compare("64n", "<" if name == "nth_bit" else "<=", active,
                        rf"\s*const {ident} = {message};")
        return limit, arm(active, limit["test"])

    def edit(label, match, value):
        start, end = match.span("value")
        return label, text[:start] + value + text[end:]

    limit, active = checked(fn)
    if fn == "lower_n_halfway":
        zero = compare("0n", "===", active)
        # Its second edit targets the actual callee of the nonzero case.
        one(rf"= {re.escape(kernel('nth_bit'))}\(", arm(active, zero["test"], "no"))
        bit_limit, _ = checked("nth_bit")
        yield edit("zero case moved", zero, "1n")
        yield edit("callee rejects bits 62 and 63", bit_limit, "62n")
    elif fn == "lower_n_mask":
        full = compare("64n", "===", active)
        branch = arm(active, full["test"])
        ones = one(rf"const ({ident}) = (?P<value>18446744073709551615n);", branch)
        one(rf"const ({ident}) = {re.escape(ones[1])};\s*return \1;", branch)
        yield edit("mask limit moved", full, "63n")
        yield edit("all bits changed", ones, "18446744073709551614n")
    elif fn == "nth_bit":
        bit = one(rf"const ({ident}) = (?P<value>1n);\s*const (?P<result>{ident}) = "
                  rf"{ident}_checkedShlU64\(\1, {ident}\);\s*return (?P=result);", active)
        yield edit("last bit rejected", limit, "63n")
        yield edit("bit moved", bit, "2n")


def nom_edit(fn, text):
    """Follow the named export to its kernel. Three separate predicates start at ASCII 48."""
    def unique(pattern):
        matches = re.findall(pattern, text, re.M)
        if len(matches) != 1:
            raise AssertionError(f"{fn}: expected exactly one nom target")
        return matches[0]

    def kernel(name):
        entry = unique(rf"^export \{{ (\$\w+_entry) as {name} \}};$")
        return unique(rf"^function {re.escape(entry)}\([^)]*\) \{{[^}}]*?return (\$\w+_kernel)\(")

    prefix = rf"(^function {re.escape(kernel(fn))}\([^)]*\) \{{\s+const \$\w+ = \$\w+;\s+const \$\w+ = )"
    if fn == "is_alphanumeric":
        # The first arm must still accept 'A' independently of the numeric arm.
        old, new = kernel("is_alphabetic"), kernel("is_digit")
        label = "letter call changed to digit"
    else:
        bound = {"is_alphabetic": 65, "is_digit": 48, "is_hex_digit": 48,
                 "is_oct_digit": 48, "is_space": 32, "is_newline": 10}[fn]
        old, new = str(bound), str(bound + 1)
        label = f"ASCII {bound} moved"
    edited, count = re.subn(prefix + re.escape(old) + r"(?=;|\()", lambda m: m[1] + new, text, flags=re.M)
    if count != 1 or edited == text:
        raise AssertionError(f"{fn}: expected exactly one nom target for {label}")
    return label, edited


def registry_edits(fn, text):
    """Target the selected registry function in the complete module."""
    if fn in crate_parity.NOM_PREDICATES:
        yield nom_edit(fn, text)
        return
    if fn in PTRHASH_EDITS:
        for label, (pattern, replacement, _) in PTRHASH_EDITS[fn].items():
            edited, count = re.subn(pattern, replacement, text)
            if count != 1 or edited == text:
                raise AssertionError(f"{fn}: expected exactly one target for {label}")
            yield label, edited
        return

    yield from mask_edits(fn, text)


def malformed_default(name, fn, text):
    """Keep syntax controls separate from kernel refutations of valid JavaScript."""
    if name in {"ByteEmpty", "ByteIndex"}:
        bad, count = re.subn(r"(function \$\w+\()(\$\w+)(?=[^)]*\) \{\s*if \(!\(\2 instanceof Uint8Array\))",
                             r"\1\2, \2", text)
        if count != 1:
            raise AssertionError(f"{fn}: expected one byte guard formal")
        return bad, "duplicate byte guard formal"
    if name == "Iterators":
        # parity_code uses only remainder. Duplicate a declaration already in
        # this module instead of assuming both division and remainder exist.
        helpers = re.findall(r"function (\$\w+_checkedRemU32)\(", text)
        if len(helpers) != 1:
            raise AssertionError(f"{fn}: expected one remainder helper")
        bad, count = re.subn(r"function \$\w+_checkU32\(", f"function {helpers[0]}(", text)
        if count != 1:
            raise AssertionError(f"{fn}: expected one argument guard helper")
        return bad, "duplicate helper"


DIRECT_DRIVERS = {group: driver for driver in (certify_signed, certify_signed_arithmetic,
                                               certify_collection_text, certify_collection_pop)
                  for group in driver.GROUPS}


def _replay_registry(root, bundle, rust_env, folder, emitter, *, preflight):
    """Check both trie bounds on the exact native parity inputs, once per replay."""
    crate_parity.verify(root, bundle, rust_env, folder, emitter=emitter)
    if preflight:
        # Diagnostic preflight checks the native observations only.
        return
    chars = folder / "char-predicates"
    with TIMINGS.stage("unicode-ident trie bounds"):
        check_bounds(root, chars / "unicode_ident.llbc", chars / "unicode_ident-wasm.llbc", rust_env)


def registry_batch(root, bundle, rust_env, emitter, driver_dir, *, preflight=False):
    """One private Cargo replay per run, including when two workers request it."""
    folder = Path(driver_dir) / "registry"
    lock = Lock()
    result = None

    def replay():
        nonlocal result
        with lock:
            if result is None:
                try:
                    folder.mkdir()
                    _replay_registry(root, bundle, rust_env, folder, emitter, preflight=preflight)
                except Exception as exc:
                    result = exc
                else:
                    result = folder
            if isinstance(result, Exception):
                raise RuntimeError(f"registry parity failed: {result}") from result
            return result
    return replay


def certify_registry(root, bundle, out_root, emitter, rust_env, driver_dir, fixture, *, probe=None,
                     registry=None):
    """Certify the same LLBC and exact JS that just agreed with native Cargo dependencies."""
    name, source, package, namespace, exports = fixture
    out = out_root / name
    out.mkdir(parents=True)
    if registry is None:
        _replay_registry(root, bundle, rust_env, out, emitter, preflight=probe is not None)
    else:
        # Keep the native comparison inputs immutable. Each kernel checks an
        # exact private copy, including when one fixture selects a single root.
        folder = registry()
        targets = [package, f"{package}-wasm"] if fixture == certify_vsimd.FIXTURE else [package]
        for target in targets:
            for suffix in (".llbc", ".mjs", ".d.mts"):
                file = f"{target}{suffix}"
                copyfile(folder / file, out / file)
    # Aeneas uses the filename as a Lean module identifier. Only rename the input.
    llbc = (out / f"{package}.llbc").rename(out / f"{name}.llbc")
    if name == certify_oxc_hints.FIXTURE[0]:
        return certify_oxc_hints.check(root, bundle, out, run, kernel, exports, preflight=probe is not None)
    if fixture == certify_displace.FIXTURE:
        return certify_displace.check(root, bundle, out, run, kernel, preflight=probe is not None)
    if fixture == certify_vsimd.FIXTURE:
        return certify_vsimd.check(root, bundle, out, run, kernel, preflight=probe is not None)
    options = {"preflight": True} if probe else {}
    _, env = prepare_llbc(root, bundle, rust_env, driver_dir, llbc, source, namespace, exports, **options)
    checks = probe if probe is not None else FixtureProofs()
    positive, mutation = checks.positive, checks.mutation
    js = out / f"{package}.mjs"
    text = js.read_text()
    certified, refused = [], []
    for fn in exports:
        positive(root, env, out, f"{name}.{fn} (registry)", fn, js, require_claims=True)
        certified.append(fn)
        edits = list(registry_edits(fn, text))
        if not edits:
            raise AssertionError(f"{name}.{fn}: no active registry mutations")
        for label, mutated in edits:
            mutation(root, env, out, label, fn, js, text, mutated,
                     require_translation=(fn in crate_parity.NOM_PREDICATES or
                                          (fn in PTRHASH_EDITS and PTRHASH_EDITS[fn][label][2])))
            refused.append([fn, label])
    if probe is None:
        checks.verify(root, driver_dir, out_root / name)
    return {"fixture": name, "exports": certified, "mutations": refused}


def certify_fixture(root, bundle, out_root, emitter, default_emitter, rust_env, driver_dir, fixture, *,
                    probe=None, registry=None):
    name, source, crate, namespace, exports, *flags = fixture
    if name in DIRECT_DRIVERS:
        return DIRECT_DRIVERS[name].check(root, bundle, out_root / name, default_emitter, rust_env, fixture,
                                          run, kernel, preflight=probe is not None)
    if source is None:
        return certify_registry(root, bundle, out_root, default_emitter, rust_env, driver_dir, fixture,
                                probe=probe, registry=registry)

    checks = probe if probe is not None else FixtureProofs()
    positive, mutation = checks.positive, checks.mutation
    malformed_check = probe.malformed if probe else reject_malformed

    def prepare_exports(out, names, *, start_from=None):
        return prepare(root, bundle, rust_env, driver_dir, out, name, source, crate, namespace,
                       names, *flags, start_from=start_from, preflight=probe is not None)

    certified, refused = [], []
    if name not in DEFAULT_EMITTER:
        out = out_root / name
        _, env = prepare_exports(out, exports)
        for fn in exports:
            table = (source, fn) in PRIVATE_TABLES
            literal = source in BYTE_SOURCES and not table
            move = (source, fn) in TEXT_MOVES
            field = (source, fn) in RECORDS or (source, fn) in PROJECTIONS
            store = (source, fn) in STORES
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", out / f"{fn}.json", out / f"{fn}.manifest.json", js,
                 *(["--text-values"] if move else []), *(["--live-record-updates" if store else "--live-products"] if field else [])])
            positive(root, env, out, f"{name}.{fn}", fn, js, literal=literal, move=move,
                    field=field, shared=(source, fn) in SHARED_RECORDS)
            certified.append(fn)
            text = js.read_text()
            if "checkedAddU32(" in text:
                reject_duplicate_formal(root, env, out, fn, js, text, probe=probe)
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
                if probe:
                    probe.equivalent(fn, js, equivalent_dispatch_edit(text))
                else:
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
                mutation(root, env, out, label, fn, js, text, mutated, literal=literal, move=move, field=field)
                refused.append([fn, label])
    else:
        if name not in PER_EXPORT_AENEAS:
            _, env = prepare_exports(out_root / name, exports)
        for fn in exports:
            out = out_root / name
            if name in PER_EXPORT_AENEAS:
                out = out / fn
                llbc, env = prepare_exports(out, [fn], start_from=fn)
            else:
                # The export and what it calls, as compile_crate.sh would compile a crate holding only those.
                llbc = out / f"{fn}.llbc"
                run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
                     f"--start-from=crate::{fn}", f"--dest-file={llbc}", "--", f"--crate-name={crate}",
                     "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / source], rust_env)
            bindings = out / f"{fn}.bindings.json"
            bindings.write_text(json.dumps({"exports": {fn: fn}, "imports": {}}))
            js = out / f"{fn}.mjs"
            run([default_emitter, llbc, js, bindings])
            positive(root, env, out, f"{name}.{fn} (shared LLBC)", fn, js,
                    require_claims=(source in BYTE_SOURCES or name in {"CompareNotUsize", "GuardSlices", "DefaultWrapping"}
                                    or (name == "U64Ops" and fn in U64_CONVERSIONS |
                                        {"mul_u64", "wrapping_mul_u64", "xor_u64"})),
                    byte_index=(name, fn) == ("ByteIndex", "read_byte"))
            certified.append(fn)
            text = js.read_text()
            if malformed := malformed_default(name, fn, text):
                malformed_check(root, env, out, fn, js, *malformed)
            if name == "DecimalStep":
                run(["lean", "-DwarningAsError=true", root / "proof/DecimalStepSpec.lean"], env)
            edits = list(default_edits(name, fn, text))
            if (source, fn) in SORTS and "sort reversed" not in dict(edits):
                raise AssertionError(f"{name}.{fn}: missing mutation target for sort reversed")
            if not edits:
                raise AssertionError(f"{name}.{fn}: no active default-emitter mutations")
            for label, mutated in edits:
                # These replacements are supported operations. They must fail at correspondence.
                mutation(root, env, out, label, fn, js, text, mutated,
                         sort=(source, fn) in SORTS, require_translation=label in U64_CORRESPONDENCE | {
                             "final increment lost", "second slice replaced by first",
                             "capture replaced by payload", "closure threshold made inclusive",
                             "product changed to square", "u64 product made sum",
                             "u64 wrapping product uses left twice", "u64 xor uses left twice",
                         })
                refused.append([fn, label])
    if probe is None:
        checks.verify(root, driver_dir, out_root / name,
                      batch_mutations=name in {"Loops", "Fields", "Paths", "Stores"})
    return {"fixture": name, "exports": certified, "mutations": refused}


def preflight_imports(fixtures):
    """Select the same optional checker modules for Lake and the generated Lean program."""
    targets = {(source, fn) for _, source, _, _, exports, *_ in fixtures for fn in exports}
    modules = []
    if targets & SORTS.keys():
        modules.append("JsCoreSort")
    if any(source == "tools/mut_string.rs" for source, _ in targets):
        modules.append("AeneasJsCoreCells")
    if targets & RECORDS:
        modules.extend(("JsCoreRecordReturn", "JsCoreFlagged", "JsCoreRecordEntry", "JsCoreRecordChoice"))
    if targets & TEXT_MOVES:
        modules.append("JsCoreText")
    if any(source in TEXT_MAP_SOURCES for source, _ in targets):
        modules.append("AeneasJsCoreMaps")
    return tuple(modules)


def selected_fixtures(selectors):
    """Resolve whole fixtures and individual exports in the full gate's order."""
    only = set(selectors or ())
    known = {f[0] for f in GROUPS}
    known.update(f"{f[0]}.{fn}" for f in GROUPS for fn in f[4])
    if unknown := only - known:
        raise SystemExit(f"unknown fixtures or exports: {', '.join(s or '<empty>' for s in sorted(unknown))}")

    selected = []
    for default in (False, True):
        for fixture in GROUPS:
            name = fixture[0]
            if (name in DEFAULT_GROUPS) != default:
                continue
            if not only or name in only:
                selected.append(fixture)
            elif exports := [fn for fn in fixture[4] if f"{name}.{fn}" in only]:
                selected.append((*fixture[:4], exports, *fixture[5:]))
    names = [f[0] for f in selected]
    if not names or len(names) != len(set(names)):
        raise AssertionError("fixture names must be nonempty and unique")
    return selected


def main():
    root, bundle, out_root, emitter, default_emitter = map(Path, sys.argv[1:6])
    options = sys.argv[6:]
    lake_driver = None
    preflight = options[:1] == ["--preflight"]
    if preflight:
        options = options[1:]
        if "VETCH_AENEAS_FIXTURE_MANIFEST" in os.environ:
            raise SystemExit("preflight cannot produce a certification manifest")
        if options[:1] == ["--lake-driver"] and len(options) >= 2:
            lake_driver, options = Path(options[1]), options[2:]
    only = None
    if options[:1] == ["--only"] and len(options) == 2:
        only = options[1].split(",")
    elif options:
        raise SystemExit(__doc__)
    selected = selected_fixtures(only)
    toolchain = re.search(r'channel = "([^"]+)"', (root / "rust-toolchain.toml").read_text()).group(1)
    rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    # Lake prepends its LLVM on macOS. Charon must load rustc's own LLVM.
    if sys.platform == "darwin":
        rust_env.pop("DYLD_LIBRARY_PATH", None)
        rust_env.pop("DYLD_FALLBACK_LIBRARY_PATH", None)
    workers = int(os.environ.get("VETCH_AENEAS_FIXTURE_WORKERS", "1"))
    if workers not in (1, 2):
        raise ValueError("VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2")
    manifest = os.environ.get("VETCH_AENEAS_FIXTURE_MANIFEST")
    if manifest and Path(manifest).exists():
        raise FileExistsError(manifest)

    started = monotonic()
    probes = {f[0]: certificate_preflight.Group(BYTE_MUTATIONS) for f in selected} if preflight else {}
    if preflight:
        print("Diagnostic preflight only. Run certificates separately for kernel verification.", flush=True)
    with tempfile.TemporaryDirectory() as driver_dir:
        if lake_driver is None:
            stage_driver(root, Path(driver_dir))
        else:
            # A shadowing or missing module must fail before extraction.
            paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
            files = (Path(path) / "ValidateAeneasJsMain.olean" for path in paths if path)
            found = next((path for path in files if path.is_file()), None)
            if found is None or found.resolve() != lake_driver.resolve():
                raise SystemExit(f"expected preflight driver {lake_driver} on LEAN_PATH, found {found}")
        registry = registry_batch(root, bundle, rust_env, default_emitter, driver_dir, preflight=preflight)

        def check(fixture):
            name = fixture[0]
            try:
                label = "preflight extraction" if preflight else "Aeneas fixture"
                kwargs = {"probe": probes[name]} if preflight else {}
                if fixture[1] is None:
                    kwargs["registry"] = registry
                with TIMINGS.stage(f"{label} {name}"):
                    return certify_fixture(root, bundle, out_root, emitter, default_emitter,
                                           rust_env, driver_dir, fixture, **kwargs)
            except Exception as exc:
                # Report the failure immediately, then finish independent groups.
                print(f"{name} failed: {exc}", file=sys.stderr, flush=True)
                return exc

        if workers == 1:
            results = list(map(check, selected))
        else:
            # Each fixture owns a directory. Cross-fixture inputs are read-only.
            with ThreadPoolExecutor(max_workers=workers) as pool:
                results = list(pool.map(check, selected))
        if preflight and not any(isinstance(result, Exception) for result in results):
            # Direct certificates run their own diagnostics against the fresh
            # Aeneas model. They have no scalar tree for the general preflight.
            scalar = []
            for fixture, result in zip(selected, results, strict=True):
                group = probes[fixture[0]]
                if (fixture in (certify_displace.FIXTURE, certify_vsimd.FIXTURE)
                        or fixture[0] in DIRECT_DRIVERS or fixture[0] == certify_oxc_hints.FIXTURE[0]):
                    edits = result["mutations"]
                    if (group.models or result["fixture"] != fixture[0] or result["exports"] != fixture[4]
                            or {fn for fn, _ in edits} != set(fixture[4])):
                        raise AssertionError(f"{fixture[0]}: incomplete direct preflight")
                    print(f"Direct preflight {fixture[0]} passed for {len(fixture[4])} exports "
                          f"and {len(edits)} edits. No certificates generated.")
                    continue
                if [m.export for m in group.models] != list(fixture[4]):
                    raise AssertionError(f"{fixture[0]}: incomplete preflight export inventory")
                scalar.append(fixture)
            if scalar:
                certificate_preflight.evaluate(root, driver_dir, [probes[f[0]] for f in scalar], run,
                                               imports=preflight_imports(scalar))
            return
    failed = [(f[0], result) for f, result in zip(selected, results, strict=True) if isinstance(result, Exception)]
    if failed:
        suite = "certificate-preflight" if preflight else "certificates"
        rerun = ["python3", str(root / "tools/validate.py"), suite, "--aeneas-dir", str(bundle)]
        for name, _ in failed:
            selectors = [name] if not only or name in only else [s for s in only if s.startswith(name + ".")]
            for selector in dict.fromkeys(selectors):
                rerun.extend(["--fixture", selector])
        print("Rerun: " + shlex.join(rerun), file=sys.stderr, flush=True)
        if len(failed) == 1:
            raise failed[0][1]
        raise ExceptionGroup("Aeneas fixture failures", [exc for _, exc in failed])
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
