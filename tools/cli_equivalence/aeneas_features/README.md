# Stock Aeneas feature comparison

This focused check replays the [owned feature corpus](../inventory/features.jsonl)
with a fresh build of the exported compiler and the original production command
at `3769bd9cf01e5d05ab036a0cef144ded7c1ea92b`. It can run on a development
machine without starting a hosted workflow. It does not change the full merge gate.

Use a 64-bit host prepared for the [repository checks](../../../docs/ci.md). Install
the locked Node dependencies, prepare the pinned Aeneas bundle including its
Lean library and populate the offline Cargo cache for the current and
[original](../archive_oracle.sh) manifests. Run from the repository root.
Use a new directory on a volume that can run binaries.

```sh
bash tools/cli_equivalence/aeneas_features/check.sh "$BUNDLE" "$NEW_DIRECTORY"
```

The script uses one build worker and isolates both Cargo targets and all Lean
outputs. It checks the original compiler's ordered fingerprint over the 46
Rust cases, bindings and declarations, JavaScript or precise failure.
The [test selections](profiles.mjs) specify the opt-in mode for each root.
The compiler does no profile discovery here.

* 36 profiles use the stock translator. The generated Lean proofs check
  the source and callee equations for 37 functions, including the helper
  called by `see`, and the exact functional document for each profile.
  Some modes require original Charon operations and bound library definitions.
* Four accepted profiles require floating-point extraction support outside
  this run. They are listed in `needsBinary64` and contribute no stock passes.
* Six inputs are refused by the original command. Their exact diagnostics
  and absence of output are checked separately from the 36 successes.

`replay/reference.json` records the oracle, compiler, translator and exporter
identities. Each `replay/features-*/proof` directory retains inputs, commands,
stdout, stderr and statuses. `replay/report.json` is written after repeat
emission, 216 calls, 132 live histories, 1,080 exception prefixes and strict
bidirectional TypeScript checks. The shared observation code also runs on
the [LLBC cohorts](../inventory/observations.mjs), which keep their own totals.

`controls/checked.json` requires a byte-consistent edited branch and
separate failures at the source, exact document and helper claims.
A missing receipt or a failed command invalidates the run.
Lean checks the functional document. The JavaScript and declaration checks
are differential tests. The repository's browser suites run separately.

## Frozen standalone commands

After the stock check above, use the inventory from the [reviewed CLI
comparison](../inventory/README.md). Use the same bundle and dependencies,
with the stock exporter's Lean library on `LEAN_PATH`. Run these commands
from the repository root. Each destination must be new.

```sh
checks=tools/cli_equivalence/aeneas_features
export RUSTUP_TOOLCHAIN=$("$BUNDLE/charon" toolchain-version)
export LEAN_PATH=$(cd "$BUNDLE/backends/lean" && lake env printenv LEAN_PATH)
node "$checks/compare_commands.mjs" records "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$RECORD_RUN"
node "$checks/record_controls.mjs" "$NEW_DIRECTORY/stage" "$RECORD_RUN" "$RECORD_CONTROLS"
node "$checks/compare_commands.mjs" sequences "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$SEQUENCE_RUN"
node "$checks/compare_commands.mjs" sums "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$SUM_RUN"
node "$checks/compare_commands.mjs" words "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$WORD_RUN"
node "$checks/compare_commands.mjs" texts "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$TEXT_RUN"
```

This [selection](records.mjs) takes twelve Pixel programs and six Sample
programs from the isolated and extra cohorts. It pins both Rust lists and
the ordered reference fingerprints, re-extracts each program and repeats
the original command on those exact inputs. Eighteen checked roots cover
19 successful commands because the constructor accepts both binding modes.
The explicit Aeneas profiles retain original Charon evidence for the
operations that require it. The comparisons check repeated output, strict
TypeScript compatibility, 30 calls, 102 proxy histories and 1,200 exception
prefixes. These counts are separate from the 36 stock feature cases.

The field control replaces a projection with its sibling and rewrites the
encoding witnesses. The callee-only certificate must pass. The original
source claim and a separate stale document claim must fail. These proofs
bind the functional document. The [live projection checks](../../../docs/translation-validation.md#direct-live-field-reads)
exercise exact JS separately for two field positions.

The [sequence selection](sequences.mjs) adds six array, byte-slice and
vector programs from the isolated set, plus fourteen extra cases covering
indexed reads, moves, pushes, front removal and optional records. They
account for 22 accepted commands. The run checks 51 calls, 99 live
histories and 692 exception prefixes alongside repeat emission, the
source, callee and exact functional document claims, and strict TypeScript.
It uses the original Charon evidence for live collection operations and
the pinned definition of vector removal. These command counts describe
the explicit stock selections. They do not imply automatic mode selection
or a general proof of the JavaScript printer.

The [sum type selection](sums.mjs) checks twelve Rust programs and
13 accepted commands, including both binding modes for the scalar
`Result` constructor. It covers payload enums, matching on `Result` and
`Option`, and checked arithmetic returning an optional integer. It
compares 35 calls, 39 live histories and 258 exception prefixes. The two
functions called `either` use different Rust types and independent inputs.

The [word commands](words.mjs) check nine further programs, 16 accepted
commands and 56 calls. These include signed division and remainder,
checked multiplication, checked and wrapping shifts, negation and a
unit-valued result. The remainder profile retains the original Rust
operation. For wrapping negation, the [binding](../../aeneas_wrapping_neg_binding.mjs)
checks the original Charon primitive and exact Aeneas declaration before
linking the [32-bit model](../../../proof/AeneasWrappingNeg.lean).
The bit-vector proof applies to this linked definition.

The [text selection](texts.mjs) covers eight programs and 24 calls,
including borrowed returns, moving a String, UTF-8 content and literal
replacement. The [replacement witness](replacement.mjs) runs the existing
Rust check on the original LLBC and tests rejection of a missing site.
Only the Aeneas translator receives a specialized copy of the Pattern
declaration. The checked source header, moves and ABI use the unmodified
LLBC. The isolated Rust test build uses the local offline Cargo cache.

Together these five disjoint selections cover 78 of the 87 successful
commands in the isolated and extra lists. The nine other commands require
floating-point extraction beyond the pinned stock translator. Counts are
by original binding mode, so a single Aeneas export can be checked against
two original commands. This comparison does not test the rejected commands
or make the profile selection automatic.

## Companion exports

The [companion list](companions.mjs) takes 13 two-function programs from
the separate module inventory. Each program has an operation and an
independent checked increment. Compare the complete module and each
individual export against the corresponding original command.

```sh
node "$checks/compare_commands.mjs" companions "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$MODULE_RUN"
node "$checks/companion_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY/stage" "$MODULE_RUN" "$MODULE_CONTROLS"
```

All three commands start from the same Charon bytes. They have separate
Lean documents, proof runs and repeated JS and declaration output.
The comparison checks the exact public export set, 144 calls, 60 live
histories and 496 injected exceptions. The controls compare each
single-root program with its slot in the full module, then replace the
increment constant in a two-root document. The edited document and callee
equations must still check. The original second source equation and an
independent stale document must be rejected at their respective claims.

A [second selection](joined.mjs) includes 21 modules with vector reads,
writes and transfers, optional records, borrowed and mutable fields,
checked integer returns, and owned text. The complete module uses a
mixed vector contract where required. The selection of a single vector
operation uses its corresponding single-family contract. No selection
retries after a failed check.

```sh
node "$checks/compare_commands.mjs" joined "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$JOINED_RUN"
node "$checks/companion_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY/stage" "$JOINED_RUN" "$JOINED_CONTROLS"
```

The original commands supply 63 comparisons, 228 calls, 192 live histories
and 1,528 exception prefixes. The second-root mutation here exercises a
vector read paired with the checked increment.

[Literal replacement](replace_module.mjs) has three original commands
and twelve calls. The three selections share a Cargo build directory.
Each one reruns the Rust witness and the controls check the original
LLBC, Pattern plan and specialized input hashes against each other.

```sh
node "$checks/compare_commands.mjs" replace_module "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$REPLACE_RUN"
node "$checks/companion_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY/stage" "$REPLACE_RUN" "$REPLACE_CONTROLS"
```

The [paired operations](pairs.mjs) check eight modules that combine
two operations without the increment helper. The 24 commands exercise
76 calls, 150 live histories and 1,396 exception prefixes. The control
changes the successful arm of the second Result match and verifies
the edited certificate separately from the original source and bytes.

```sh
node "$checks/compare_commands.mjs" pairs "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$PAIRS_RUN"
node "$checks/companion_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY/stage" "$PAIRS_RUN" "$PAIRS_CONTROLS"
```

The [text module](views.mjs) selects the full five-function program,
`pass` and `norm` from a single unchanged input. All three commands
recheck the same replacement plan, including when the exported view
doesn't call `replace`. The 21 calls cover these selections. Changing the
pattern in the fourth function must fail at its own source theorem,
and retaining the original proof against edited bytes must fail separately.

```sh
node "$checks/compare_commands.mjs" views "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$VIEWS_RUN"
node "$checks/companion_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY/stage" "$VIEWS_RUN" "$VIEWS_CONTROLS"
```

## Complete vector and record modules

[These profiles](sections.mjs) use six vector and nine record sections
from the original [module checks](../../aeneas_module_groups.mjs).
They cover the remaining stock full modules and four individual exports.
Each section has its own kernel invocation and keeps its original
document separate from the bundle. A missing section or duplicate slot
must refuse without producing either file. The separate original vector
and record gates still run their native, forged-proof and ABI controls.

```sh
node "$checks/compare_commands.mjs" sections "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$SECTION_RUN"
node "$checks/section_controls.mjs" "$NEW_DIRECTORY" "$SECTION_RUN" "$SECTION_CONTROLS"
```

The six commands cover 60 calls, 141 live histories and 1,122 exception
prefixes. Combined with the disjoint companion, joined, replacement,
paired and text selections, this brings stock Aeneas to 138 of 153
reference-positive module commands in the frozen corpus. The five
remaining full sources contain floating-point constants or remainder.
Stock translation fails before export selection, including for a selected
integer function in one of those modules. These comparisons exercise
explicit profiles. They do not establish automatic CLI selection or
end-to-end preservation for arbitrary programs.

## Stock extraction of the audit corpus

[Check each original full input](audit_stock.mjs) from the pinned
[CLI inventory](../inventory/README.md). For a source with several
commands, the totals identify the commands that depend on that source.
No exporter or emitter runs during this step.

```sh
node "$checks/audit_stock.mjs" "$BUNDLE" "$CLI_WORK" "$EXTRACTION"
```

| Whole-source stock Aeneas outcome | Rust inputs | Original commands |
|---|---:|---:|
| Lean source generated without external axioms | 56 | 369 |
| Standard-library declarations need binding | 7 | 63 |
| Partial translation, unusable as evidence | 2 | 80 |

The seven inputs require string conversion, indexed removal or integer
negation. The two incomplete translations are `loop_fixture` (outer
breaks and a loop without a break) and `signed_float` (binary64).
The test checks their exact error sets and rejects process or resource
failures. Extraction alone establishes neither Lean acceptance nor JS
equivalence. Individual closed selections may have a different outcome.

### Fixed arrays

[Ten rows](tables.mjs) of the same audit each have four original scalar
commands, selecting the module or the single export, with and without
owned collections. The runner checks the exact flags and identical
original outputs before using the one scalar selection for the four
comparisons. It checks all 40 pairs of public surfaces and 1,524 calls.
[Controls](table_controls.mjs) cover 24 malformed input comparisons,
a stale Rust or Lean source, a wrong pointer width, and an offset change
from one to two with coherent new bytes and separate source and byte
refusals. Use fresh output directories for both commands.

```sh
node "$checks/compare_commands.mjs" tables "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$TABLES"
node "$checks/table_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY" "$TABLES" "$TABLE_CONTROLS"
```

### Integer branches and shifts

[Seven audit sources](flow.mjs) cover signed shift counts, checked
negation, chained checked arithmetic, explicit panic, signed matching,
a tuple and grouped labels. The 28 commands exercise 2,784 ordinary
calls and 304 separate signed negative-zero rejections. Unsigned inputs
retain negative zero in the ordinary comparisons.

The signed match uses the [existing printed-pattern repair](../../aeneas_signed_patterns.mjs).
The original LLBC tag and the generated token must agree. Each changed
token requires its own Lean equality to the unsigned residue. Keep the
raw and bound sources and check a changed discriminant separately from
a stale document.

```sh
node "$checks/compare_commands.mjs" flow "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$FLOW"
node "$checks/flow_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY" "$FLOW" "$FLOW_CONTROLS"
```

### Options and byte slices

[Four Option inputs and outputs and three slice functions](slices.mjs)
cover 20 commands, 212 ordinary comparisons, 78 live histories and
430 thrown accesses. The [changing-length checks](slice_histories.mjs)
add 56 histories and 172 injected exceptions across the three slice
functions. They cover changes between entry, the guard, indexing
and the next iteration, including rejection above the 32-bit limit.

[The separate controls](slice_controls.mjs) require the private loop
helper, its own source and callee proofs and a rejection when the step
changes from one to two. They also change the Option getter between
reads. When read four returns a string after three valid numbers, the
original can return the string and the checked path throws. These two
malformed cases are retained differences.

```sh
node "$checks/compare_commands.mjs" slices "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK/inventory" "$SLICES"
node "$checks/slice_controls.mjs" "$BUNDLE" "$NEW_DIRECTORY" "$SLICES" "$SLICE_CONTROLS"
```

### Scalar modules and individual roots

[The scalar audit](audit_scalars.mjs) replays the exact old configuration
and output hashes for each bare and owned command. The Aeneas path
chooses an explicit profile. It shares extraction within an input and
checks each root selection separately, including its source, callee and
document proofs, then emits twice and checks strict TypeScript. Native
Rust with overflow checks supplies the expected value or panic for each
[edge case](native_scalars.mjs). The comparisons cover repeated calls
across selections. The certificates concern the functional document.
They do not prove JavaScript semantics.

| Rust input | Commands | Certificates | Comparisons |
| --- | ---: | ---: | ---: |
| checked_add | 4 | 2 | 676 |
| unit_fixture | 8 | 4 | 1,460 |
| bit_ops | 40 | 20 | 9,888 |
| generated_scalars | 42 | 21 | 27,040 |

```sh
for input in checked_add unit_fixture bit_ops generated_scalars
do
  node "$checks/audit_scalars.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

The same [driver](audit_scalars.mjs) checks all 26 successful owned
selections from `scalar_conformance` with 26 individual certificates
and 2,105 comparisons, including unit returns and traps. This set
excludes `unit_argument`, which the [original command rejects](../public.mjs).

```sh
node "$checks/audit_scalars.mjs" scalar_conformance "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/single"
```

The [method profiles](audit_methods.mjs) cover the 23 public functions
in `wrapping_checked` and the complete module. The 48 reference
commands share 24 checked selections with 12,764 native comparisons.
The module and the single signed remainder each require an extra
guard theorem and both original artifacts. Rust's checked remainder
of `i32::MIN` by `-1` returns `None`, which this caller maps to
7. The pinned Aeneas operation alone would produce zero. The
[controls](method_controls.mjs) remove each guard ledger in turn
and check ten exact refusals with no output for changed operands,
fallback constants or missing and stale witnesses. The negation
models use the original Charon declaration checks.

```sh
node "$checks/audit_scalars.mjs" wrapping_checked "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/methods"
node "$checks/method_controls.mjs" "$NEW_DIRECTORY" "$AUDIT_DIR/methods" "$AUDIT_DIR/guards"
```

[Byte reads](audit_views.mjs) use a checked 64-bit source target.
The four `byte_index` and ten `guard_order` commands cover seven
certificates and 872 native comparisons. The byte-index suite adds
88 histories, including the full-width last valid index, shrinking
lengths and selectors rejected after validating the receiver. The
guard suite adds 88 guard observations. Another 32 two-slice
histories, with 172 injected exceptions, exercise the same receiver
and independent receivers. The tests compare the exact access prefix
when an exception is thrown.

```sh
for input in byte_index guard_order
do
  node "$checks/audit_scalars.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

[Closed calls and branching](audit_scalars.mjs) include direct recursion,
mutual recursion, private unit-returning calls, short-circuiting and
a match subject with a private record result. The two inputs have
10 and 16 successful reference commands. Their 13 selections cover
808 and 1,552 native comparisons, respectively. The recursive examples
use depths through 511 here. Deeper stacks need a separate check.
The `even` bitwise predicate still takes the entire unsigned edge set.

```sh
for input in call_frontend_fixture branching
do
  node "$checks/audit_scalars.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Generic selections, nominal records and mixed input

The same driver exercises 63 more successful reference commands.
Every profile checks a fresh native build and both emitted artifacts.
The counts include repeated calls across selections and binding policies.

| Original input | Commands | Certificates | Comparisons |
| --- | ---: | ---: | ---: |
| generics | 15 | 15 | 1,636 |
| record_value_fixture | 4 | 4 | 158 |
| empty_record_fixture | 8 | 8 | 88 |
| aeneas_slice_type_guards | 10 | 5 | 70 |
| signed_float (integer exports) | 26 | 13 | 2,426 |

[Generics](audit_generics.mjs) compares the private concrete instances
and each selected function with its position in the whole translation.
[Records](audit_nominal.mjs) checks the original type identities,
including records that reduce to Lean unit. It checks the new record
indices after selection, and mutates returned objects to check that
empty records, siblings and later calls have independent identities.

[Integer selections](audit_selected.mjs) use the full input for the
original compiler. Selecting the 13 integer roots on that LLBC and
extracting them independently with Charon must give byte-identical
Aeneas source. The signed match needs its exact raw Lean diagnostic
and a kernel equality for the replacement bit pattern. Signed remainder
requires the existing source target and guard. The 34 floating-point
selections and two whole-module commands are outside this stock replay.

```sh
for input in generics record_value_fixture empty_record_fixture aeneas_slice_type_guards signed_float
do
  node "$checks/audit_scalars.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Private discriminants and conversions

The [enum audit](audit_enums.mjs) covers the two modules and each
public selection. It accounts for all generated enum observations and
decoder or match lemmas. The independent conversion of `Remapped` uses
enum index 0 where the combined module uses index 1. The comparison
maps the layout references and leaves every literal and tag alone.

The ten `numeric_enum` commands have five certificates and 728 native
comparisons, including overflow before returning a constant. The six
`try_from_enum` commands have three certificates and 96 comparisons.
The conversion exchanges 0 and 8. Its rejection helper panics for 99
before the caller can return 17. Both individual and whole-module
exports must preserve these observations.

```sh
for input in numeric_enum try_from_enum
do
  node "$checks/audit_scalars.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Returning loops, outer transfers and silent cycles

[The loop driver](audit_loops.mjs) uses the original bindings and
separate full and single-root TypeScript checks. The ordinary stock
extraction of `aeneas_loop_fixture` supplies 12 commands, including a
24-definition module. Its 400 native inputs run through Core and both
JavaScript implementations, first as a module and then across the
11 single selections. These include private calls, simultaneous
product updates, nested loops, traps and independent snapshots.

For `loop_fixture` the pinned translator alone still fails on the
outer transfers and the silent self-edge. The 18 commands here depend
on the [checked Charon exit projection](../../verify_aeneas_outer_break.mjs)
and the [silent-cycle translation](../../verify_aeneas_loop_module.mjs).
The [six other roots](../../aeneas_selected_loops.mjs) use the original
definition selection and an independent extraction. Keep the full
input as the authority for every comparison.

The native driver covers 275 returning or panicking calls. The eighth
root has no native return. The kernel checks that the generated exit
is unreachable, the interpreter must return its specific step-limit
diagnostic, and the instrumented JavaScript must execute the expected
1,281 dispatch observations. A timeout cannot satisfy these checks.
These witnesses do not establish a general proof of Charon projection
or JavaScript preservation.

```sh
for input in aeneas_loop_fixture loop_fixture
do
  node "$checks/audit_loops.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Payloads and Rust Results

[The sum-type replay](audit_sums.mjs) exports and checks each component
before composing the module from those exact documents. Each source-bound
selection must refuse modified Lean input without writing either artifact.
Every original binding is replayed, including the additional owned
`tagged_size` export.

* `payload_enum` covers ten commands. The [native checks](../../aeneas_payload_module_cases.mjs)
  exercise 1,747 rows and 47 observable histories with 843 injected
  exceptions. The 12 stricter late malformed reads remain explicit.
* `result_try` covers nine commands. The [1,500 native rows](../../aeneas_tagged_results_cases.mjs)
  include 838 ordinary Rust errors and 148 panics. The three tagged
  declarations and five scalar declarations have independent source
  checks as well as the two checks on the combined groups.

```sh
for input in payload_enum result_try
do
  node "$checks/audit_sums.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Scalar observers and private reborrowing

[The local-call comparisons](audit_local.mjs) replay 23 original commands.
A single-public-function module and its explicit selection can share
a certificate. Each original binding and its two output hashes are
checked independently. The private reborrow, disjoint and nested borrow
inputs take only scalar arguments from JavaScript. Their functional
state travels through private results. These checks confer no authority
for copying back public mutable objects or observing partial mutations.

Seven native inputs cover 784 rows including checked overflow. The
[promoted-text replay](../../aeneas_promoted_choices.mjs) adds both
branches and nine malformed arguments. It requires the raw printer
failure, exact Charon constants and corresponding proof checks. The
moved record uses the bound source target and checks that a returned
vector is independent of later results.

```sh
for input in llbc_known_none_fixture llbc_u8_switch_bridge llbc_optional_scalar_fixture \
    llbc_moved_slots_fixture llbc_promoted_str_fixture llbc_disjoint_loans_fixture \
    llbc_private_reborrow_fixture llbc_nested_loans_fixture
do
  node "$checks/audit_local.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Fresh empty vectors

The same driver checks eight more original commands across three inputs.
Their empty collections use the ordinary functional export. No append
operation or append-specific admission is required. Six source certificates
cover the selections. Seventeen native results are supplemented by JavaScript
writes to separate fields and repeated return values to check independence.

```sh
for input in llbc_vector_new_fixture llbc_vec_ctor_owned_fixture llbc_moved_vector_fixture
do
  node "$checks/audit_local.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

### Live effects and vector traversal

[The effects replay](audit_effects.mjs) checks the original bindings and
both outputs for 13 commands. It invokes the existing Aeneas proofs for
two distinct view sources, snapshot, dispatch, Boolean map and indexed
edits. These require Charon witnesses for the source roles. The dispatch
and collection checks retain every mutation and replay live JavaScript
observations. Each selected edit has its own public declaration and
module. The Boolean map has only one selected command in this inventory.

```sh
for input in llbc_bounded_vec_traversal_fixture llbc_conditional_vector_traversal_fixture \
    llbc_live_view_fixture llbc_dispatch_prefix_fixture llbc_set_all_source_fixture \
    llbc_indexed_removal_source_fixture
do
  node "$checks/audit_effects.mjs" "$input" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR/$input"
done
```

Snapshot retains three stricter refusals when a getter returns an
invalid value after validation. Each view retains four such cases.
Their results are recorded separately from valid histories.

### Selected projections and complete audit

[The remaining non-floating selections](audit_terminal.mjs) cover eight
commands across the private vector observation, owned Unicode literal
and terminal owned projection. Finite evaluation requires both Boolean
inputs and a separate control that distinguishes them. The original
source and authenticated printer repair are retained. Individual text
exports and the terminal projection get their own callee, source and
document checks. Even one extra byte in a document must fail the byte
claim. A release without a terminal field read uses the existing
consumption proof. Three late malformed reads remain stricter.

[The grouped replay](audit.mjs) runs the entire stock audit in a fresh
directory with the same dependencies as the standalone commands above.

```sh
node "$checks/audit.mjs" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$AUDIT_DIR"
```

The result records each command once, checks its original bindings and
both reference hashes, and lists the excluded commands by name. There
are 476 comparisons and 36 excluded selections of `signed_float`, covering
the whole module and 17 individual exports under both binding policies.
This is the 512-command inventory only. It uses explicit roles, including
assisted Charon witnesses, and records the stricter malformed-input cases
in the individual reports. It does not certify automatic profile selection,
arbitrary host objects or the final JavaScript from source to bytes.

### Repeat the standalone and module comparisons together

With the same build and CLI inventory, [the command replay](commands.mjs)
runs the five standalone and six module suites, including the record,
companion, and section controls. Use a fresh output directory.

```sh
node "$checks/commands.mjs" "$BUNDLE" "$NEW_DIRECTORY" "$CLI_WORK" "$COMMANDS_DIR"
```

The receipt keeps the three original inventories separate. It requires
each matching binding, JavaScript and declaration fingerprint once, and
lists the omitted selections by their exact IDs. There are 39 of 45 isolated,
39 of 42 extra and 138 of 153 module comparisons. Six isolated, three extra
and 15 module commands require floating-point translation. None are counted
as stock passes. The 40 feature and 512 audit commands have separate reports.

## Three-argument scalar command

The opt-in `aeneas-emit-js` command accepts the same input, output and
binding paths as the original executable. Build the [shared libraries](../README.md#build-and-use)
and the stock proof stage above from the same checkout. Use an absolute path
to the pinned Lean binary. This development package records local paths to
Node, the worker, Lean, Aeneas and the proof stage. It needs those files to
stay in place. Use trusted Charon inputs and a trusted checkout and toolchain.

```sh
node tools/cli_equivalence/link.mjs --aeneas "$BUNDLE" "$STOCK/stage" "$LEAN" \
  "$FUNCTIONAL_PACKAGE" "$BUILD/baseline.jsonl" "$BUILD/dispatch.jsonl" "$BUILD/control.jsonl"
VETCH_AENEAS_EVIDENCE="$NEW_PROOF_DIRECTORY" \
  "$FUNCTIONAL_PACKAGE/aeneas-emit-js" "$INPUTS/counter.llbc" "$DIST/counter.mjs" bindings.json
```

The Rust entry point reads both inputs once. The existing binding decoder
selects one of three statically linked printing profiles. Charon supplies
public names, visibility, signatures and target information. A request for
`scalar_core_root` retains its original LLBC admission check. A request for
`checked_add_only` checks the source and the functional Core unit separately.
Aeneas can erase a destructor that panics. The public adapter therefore
checks the original selected LLBC graph before extraction when an unhosted
local body contains a call or drop. It discards the resulting unit. This
limits the accepted programs to the intersection for those operations.
Hosted policies retain their independent source checks and conservatively
refuse a declared Rust Drop trait, including unused declarations. Ordinary
generated Destruct metadata alone does not trigger that refusal.

The functional document supplies every emitted body. No CLI flag accepts a
precomputed document, a proof bypass or an alternate emitter. The linker
pins the local worker, translator, Lean executable, driver and exporter.
This detects drift of those files. The trusted build inputs include their
dependencies and the installed libraries.

The scalar route accepts unhosted, crate-level 64-bit-target inputs with
public `u32` and `bool` parameters and those results or unit. The target
restriction concerns the Rust compilation target. Each exported value still
uses its declared width. The counter checks both public functions and the
private call to `Counter.update`. The proof for `update_mut` therefore
includes its record construction and field projection.

For the browser host, only the exact project map selects the existing
[static text policy](../../../counter-host-bindings.json). The worker checks
the two declared opaque functions separately from the ordinary axiom
ledger. The exact Charon and Lean bytes reach the existing host validator.
It checks the erased lifetime, producer and sink, signature, argument order
and target identity. This route depends on the Charon witness. A bad reply
from the formatter is rejected before the sink. The original trusted host
can pass a malformed value through. This remains an observable difference.

The worker checks the generated module, every source and callee claim, the
exact functional JSON and the axiom ledger. A failed worker exits through
status 2 of the command. Status 1 covers ordinary input errors and Rust-side
refusals, including publication failures. A nonzero status alone cannot
establish an expected refusal. On success both outputs use the shared
create-new publisher. Set `VETCH_AENEAS_EVIDENCE` to a new directory to
retain the worker inputs and logs. The worker's completion receipt covers
the functional export. It precedes Rust validation and publication.

For comparison use the original [reviewed command inventory](../README.md)
with `equivalence` and `reviewed` reports and the stock proof stage on the
same host. Use new result directories. The [comparison](public_commands.mjs)
pins the 101 valid original invocations, selects 39 scalar commands plus the counter host and lists
the remaining commands separately. Each selected command is run twice from
the original LLBC and bindings. It checks both emitted files against the
repeat, compares TypeScript surfaces in both directions, and replays native
results and browser-facing argument errors. The witness controls change a
call argument and its encoding witnesses together, change the private
callee claim separately and check a stale document. The kernel checks
establish claims about the functional document. The JavaScript and the
bindings-to-source mapping still require independent validation.

```sh
checks=tools/cli_equivalence/aeneas_features
export LEAN_PATH="$STOCK/stage:$(cd "$BUNDLE/backends/lean" && lake env printenv LEAN_PATH)"
node "$checks/public_controls.mjs" "$FUNCTIONAL_PACKAGE/aeneas-emit-js" "$CLI_WORK" "$BINDING_CONTROLS"
node "$checks/public_commands.mjs" "$FUNCTIONAL_PACKAGE" "$CLI_WORK" "$COMMAND_RUN"
node "$checks/public_proof_controls.mjs" "$STOCK/stage" "$COMMAND_RUN/evidence/counter-first" "$PROOF_CONTROLS"
```

The comparison also stages the two Aeneas output pairs together. It tests
the original npm host, injected errors, reentrant calls and the bundled
counter. Run the repository's Chromium check on that same pair. It verifies
the receipt before staging, serves the unchanged browser files, and checks
the visible completion signal and follow-up clicks.

```sh
PYTHONPATH=tools python3 -B -c 'import sys
from pathlib import Path
from verify_shared_counter import verify_shared_counter_browser
verify_shared_counter_browser(sys.argv[1], False, Path(sys.argv[2]))' "$CHROME" "$COMMAND_RUN/counter"
```

### Bounded public views

The [public signature check](../../../emitter/src/shared_signature.rs)
recognizes independent, late-bound shared byte slices. It compares selected
argument and result types against the functional unit. A flat record result
also requires the public local definition and the same ordered field names
and types. The worker binds both the LLBC and Lean source files to the
functional document and reads the actual kernel platform width. A 32-bit
source can enter only the existing bounded view validator on a 64-bit
kernel. It disallows arbitrary pointer arithmetic, public pointer-sized
results and unchecked offsets. This policy grants no Rust host calls.

The byte comparison selects 25 other entries from the same 101 requests.
It tests three byte-index commands, nine scanner profiles, twelve guard
profiles and one comparison across an intervening write. Both local flags
enable guard reuse only at a proved leading read of the same view and
offset. The other profiles must observe the extra length getter even if an
earlier one proved the bound. Native scanner histories, aliasing, getter
exceptions and ordered overflow checks run separately. The four shipped
scanner requests must reproduce the existing pinned Aeneas bytes and meet
the 2,048-byte limit including the runtime. The existing exact JavaScript
proofs and mutation tests remain required.

```sh
node "$checks/public_byte_controls.mjs" "$FUNCTIONAL_PACKAGE/aeneas-emit-js" "$CLI_WORK" "$SIG_TESTS"
node "$checks/public_commands.mjs" --bytes "$FUNCTIONAL_PACKAGE" "$CLI_WORK" "$BYTE_RUN"
node "$checks/public_byte_proofs.mjs" "$BUNDLE" "$STOCK/stage" "$BUILD" "$BYTE_RUN" "$BYTE_PROOFS"
node "$checks/public_byte_browser.mjs" "$CHROME" "$BYTE_RUN" "$BYTE_BROWSER"
```

The proof replay uses the strict and compact executables from the same
`--audit` build. It challenges width, provenance, offsets and source
equations on both targets. It checks direct emission against the public
output before trying mutations. The browser reads the original and
candidate modules from separate directories. It rechecks the native
scanner oracle, changing getters, aliasing and exact exception prefixes.

Each command report lists its own complement. Count the union of the
selected IDs against identical reference fingerprints. The synthetic
`guard-body-use` request omits required Charon statement metadata. The
[existing isolated check](../../aeneas_guard_body.mjs) supplies metadata
on its private copy. That exercise does not count as public CLI parity.

### Public record results

The six record requests include snapshots, two distinct empty records, a
unit alias, keyword fields and the public loop proof module. They require
the original owned-collection setting and a host-free target. Named empty
records need Aeneas translation metadata because both they and unit have
the same underlying Lean representation. The worker obtains that metadata
on the same invocation as the Lean module and uses the original LLBC
with the nominal exporter. The public boundary checks each returned
record's qualified name and its ordered field shapes recursively.

```sh
node "$checks/public_record_controls.mjs" "$FUNCTIONAL_PACKAGE/aeneas-emit-js" "$CLI_WORK" "$RECORD_TESTS"
node "$checks/public_commands.mjs" --records "$FUNCTIONAL_PACKAGE" "$CLI_WORK" "$RECORD_RUN"
node "$checks/public_record_proofs.mjs" "$STOCK/stage" "$RECORD_RUN" "$RECORD_PROOFS"
```

The proof controls exchange the two empty tags in one result and update
the encoding witness. The coherent byte control must succeed before the
wrong source theorem and the separate stale document are challenged.
The native comparisons check returned fields and overflow. The JavaScript
tests also mutate one nested result to check aliasing and fresh allocation.

### Run the public command comparison

The [positional replay](verify_positional.sh) requires the pinned bundle,
the clean proof stage from [check.sh](check.sh), an isolated
`tools/cli_equivalence/build.sh --audit` build and the completed LLBC
CLI comparison on this host. Use the same checkout for the proof stage
and the audit build. Pass a fresh output directory.

```sh
bash tools/cli_equivalence/aeneas_features/verify_positional.sh \
    "$BUNDLE" "$STOCK/stage" "$AUDIT_BUILD" "$CLI_WORK" "$CHROME" "$NEW_RUN"
```

Full validation runs the [command admission checks](verify_admission.sh)
after the normal CLI matrix. It retains the just-built Lean modules and
links the opt-in commands against the same locked Rust libraries.
The extended positional replay runs those checks first and then the
larger command comparison. Its 101-row inventory and proof receipts are
reported separately from CI.

The [refusal checks](public_refusals.mjs) replay 44 frozen negative
requests and the incomplete export selection separately. Each must
exit normally with status 1 and its expected diagnostic, leaving no
worker directory, JavaScript or declarations. The original Rust drop
fixture and a conditional caller through a private helper also run
natively. The checks require pre-extraction refusal even though the
extracted pure function alone would validate successfully.

[Source route controls](source_routes.mjs) link the three reviewed adapters
and check 14 positive requests through the point of worker selection.
Standalone collections require storage validation. Payload and conversion
modules require live value validation, including the owned result checks
where requested. Failure stops the command before extraction. These tests
return no IR and count no proof or emission successes. The positional
replay checks the same requests through real extraction and publication.

[Scalar cast controls](public_cast_controls.mjs) exercise five additional
requests from the isolated and feature inventories. The original Rust
operations must pass source admission before a pure scalar cast is
translated. Boolean-to-word conversion and a masked byte computation
are unsupported here. The five commands must reject the same inputs
as the reviewed LLBC command, with no worker, JS or declarations.
The check does not require a second lowering of every pure scalar body.
For instance, local tuples can disappear during functional extraction.

The [supplement](public_supplement.mjs) keeps three different reference
cases outside the historical positive count. The old command wrote invalid
TypeScript for two keyword aliases. Check the JavaScript against that
command and the declarations against the reviewed LLBC adapter. For
two byte-switch modules, retain the older refusals and compare against
current production LLBC, native Rust and the Wasm control. The reviewed
Aeneas command requires explicit selection, readable locals, owned
collections and a checked source target. Only a direct call to a private
loop body may extend a closed byte decision. The checker tests the
original switch, dead branches, bound files, helper set and the exact
caller, callee and byte claims. Chromium runs the three supplemental
modules separately from the 26 byte-view modules.

The [command report](positional_report.mjs) checks a single executable
linked with `--aeneas-reviewed`. The driver also builds the narrower
`--aeneas` command for refusal tests. These modes are opt-in. A reviewed
command still requires the exact host table or authenticated declarations
for its chosen route.

The replay expects these disjoint groups from one 101-command reference.
Each selected command runs twice on the original input and bindings. The
report checks the hashes, all selected declarations and both output files.

| Group | Commands |
| --- | ---: |
| Scalar and counter | 40 |
| Byte views | 26 |
| Record | 6 |
| Enum and byte-branch | 6 |
| Word operations | 2 |
| Collection model and JSON | 5 each |
| Typed hosts and named callbacks | 2 each |
| Original and revised applications, loops, generics, mixed Result and payload enum | 1 each |

The early report requires `original` and `signed_float` to remain pending.
The full run additionally requires two fresh three-export TodoMVC builds,
the [role and byte comparison](public_dispatch.mjs) and browser replay.
The package pins both original Lean browser modules alongside the Rust
source and generated host. The [input check](public_dispatch_inputs.mjs)
tests each missing or changed source separately. The full comparison
also verifies the exact copies compiled for both builds.
Only `signed_float` remains outside that report. The stock extraction
does not supply the binary64 operations needed here.
A different extractor or a private fixture result cannot fill either row.
The profile comparisons above have their own selection rules.

* The [registered browser route](checked_browser.mjs) checks the original
  two public roots and seven named Rust callbacks. It binds the Aeneas
  declarations and schedule to the original Charon operations for host
  effects, storage observations and ordered removal. The [browser
  comparison](public_browser.mjs) checks the generated module and
  declarations against the checked LLBC target and replays the revised
  app. Authorization, source identity and output absence are challenged
  in the [host controls](public_host_controls.mjs).
* The standalone model accepts local fields and the computed collection
  operations. It rejects foreign capabilities. The JSON route retains
  the pattern instances used by the original input. The [model](public_model_proofs.mjs)
  and [codec](public_codec_proofs.mjs) checks reimport the compiler's
  complete Lean module before testing stale and forged evidence.
* Whole loop modules include a silent cycle. The [cycle checks](public_cycle_proofs.mjs)
  challenge the source claim with a coherent changed exit and then
  separately with stale bytes.
* The readable-order fixture has assignments without statement metadata.
  The [projection](assignment_envelopes.mjs) accepts only complete
  omissions on u32 moves and constants in a top-level loop. The original
  graph must validate first. Only the translator receives the added
  metadata. Removing it must recover the original graph exactly. Partial
  metadata, lossy input, and a changed projection fail the checks.
* An extracted scanner loop may return a private product. Source admission
  still checks the entire original add-only module. Only the bounded
  functional route allows forward calls to private byte-view helpers
  returning a product or a u32 accumulator. Every helper instruction is
  checked. The [negative controls](check_loop_add.mjs) insert a subtraction
  separately into the scanner loop and both guard loops.
* The closed generic module accepts one local public two-field result
  whose sole type variable is instantiated with i32. Both fields use
  that same variable. The signature check also requires two i32 inputs.
  The Core check requires a permutation of those inputs. The public
  [proof control](public_word_proofs.mjs) duplicates the right input in
  both the body and its encoding before challenging the source claim.
* The mixed Result module separates scalar and tagged error consumers
  using the declared standard Result type and the typed locals in each
  public function. Both groups require the same source bytes. Their
  independent [proof controls](public_result_proofs.mjs) check the
  manifest, flip the error and limit expressions, and exercise stale
  headers on both documents. The existing tagged and scalar validators
  still authenticate each selected signature and the final export order.
* The payload module derives each section from its Rust signature and
  checked layout. The exporter shares one immutable source environment
  across the sections and Lean checks every certificate independently.
  The [reader checks](public_payload_proofs.mjs) include the original
  helper-read order and nominal layout refusals. Twelve late malformed
  getter cases retain stricter rejection and are tracked separately.
* The enum checks use the original fieldless discriminants, validate
  both helpers and Result observers, and challenge the source claims
  with consistent but wrong constructor bytes.
* A separate Wasm32 route checks the exact Rust input, Lean source and
  platform widths. It accepts simple decisions over fixed-width words
  and Booleans with private bytes. Both the exporter and the Core
  validator reject pointer arithmetic, storage, casts and calls.
  The ordinary slice restriction still applies to byte views.
* Signed bit operations require the closed word checker. For a complete
  method module the translator leaves primitive negations opaque.
  The worker retains that extraction, authenticates the primitive
  identities and compiles a linked module with their Lean definitions.
  The signed remainder also needs the original Charon witness. The
  [guard checks](../../aeneas_word_method_checks.mjs) cover the case
  where Rust returns None for the minimum signed integer modulo minus one.
  The pure extracted method alone would return zero.

The checks cover the selected program documents, original Rust test
vectors, generated output stability, TypeScript and the counter, byte-view
and revised application browser replays. They do not establish general extraction or JavaScript
preservation. The positional command remains an explicit experiment.
