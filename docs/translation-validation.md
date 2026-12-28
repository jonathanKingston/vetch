# JavaScript translation validation

A translation certificate checks a named export in specific generated
JavaScript against its Aeneas model. The descriptions below give the
proof obligations and test controls. Consult the logs and artifacts
from a fresh check for results on a particular revision.

The ordinary `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json` command
uses shared Core IR and Oxc. The feature-gated
`llbc-emit-js-legacy-reference` executable supplies differential data
only. The installed LLBC counter, its two other public filenames, the
Aeneas counter and the installed scanner use the same
[symbolic executor](#a-symbolic-executor-for-emitted-exports).

## Assumptions shared by every certificate

The JsCore certificates use the abstract JavaScript semantics in
[JsCore](../proof/JsCore.lean), tested against Node. Other proof families
use their own models, including the [compact scanner](shared-scanner-proof.md).
A browser interpretation requires the following assumptions.

- Standard JavaScript behaviour for function calls, lexical locals, branches,
  returns, fresh objects, ordinary data properties, and the unmodified built-ins
  the input guards use (`Number.isInteger`, `typeof`, `instanceof Uint8Array`,
  `Array.isArray`, `Object.hasOwn`, the error constructors).
- Rust, Charon and Aeneas faithfully produce the checked source model. The
  validators use the current build's model, with the stated source
  bindings and fixture-specific external definitions.
- Lean's kernel and the standard axioms reported by `#print axioms` are sound.
- The selected roots, bindings, modeled heap and checked module bytes
  match the program and inputs actually used. Rewriting the JavaScript
  requires a fresh check.

The certificates do not cover `host.mjs`, TypeScript declarations, the event
handler, DOM rendering, npm formatting, resource exhaustion in a real browser,
or hostile modification of the page environment. The page-level induction over
click events remains future work.

## Running and testing

Follow the [pinned setup](ci.md#reproduce-on-linux-x86-64) and run the
build or the integration command from the repository root.

```sh
bash tools/build.sh "$AENEAS_DIR"
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME"
```

`tools/verify.py` invokes the build itself. The unsharded build generates
and kernel-checks build-stage artifacts, including the fixture and
mutation suites. Integration also compares the installed compact scanner,
checks native and browser behavior, exercises crate certification, and
runs the [async proof example](../examples/async-proof-spike/README.md).
The async proof starts at the lowered synchronous model. Source rewriting
and host effects need separate tests. [CI](ci.md#ci-tiers) splits the work
between two runners and describes the additional `--aeneas-todo` checks.

For library crates, `tools/compile_crate.sh --certify` requests checks
of the actual shared module and records per-export results in
`OUTPUT.certified/report.json`. `--certify=require` fails on any unverified
export. Both modes use the same shared compact-control build as ordinary
crate compilation. The report includes LLBC and JavaScript digests.
A verified export does not certify its neighbors or the declarations.

### Focused feedback before checking certificates

Use the same selectors to diagnose an edit and then verify it in Lean.

```sh
python3 tools/validate.py certificate-preflight --aeneas-dir "$AENEAS_DIR" \
  --fixture OptionPredicates --fixture ByteIndex.read_byte
python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" \
  --fixture OptionPredicates --fixture ByteIndex.read_byte
```

Both commands extract fresh models, emit the selected JavaScript through
shared Core and Oxc, and exercise the same mutations. The preflight batches
the originals and edits in one Lean interpreter. It checks parsing, symbolic
execution and the applicable translation or boundary checks. A malformed
module cannot satisfy a semantic mutation check. Use `--jobs 1` to run
extraction serially. Without `--fixture`, each command selects all groups.

Preflight skips the generated source-equation proofs and translation
certificates. It cannot establish agreement, validate theorem dependencies
or produce a proof receipt. Leave `VETCH_AENEAS_FIXTURE_MANIFEST` unset
for preflight. Run `certificates` for fresh kernel checks before the full
verification run.

For single-module certificates, Lean has a budget of 200,000 heartbeats
to parse the emitted file. The limit returns to 50,000 before checking
symbolic execution and agreement. This lets the ordinary `nom` profile
use its longer identifiers without relaxing the semantic checks.

The [mutation driver](../tools/certify_aeneas_units.py) can share a Lean
import environment across edits of the same export. It first checks
the unmodified certificate. Every edit must keep the same obligations
and bind the parser to its own JavaScript. The driver checks the export
name and the location and kind of each failure. An unrelated error,
an extra diagnostic or a missing refusal fails the batch.

### Random crates against native Rust

A proof shows that code matches its specification, not that the specification
says what Rust does. Here the specifications are the Lean model of JavaScript
(fuzzed against Node by `tools/js_core_fuzz.mjs`) and the Charon/Aeneas reading
of Rust, which every certificate trusts. `tools/rust_js_differential.mjs` tests
the second end to end. It generates random crates in the subset that
[Rust support](rust-support.md) lists (`u8`, `u32`, `i32`, `u64`, `f64` and
`bool`, checked and wrapping arithmetic, `checked_*` with `Option` combinators
and closures, casts, integer `match`, payload enums, records with `&mut self`
methods, `Result` with `?`, `for`/`while` loops with `break`/`continue`, arrays,
generics and closures), compiles each one natively with `rustc` (overflow checks
on) and with Charon and `llbc-emit-js`, calls every export on edge and random
inputs in both, and requires the same value, JavaScript type and panics.

```sh
node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js \
    --seed 1 --programs 40
node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js \
    --shared-ci
node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js \
    --crate tools/fixtures/differential/closure_scalars.rs
```

For `--crate`, Charon identifies the public functions at the crate root and
their scalar signatures. The native driver links a separate Rust library
built from the same source, preserving crate attributes and keeping its
helpers separate. The [closure regression](../tools/fixtures/differential/closure_scalars.rs)
checks that whitespace, comments, a type alias and a function named
`show` do not change the inventory.

For generated crates, a disagreement is shrunk automatically (statements, items and subexpressions
are replaced while the failure persists) and printed as a small crate. A crate
the default emitter refuses also fails the run, because the generator only uses
listed constructs. `--mutants` injects plausible emitter bugs into the emitted
modules and reports how many runs catch each.

Random programs rarely reach an off-by-one guard, so each crate also gets
`--probes` (default 6) exports that apply one operation (arithmetic, a shift,
a `checked_*` or `wrapping_*` method, or a cast) straight to their parameters,
called on every combination of boundary values such as 0, 31, 32, `u32::MAX`,
`i32::MIN`, -1, -0, NaN and the float-to-int saturation edges. With these
probes, the 40 default crates catch all 19 mutations of the shared output.
Both modes load a fresh module and require matching declarations in an
isolated directory with no legacy scalar runtime.

`verify.py` runs the regression crates in `tools/fixtures/differential/`, 40
default crates, the closure regression at seed 104, the parameter shadowing
regressions at seeds 334 and 495, and the fixed `--shared-ci` profile. All 12 small `u32`/`bool` crates must match Rust with the default
shared compiler. For the explicit `--shared` binding policy, [the profile](../tools/rust_js_shared_profile.mjs) pins the required
call counts by seed and the exact refusal for each unsupported seed. A newly
supported seed needs review before moving it into the comparison set.
`verify_branching` also runs the three plain refusals with the
`--canonical-output` flag. Joined continuations must match 2,096 native
calls across those seeds and preserve writes through branches. A larger
graph must still fail before publication.
For exploratory runs, `--shared` reports refusals and requires at least one
successful shared comparison.

Random `usize` inputs stay small for portability. The
[mixed scalar regression](../tools/fixtures/differential/mixed_records.rs)
checks the upper half of a 64-bit `usize` separately. Its
[boundary tests](../tools/verify_procedures.py) also cover saturation,
negative zero, export selection, strict declarations and malformed LLBC.
These comparisons supply executable evidence. They do not certify the
generated mixed modules in Lean.

## Complete scalar units from Aeneas

Both frontends can supply a typed unit for complete Oxc module
construction. The Aeneas extractor emits a typed, indexed functional tree with a
kernel-checked source-equivalence and exact-JSON certificate. The counter unit
is checked, like the other counter builds, by the symbolic executor below. The
compiler interfaces do not assume counter names or parameter positions. See
[shared units and remaining proof obligations](../emitter/SHARED-UNITS.md) for the
precise scope.

## Scanner JavaScript translation validation

The browser package uses the shared compact-control LLBC scanner. The full
gate compares `dist/scanner.mjs` and `dist/scanner.d.mts` with independently
emitted files before the [compact replay](../tools/verify_compact_scanner.py).
This replay checks the LLBC and Aeneas modules, their 22 and 24 respective
mutations and the browser workloads on the checked bytes.

The [JsCore certificate](#the-scanner-build) checks the same installed bytes.
The symbolic executor reads the loop, byte indexing, checked increments
and returned record from the self-contained module. The historical scanner
and `scalar-add.mjs` stay in `target/legacy-reference/dist/` for comparison.

`proof/JsLoops.lean` and `proof/ScannerJs.lean` also support the
[shared scanner checks](shared-scanner-proof.md). The paths use the same
byte-at-a-time specification, `ScannerJs.scanBytes`.

### Connection to the Aeneas scanner model

`proof/ScannerValidation.lean` proves that `scanBytes` is the Aeneas model of
`src/scanner.rs`, generated by the same build. `body_spec` covers one iteration of
`MarkdownModel.scan_loop.body`. It handles the `usize` casts, the in-bounds
`Slice.index_usize`, the checked offset increment, the four byte arms and the
checked heading increment, including its `integerOverflow` failure. `loop_rel`
unfolds Aeneas's `loop` once per byte, by induction on the bytes still to read.
`model_spec` then gives, for every chunk of at most `u32::MAX` bytes and every
`u32` state, `toJs (MarkdownModel.scan chunk phase headings) =
resultValue (scanBytes ...)`. Here `toJs` maps a model result to the returned
record, a panic to a thrown exception, and divergence to a stuck evaluation.

`ScannerCheck.implements_model` uses `loop_rel` directly, so the scanner
certificate states its model theorems for the JsCore semantics (below).

### Streams and the heading count

`proof/ScannerSpec.lean` states what the scanner computes independently of the
state machine. `markers` counts `# ` at the start of an LF-delimited line by
direct recursion on the bytes. `scanBytes_count` proves that a scan adds exactly
`markers` of the bytes the incoming phase stands for plus the chunk. Phase 0 is a
line start, phase 1 a line-start `#`, and phase 2 any other partial line. The scan
panics exactly when the total exceeds `u32::MAX`. `scanChunks_flatten` shows that
scanning chunk by chunk equals scanning the concatenation. This includes a split
between `#` and the space.

`ScannerCheck.Stream` describes a caller that invokes `scan`
once per chunk and passes the returned `{ phase, headings }` to the next call.
The scanner certificate states `stream_implements_spec` and
`stream_counts_markers` for it (below).

## One JavaScript specification: JsCore

[JsCore](../proof/JsCore.lean) models a JavaScript subset used by the symbolic
executor. It includes imports and exports, functions, lexical locals,
assignments, conditionals, labelled loops, switch fall-through, calls,
returns, throws, ordinary objects, fixed dense arrays and byte views.
The concrete interpreter reads `length` and existing dense elements at
integer indices from zero to 2³² − 2. A missing slot gets stuck because
an inherited property could affect its value. Dynamic writes remain outside
the model.
Guards and any included helper modules are part of the parsed program.
[JsCoreParse](../proof/JsCoreParse.lean) checks load-time restrictions
such as duplicate parameters, invalid imports and bad jump targets. It
requires explicit statement terminators and rejects line breaks that
would change a return, throw or jump.

Unsupported executions can get **stuck**. No engine equivalence is claimed
for that outcome. The model handles integer-valued Numbers. Addition
and subtraction require a result of magnitude at most `2^53`. Products
of bounded integers model binary64 rounding. Unsigned remainder and
`Math.floor(a / b)` have restricted operand domains. Number bit operations
include `<<` and `>>>` with masked counts. BigInt addition, subtraction
and multiplication are exact. The model also handles nonnegative BigInt
XOR, remainder with a positive divisor, and shifts by counts below 64.
The checked Rust helpers enforce the result width.
JsCore also supports selected string concatenations, UTF-16 observations,
typed guards and map operations. General IEEE-754 arithmetic and arbitrary
coercions remain outside this model.

The build runs [differential checks](../tools/js_core_fuzz.mjs) against Node.

- Programs outside the parser's subset must be rejected. Examples
  include automatic semicolon insertion, loose equality, fractions,
  duplicate declarations, invalid jumps and `__proto__` keys.
- Fixed controls exercise aliasing, arrays, field writes, strings,
  bitwise operations, overflow and map state.
- 200 calls each of the shared LLBC counter, historical counter and
  reference scanner compare modeled returns and throws with Node.
- 3,000 seeded, type-directed programs exercise loops, labelled jumps,
  switches, records, byte views, guards and `scalar.mjs`. The harness
  compares each modeled answer and limits combined stuck and
  fuel-exhausted cases to 2% for this batch.

`tools/js_core_mutants.mjs` first checks the unchanged specification, then
plants 30 semantic bugs one at a time. Two edits replace the signed shift
with a zero-filling shift and truncated remainder with Euclidean remainder.
Run the complete set after changing the specification or generator.

```sh
node tools/js_core_mutants.mjs --cases 3000 --scalar dist/scalar.mjs \
  --counter dist/counter.mjs --scanner dist/scanner.mjs --scalar-add dist/scalar-add.mjs
```

Each differential detection needs a completed batch and a concrete pair
of different answers. A signal, runner failure or incomplete report fails
the check. A run that only exceeds the stuck or fuel budget is inconclusive.
The separate [scope check](../tools/fixtures/JsCoreScopeProbe.lean) compares
the locals visible after a block with Node. It also requires the outer write
to survive. The report distinguishes a detection by this check from a
difference in the ordinary function results. The normal build tests
the accounting rules and elaborates the scope probe. The full mutation
run is a separate serial check.

## A symbolic executor for emitted exports

[JsCoreSym](../proof/JsCoreSym.lean) symbolically executes a parsed export.
`symExport` takes the program, export, parameter types and fuel. It
returns a tree in [JsCoreScalar](../proof/JsCoreScalar.lean) when it can
account for the relevant guards, control flow, calls and data.

- Lexical `let` and `const` bindings can be initialized or copied.
  A mutable local can be declared before assignment. Branches can fall
  through into subsequent statements.
- Local and imported calls can be inlined. The executor recognizes checked
  arithmetic and guards by supported function shapes. Nested call arguments
  retain evaluation order.
- A symbolic heap preserves aliases for record writes and dense arrays.
  The dense fragment tracks existing literal slots. Holes, length writes,
  growth and dynamic dense indexing are outside that fragment. Literal
  computed keys are checked for duplicates and reserved prototype names.
- Labelled and unlabelled loops carry scalar state. The executor can pin
  locals that must stay unchanged, including copies through join blocks.
  It checks each iteration's end and can retry without those pins.
  A `while (true)` loop may return a common exit value built from
  pre-loop values.
- The executor follows labelled blocks, `break`, `continue` and switches
  with literal cases and fall-through.
- Byte-view guards, lengths and reads support `u32` indices. Recognized
  bounds checks can produce a panic branch. A successful in-bounds read
  yields a byte. An unchecked out-of-bounds read has no generic
  translation guarantee.

[`symExport_sound`](../proof/JsCoreSymSound.lean) relates a successful
symbolic extraction to `callExport` on modeled inputs. When `allOk`
accepts the allocated arguments, each defined tree outcome is matched
by an execution returning the corresponding value or heap object, or
throwing for a panic. When `allOk` fails, the general refusal implication
also requires `plainTys`. Records, payload objects and map tokens need
separate reasoning about their boundaries.

A fuel bound that runs out gives no result. [JsCoreMono](../proof/JsCoreMono.lean)
shows that increasing fuel preserves a completed interpreter result.
The theorems state that some finite fuel suffices for covered outcomes.
They give no resource guarantee for a browser.

`Tree.canon` puts trees in a normal form (comparisons face one way, a checked
operation returned at once is a leaf) and preserves their meaning, so a
certificate can compare the computed tree with the one Aeneas exported by
`decide`. `proof/AeneasJsCoreScalar.lean` reads an `AeneasScalar.Tree` as a
scalar tree.

[AeneasJsCoreSound](../proof/AeneasJsCoreSound.lean) proves the `tree_sound`
and `export_sound` results for this initial scalar reading. `toTree` checks
syntax. A missing parameter or a sum of two Booleans may pass that check
but evaluate to `.fail .undef`. The theorems relate returned values and
covered failures on `u32` and Boolean arguments of the right types.
`export_agrees_u32` and `export_spec_u32` connect the reading to the
build's `source_eq` theorem.

This particular reading covers branches, explicit panics and checked
`u32` addition and subtraction. The [generic checker](#any-aeneas-unit-the-generic-driver)
below handles a wider fragment, including selected records, enums, loops
and calls.

### The counter builds

[CounterSpec](../proof/CounterSpec.lean) uses `Computes program path name`
to connect each export to the tree for `CounterModel.update_count`.
The model proofs `update_count_total` and `update_mut_eq` establish
totality and agreement with `CounterModel.update_mut`.
[ValidateCounterJsMain](../proof/ValidateCounterJsMain.lean) generates
one certificate for each of four modules.

| Build | Certificate | Modules |
| --- | --- | --- |
| Browser counter | `CounterArtifact.lean` | `counter.mjs` |
| Browser counter alias | `CoreCounterArtifact.lean` | `counter-core.mjs` |
| Aeneas scalar unit | `AeneasCounterArtifact.lean` | `counter-aeneas.mjs` |
| Shared LLBC unit | `SharedLlbcCounterArtifact.lean` | `counter-shared-llbc.mjs` |

Each certificate reads its own file in `dist/`. The installer publishes the
shared LLBC pair under all three LLBC names. Both build shards mirror the
browser paths in a private directory so Lean can check each named file before
publication. The historical modules stay separate for differential testing.

The [two-root manifest](../shared-llbc-counter.json) selects `update_count` and
`update_mut` independently. The build emits the module twice. The full gate
compares both JavaScript and declarations with the native differential replay.
The earlier one-root alias fixture stays separate.

The counter and scanner certificates use [JsCore.Reflect](../proof/JsCore/Reflect.lean)
to quote each parsed module once. The kernel checks that the characters
match the file contents and proves `parseProgramChars modules = some program`
for that exact syntax tree. Each `Computes` claim then uses the quoted tree
without evaluating the parser again. [JsCoreDecide](../proof/JsCoreDecide.lean)
submits the same proof term as `decide +kernel` and reports the kernel
error directly, avoiding another evaluation to format a failed check.

For edits that reach the kernel, the harness requires a successful parser
proof with the standard axiom list. A stale file must fail at `bytes_match0`.
A semantic edit must fail at a `Computes` claim. The LLBC, Core, shared LLBC
and scanner suites run one case at a time. The Aeneas counter suite uses up
to three workers. A timeout, process failure or resource error invalidates
the run.

The generated statements cover both names.

- `bytes_match0`, `characters_match0` and `parses` connect the checked
  file to the parsed program.
- `update_computes` and `update_mut_computes` relate the symbolic
  execution of both exports to the Aeneas tree.
- `update_implements_model` and `update_mut_implements_model` give the
  model result on every `u32` and Boolean pair.
- `update_rejects` and `update_mut_rejects` require a throw on modeled
  inputs failing the argument checks.
- `update_mut_bounded` carries the Aeneas bound to the export. An input
  count at most 10 gives an output count at most 10.

`tools/test_counter_validation.py` mutates each build (14, 11, 12 and 10 edits
in table order, plus trailing code and a duplicated module per build). All
three LLBC suites also change the file after generation and require the
exact-byte theorem to fail. The edits exercise arithmetic, comparisons,
bounds, branches, argument order, record writes and aliases, callees, guards,
an unresolved import, inline helpers, newline-sensitive returns and extra
statements. The LLBC tests distinguish parser failures from false symbolic
execution claims. Exporting `update` under the name `update_mut` is accepted
because both compute the same function.

### The wider reading

`proof/AeneasJsCoreRead.lean` reads more of an Aeneas tree. `readT` keeps an
environment from each Aeneas local to a JsCore expression. A pure `let` (a
cast, a slice length, a copied value) is substituted where it is used, so the
reading matches emitted code that inlines such steps. Effectful steps (checked
`u32` arithmetic, a byte read) become JavaScript locals. The reading also
covers `u8` and `usize` values, value-preserving casts to `u32` or `usize`,
byte literals and reads, slice lengths and the `<=` and `>=` comparisons.

`readT_sound` is proved once for every tree. Under `Enc`, a number is
the same JavaScript number, and a byte slice is a reference to a heap cell
holding the same bytes. `export_sound` and `export_agrees_u32` take `u32`,
Boolean and byte-slice arguments of at most `u32::MAX` bytes. A Rust panic is a
JavaScript throw, except an out-of-bounds read. JsCore, like JavaScript, has no
checked index, so there the certificate claims nothing, and emitted code must
guard the read itself. `AeneasJsCoreCalls.evalCalls_eq_read` carries the
theorem to multi-function units.

The generic driver now uses the checker below instead of this reading.

### Loops, records and calls: the checker

`proof/AeneasJsCoreCheck.lean` relates an Aeneas tree to the tree the executor
reads from an export, instead of computing one from the other. `chkT` walks
both trees together, keeping an environment from each Aeneas local to a JsCore
expression or record. It compares expressions up to `SExpr.canon`, which keeps
their value (`canon_eval`), so `a > b` matches `b < a`. It covers the reading
above and additional cases.

- records, record fields and record results (returned as a fresh object with
  the record's field names, given by the unit), including records of records.
- Aeneas loops (`continue` and `done`) against JsCore loops (`next` and
  `exit`), including a loop in a called function that the emitter inlines.
- JavaScript `+` for a checked Rust addition `a + 1`, where the code has just
  compared `a` below another number (as in a loop guard `offset < len`). That
  bounds `a` below `u32::MAX`, so the addition cannot overflow. `chkT` carries
  these facts (`newFacts`, `plusOk`) and `facts_branch` proves them.
- Any other JavaScript `+` for a checked addition only when the table says
  `lax`. Then overflow is not claimed to throw, because `+` does not check.
- a JavaScript branch with the opposite condition and the arms swapped
  (`if (!(c)) { no } else { yes }`), and a JavaScript bounds check
  `i >= 0xffffffff` that a fact already rules out (because `i` was compared
  below the length of a byte array, which is at most `u32::MAX`). `skipJ_eval`
  proves that skipping such a check does not change the tree's value.

`chkT_sound` is proved once, by fixpoint induction on the Aeneas loop
(`AeneasLoop.loop_pc`, partial correctness, so no termination measure is
needed) and with the fact that more fuel never changes a JsCore outcome that
is not stuck (`JsCoreScalarFuel.evalT_fuel`). `export_agrees` says that when the model returns `r`, the export
returns the encoding of `r` (`Returns`). When it panics with an error that
`Claim` covers, the export throws. `Claim` excludes undefined behaviour,
out-of-bounds reads, and overflow when `lax` is set.

### Bounded byte views on a 32-bit target

The opt-in `--bounded-byte-slices32` exporter accepts a small read-only
subset with a 32-bit Rust target and a 64-bit Lean kernel. The usual
`--source-target64` option still requires a 64-bit source. Both keep the
observed widths, LLBC identity and Lean module bytes in the source binding.
The Rust consumer requires `--bounded-byte-slices32` or
`--bounded-byte-slices64` to request the bounded representation.

At least one export takes a byte slice. The 64-bit mode also admits
fixed-width scalar companions in that same unit. The 32-bit mode still
requires a slice on every function. No `usize` crosses the public boundary or enters arithmetic. The backend
checks the origins of offsets and the word arguments of private calls,
following every incoming edge of loop parameters. A length read or a byte
getter cannot justify treating an arbitrary value as a trusted offset.
`AeneasByteSlices.bounded_read_agrees` shows that reducing the length
and index modulo either width gives the same guarded lookup for bounded
views and offsets. This fact is conditional on the bounds. It gives no
general equivalence between targets.

The ordinary profile reads the live length again immediately before the
element access. Only the explicit `--reuse-byte-guards` profile permits
reuse of a leading loop comparison on the same slice and offset with an
immediate checked increment. Arithmetic before the comparison or a read
from a different slice keeps the second observation. The scanner packages
exercise both schedules. If a getter reports lengths 2, 2, 0, the ordinary
profile throws before reading element zero. The reused guard permits the
read. Both observable outcomes are tested against the corresponding
reference profile.

`chkByteGuard` requires the same slice and index in the check and access,
and a panic on the out-of-range branch. For the direct indexed export,
`proof/AeneasBoundedIndex.lean` proves a separate throw result for all
`u32` offsets at or beyond the input length using the parsed compact
module. The generic `Claim` retains its existing domain. Getter effects,
exception identity, Charon and Aeneas extraction, native JavaScript and
the ordinary uncompressed build are outside this extra theorem.
`tools/aeneas_bounded_bytes.mjs` runs both builds, the source and compact
byte certificates, negative controls, native histories and strict
declaration checks. Chromium checks the same emitted artifacts.

The bounded-byte suite uses the staged generator with `--reflect-program`
for strict closed-call certificates. It quotes one standalone module and
requires a kernel proof that the exact file parses to that program. The
four exports in the guard-order example share this syntax tree. Ordinary
and direct-kernel proofs remain separate. Each edited module needs its own
parser proof before a failed translation counts as a successful control.

The synthetic `guard-body-use` case inserts a temporary before a loop test
and consumes it in the body. Its two added assignments have only a
`kind` field. The historical readable emitter still consumes that original input.
The [Aeneas test](../tools/aeneas_guard_body.mjs) supplies two fresh IDs,
the enclosing loop span and empty comment lists in a separate copy.
It erases those additions and checks equality with the original document
before using the copy. The extraction and compact byte certificates bind
the annotated input. This test compares the reference and compact
Aeneas output on 4,247 histories. The empty input preserves the initial
count, an ordinary byte sets it to nine and a heading can increment it to
ten. The JavaScript mutation changes the nine in that increment. This
fixture has no native Rust oracle of its own. The original scanner keeps
its native comparisons, proof inputs and size limits.

In `tools/guard_order.rs`, the final unsuccessful loop test still increments
the tick counter. A different loop has two exits that return different
offsets. The compact emitter assigns the computed scalar to a carried
slot before breaking out of the loop. The checker validates each exit
against its own Rust expression and the continuation against the result
slot. `evalAll_exit` proves that the computed value occupies that slot and
the remaining slots keep their original values. Mutating the result at
either exit must fail at that export's translation claim.

The `GuardSlices` checks use a separate 64-bit LLBC extraction for each
of `guard_order` and `other_slice`. The shared backend traces arguments
through each loop back edge to find the first changing slot. This includes
the tick count, which starts as a function parameter. The kernel rejects
edits that lose the final increment or read from the wrong slice.
The proofs assume lengths at most `u32::MAX`. They cover successful
results, overflow and invalid argument rejection. As elsewhere,
`Claim` excludes `arrayOutOfBounds`. The [native checks](../tools/guard_order_cases.mjs)
exercise a short second slice and the order of observable reads.

### Any Aeneas unit: the generic driver

[ValidateAeneasJsMain](../proof/ValidateAeneasJsMain.lean) reads a source
artifact with `source_eq`, a unit JSON file, a manifest and the emitted
JavaScript modules. The source tree comes from Aeneas even when the
emitted JavaScript comes directly from LLBC. A table `tab` records layout
names, views, inlined callees and the `lax` setting. For a multi-function
unit, `fns_ok` ties the callees to their source equations.

The generic parameter reader recognizes `u8`, `u32`, `u64`, Boolean,
`i32`, borrowed text, byte slices and selected records and payload enums.
The body, result encoding and guards must also be supported. Byte-slice
arguments have a `u32::MAX` length bound. Borrowed text has a separate
UTF-16 length hypothesis. A successful ordinary proof supplies these
claims.

- `_computes` extracts a tree from the checked bytes.
- `_checks` uses `chkTop` or `chkTopK` to relate it to the source tree.
- `_agrees` uses `source_eq` to derive a related execution result or a
  throw on a failure covered by `Claim tab.lax`.
- `_rejects` covers modeled inputs failing `allOk` on the plain scalar
  and byte-slice path. The `chkTopK` generator skips this claim for
  record, payload, signed and borrowed-text parameters.

Moves, field operations and maps can use specialized proof generators.
Some include additional rejection or aliasing theorems. An unhandled
export can remain unverified even if its containing module parses.
The fixture harness requires the expected theorem names for each
selected export.

The build runs the driver on `counter-aeneas.mjs`, giving
`GenericAeneasCounter.lean`, and on the shared LLBC `scanner.mjs` against
the unit Aeneas exports for `src/scanner.rs`, giving
`GenericAeneasScanner.lean` in the staging folder. The scanner uses the
same checked helper for both increments. The certificate has `lax` off
and claims that heading-count overflow throws.
`tools/test_scanner_overflow_claim.py` replaces the checked heading add with
`headings += 1` and requires the kernel to refute `_checks`. The driver's
`--lax` flag accepts it, with no overflow claim.
`tools/test_aeneas_generic.py` applies the counter suite's 12 edits, plus
trailing and duplicated code. Each must be refused by the parser or by the
kernel refuting `_computes` or `_checks`.

The build also certifies the compact-control Aeneas route. It builds the
`backend-js/compact-control` emitter, emits the same scanner unit with
it (the module `tools/verify_compact_scanner.py` pins and runs in Chromium)
and runs the driver on that module, giving `GenericCompactScanner.lean`. The
module is a `while (true)` loop that returns its result, with an index guard
before each byte read, a checked-add helper `$s` and records passed as arrays,
and it needs no proof specific to that emitter. Its `lax` is off, so heading
and offset overflow are claimed to throw.
`tools/test_compact_scanner_certificate.py` applies 11 edits to it (each
checked add made plain, changed byte literals and phase updates, the index
guard one short, a wrong loop bound, swapped results or record fields, and a
dropped entry guard) and requires the kernel to refute each certificate.

[The fixture harness](../tools/certify_aeneas_units.py) applies this process
to the `Loops` group, including `rotate`, `flip`, `classify`, `record`
and `calls`. Its edits target branch polarity, loop bounds, constants,
state updates and record fields. The checker uses four related rules.

- a function whose body is a call checks as `let x = call; return x`.
- a value chosen by a branch (`let x = if c { a } else { b }; rest`) checks
  against JavaScript that runs the rest in each arm.
- `x === false` reads as `!x`. Both are stuck unless `x` is a Boolean.
- a call to a helper whose tree is one return or one checked `+` or `-`,
  which the emitter inlines, checks as that step with the call's arguments
  in place of the helper's parameters (`chkLeafB`). The certificate's
  `fns_ok` ties the helper's name to its tree.

It also compiles `tools/llbc_optional_scalar_fixture.rs` and certifies
`read`, `wrap` and `either`, which pass Rust `Option<u32>` and `Option<bool>`
values. The emitters print `None` as `null` and `Some(x)` as a fresh
`{ ["value"]: x }`, and the export returns that object or `null`. Several checks account for this encoding.

- the JsCore parser reads `o["key"]` as `o.key` when `key` is a plain name,
  as JavaScript does.
- the executor tracks `null`, and decides `x === null` and `x !== null`
  where `x` is known to be `null` or an object on the current path. It then
  runs only the arm that is taken, so a read of `x["value"]` on the dead arm
  is never looked at.
- an inlined helper may branch (`if present { Some(v) } else { None }`).
  The caller's rest is checked in each arm.
- the checker knows on each path whether an Aeneas local is `None` or
  `Some(s)`, and checks `match` on it as the arm that is taken.
- an export returns JavaScript `null` for `None` and a fresh object whose
  only field `value` holds `x` for `Some(x)` (`Returns`).

The edits for these modules flip a `null` test, rename the `value` field, and
return an object where the code returned `null`.

`tools/aeneas_byte_matches_fixture.rs` gives `boundary`, `grouped`,
`returning` and `looping`, whose parameters or results are Rust `u8`. Their
entry guard returns its argument (`const x = checkU8(v)`), so `checkGuards`
reads that statement as the guard followed by `const x = v`
(`guards_run`). The name `x` must not be bound already. A `u8` is a number in
`u32` range, so the executor needs nothing else, and `Ty.u8` admits exactly
the integers 0 to 255. The edit for these modules widens the guard to 256.
`local` casts with `raw as u8`, which the emitter prints as a helper
returning `value % 256`. JsCore parses `%` with tighter binding than `+` and `-`.
The executor reads `x % m` for a positive literal `m` as
`SExpr.rem`, and the checker reads Aeneas `cast u8` as `% 256`
(`cast_u8_u32_val`, `cast_u8_u8_val`). The edit for these modules casts with
`% 255` instead.

`tools/llbc_fieldless_enum_fixture.rs` gives `empty_filter`, `owned_zero` and
`refuse_drop`, which return a field-less enum (and `zero`, which returns its
discriminant as a `u32`). The emitters print a field-less enum as its
discriminant, so `Enc` relates `enumeration id x` to the number `x`, the
checker reads `enum_literal` as that literal, and `Returns` says the call
returns it. A separate `EnumMatches` group covers enum matches and
discriminant reads with `--scalar-enum-match`. `accepts_filter` remains
outside these registrations.

`tools/aeneas_nested_record_fixture.rs` gives `pair` and `choose`, which
return a record whose fields are records. The emitter builds nested arrays and
converts them with one `recordObject` helper per record type. The executor
follows a call in an object field (`symRhs`), and when a returned object has
object fields it returns `Tree.obj`, a tree of `RExpr` fields
(`objFields`). `symExport_sound` says the call returns objects in the final
heap matching it (`RValAt`). The checker reads nested record literals
(`readN`, `Ent.nested`) and `nOk` compares them field by field against the
table's names. `Returns` now says a record result is an object whose record
fields are objects in turn (`RecAt`). The edits for these modules rename an
outer field and convert the wrong inner record.

`snapshot` in the loop fixture puts the record returned by a looping helper
inside a record literal. `readN` also reads a local that holds a record
(`readLocalN`), and an inlined callee may now call a loop callee before it
returns (`chkLeafB` on `bind (call f) rest`, matched against the JavaScript
loop through the same `Callee` as the caller's own loop calls). The inlined
call's value is the callee's last local (`afterCall`). Loops whose state holds
records (`complex`, `multi`) are not read yet.

`dispatch` in the same enum fixture matches on a field-less enum. The exporter
writes `match_enum` into a plain scalar unit only when asked
(`--scalar-enum-match`), and only the compact-control build of the emitter admits it there
(`backend_js::COMPACT_CONTROL`). The emitter prints the match as a chain of
`===` tests on the discriminant whose last arm has no test. `chkArms` checks
the arms in order against that chain (`chkArms_sound`). Aeneas takes the first
arm whose tag is the discriminant, and an unmatched tag is `undef`, which is not
claimed, so the untested last arm needs no exhaustiveness argument. The edit
for this module changes an arm's result.

`code`, `owned_method`, `owned_free` and `borrowed_owned` (same flag) read an
enum's discriminant (`e as u32`, `enum_tag`) or pass an enum to a helper. The
checker reads `enum_tag` as its operand, since `Enc` already makes the enum its
discriminant. An inlined helper may now match on an enum (`chkLeafArms`, the
`chkArms` chain with the caller's rest after each arm, or the arm the
JavaScript already took when the subject is known). A helper taking an enum
decodes its argument with the private enum decoder, so the exporter proves its
`call_ok` (every argument list fails or runs the helper's tree) as it does for
payload enums. The edits change the `u32::MAX` discriminant and drop a join
`break`. Enum parameters at the export boundary (`accepts_filter`) are still
refused by the emitter.

The standard generator wraps closed translation decisions in `kernelOnly`
to avoid repeating the rejected computation when formatting an error.
The fixture suite selects the [direct kernel path](../proof/JsCoreDecide.lean)
described below.

The `Unsigned` group in [aeneas_unsigned_fixture.rs](../tools/aeneas_unsigned_fixture.rs)
covers `u8` identity, constants, widening and narrowing casts, comparisons,
a call and a record with a byte field. Its negative controls target a
`u8` shift (historically named `unsupported_add`), `usize` and `i32`
in this exporter profile. The shared LLBC `U8Ops` group separately
checks addition, subtraction, multiplication, division and remainder.

Four `&[u8]` exports in `tools/aeneas_literal_bytes.rs` index the slice at
0, 1, 4294967294 and 4294967295. The driver supplies the original LLBC and
Lean source alongside the checked 64-bit target header. In compact control
mode an adjacent u32 literal widened to usize needs just a live length
comparison before the read. Other indices retain their existing checks.

`chkByteGuard` checks that the comparison and the read use the same view
and index. The ordinary agreement claim excludes array bounds failures.
For these exports the certificate also checks the original literal index
and proves `_short` on the parsed JS. For every byte list whose length is at
most that index, the call throws. The extra claim matters even when there
is no admissible in-bounds index, as at `u32::MAX`. Mutations change the
literal, drop the guard, change the comparison at equality and substitute
a different read index. The last three must refute the guard theorem.
The proof uses the JsCore byte-list model. Getter timing and exception
identity on live JS views are separate runtime tests.

The other two functions in that fixture select a literal slot from a
fresh private u32 array. Compact control emits an ordinal read only for
an in-bounds widened literal next to the matching constructor. It retains
the evaluation of every element. `chkArrayRet_sound` relates the original
evaluation of all elements to the selected expression. The mutations
change the ordinal and the contents of the array separately. A dynamic
index or a slot outside the array keeps the ordinary checked path.

`captured` and `nested` return Rust's `()`, which the emitters print as
`undefined` (`void 0`). `SExpr.undef` lets a tree return it, `Enc` relates
`()` to `undefined`, and `Returns` says the call returns `undefined`. The edit
for these modules returns `0` in its place.

`guarded` panics in the loop body through `assert!`-style checks, which the
emitter joins in a labelled block (`$join: { ... break $join; }`). JsCore has
the labelled block as `Stmt.labeled`. A `break` may name that block,
a `continue` cannot, and the label must be fresh. The fuzzer compares
the valid forms with Node and requires the invalid forms to fail.
The join's slot copies are pinned, so the
JavaScript loop carries the same state as the Aeneas one. The checker relates
a failed `assert!` (`assertFail`) to a JavaScript throw, in `chkT`, `chkS` and
`chkB`, and a bound `panic` to a throw in `chkB`. The edit for these modules
drops the first `break` out of a join, so the code falls into the next check.

`tools/aeneas_result_fixture.rs` gives `or_zero`, `code` and `either`, which
match on a Rust `Result<u32, u8>` or `Result<bool, bool>` built by a helper.
The Aeneas model has `Scalar.result`, `Value.resOk`/`resErr`, `resultOk` and
`resultErr` expressions and a `matchResult` tree whose arms bind the payload
as the next local. The exporter reads `Ok`, `Err` and two-armed `match`es on
them, and the source certificate splits each `Result` the source binds
(`scalar_result_finish`). The ordinary scalar exporter refuses Result
parameters, record fields and loop states. The emitter prints a private result as `[true, x]` or `[false, e]`,
tests `r[0]` and reads the payload as `r[1]`. On each path the executor knows
which array an inlined helper returned, so it reads `r[0]` as a literal and
`!true`/`!false` as literals too (`litBool`), and runs only the taken arm. The
checker knows whether a local is `Ok(s)` or `Err(s)` and checks `match` as the
arm taken. The edits for these modules make an `Ok` an `Err`, invert the
`r[0]` test, and read the tag where the payload is. The generic checker
certifies these internal helpers and their scalar exports.

The opt-in `--option-results`, `--result-inputs` and `--text-results` modes
reuse this Result model and byte encoding. They require their own source
envelopes and boundary checks as described in
[Shared conformance](../emitter/SHARED-CONFORMANCE.md#scalar-option-inputs-returning-rust-result-data).
For live inputs, the Charon body also identifies the actual reads. The
Lean source, callee and document proofs for these modes do not establish
equivalence for arbitrary JavaScript getters.

The `Try` fixture (`tools/aeneas_try_fixture.rs`) certifies Rust's `?` on
`Result<T, E>`. Aeneas writes `r?` as `branch r` matched on `Continue`/`Break`
and `from_residual` with the identity `From`. The exporter reads that as a
match on `r` whose `Err` arm returns `Err(e)`, and the source certificate
proves the two agree. Helpers that use `?` call other helpers, so the checker
inlines calls inside inlined helpers (`chkLeafB` takes the call checker `sub`,
proved sound by `leafAt_sound`, at most eight calls deep) and checks any bound
step whose last local feeds the rest (`afterCall`). An extra edit makes the
early `Err` return an `Ok`.

The `Unwrap` fixture certifies `unwrap`, `expect` and `unwrap_or` on a
`Result` (`parse_unwrap`, `parse_expect`, `parse_or` in `tools/unwrap.rs`).
The exporter reads `r.unwrap()` and `r.expect(..)` as a match on `r` whose
`Ok` arm runs the rest with the payload and whose `Err` arm panics, and
`r.unwrap_or(d)` as a match returning the payload or `d`.

`recover` in `tools/result_try.rs` (fixture `ResultTry`) matches a
`Result` and then a literal inside the `Ok` arm. The printer writes 1000 as
`1e3`, so the JsCore parser accepts an unsigned decimal exponent of at most
two digits, still bounded by `2^53`. Signed and fractional exponents stay
rejected (`tools/js_core_fuzz.mjs`). An extra edit bumps the exponent.

`checked_sub` and `chain` return a `Result` across the export boundary. The
emitter exports such a function through Core's canonical packer, as the LLBC
payload path does. The caller sees `{ ok: { value: x }, err: null }` or
`{ ok: null, err: { value: e } }`. The executor reads a `null` field of a
returned record (`objFields`), the checker accepts that shape for `Ok(s)` and
`Err(s)` (`okPacked`, `errPacked`), and `Returns` states it for `resOk` and
`resErr`. An extra edit renames the `ok` key.

`tools/try_from_enum.rs` gives `classify`, which matches the
`Result<Mode, ()>` from `Mode::try_from` and then the field-less enum inside
it. Result arms may also carry a field-less enum or unit. The exporter admits
those payloads, the emitter lowers them as Core `Enum` and `Unit` result
payloads (the enum is its discriminant, unit is `void 0`), and the checker
needs nothing new. A function whose whole body is an `assert!` now exports as
a branch to `assertFail`.

`remapped` in the same fixture has a `try_from` that calls a second helper
(`check_rejection`, an `assert!`) before it returns. An inlined callee may
call another through `chkLeafB`'s call checker `sub`. Inlined callees
may also end in `panic` or a failed `assert!`. The
edit for this module changes the rejected code.

Payload enums (`enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }`)
are read with `--scalar-enum-match` inside a unit as a record. Its `tag` field
holds the variant index and each variant field gets its own slot
(`Circle_0`, `Rect_0`, `Rect_1`). Unused slots hold 0 or `false`. A
constructor is a record literal and a `match` is a chain of `tag ===` tests
whose arms read the variant's slots. The certificate encodes the enum by
constructor, decodes it exactly (`decodePayloadN_sound`), and splits source
values by constructor (`scalar_payload_finish`). Payload enum fields may be
`u32`, `u8` or `bool`. The boundary support below is narrower. Neither
nested payloads inside options, vectors or results nor payload loop state
is covered by these proofs. In the checker, `penv` is a list of `Ent`.
`readNode` reads a field of a record
parameter or local (also a field of a field), and call arguments are read
with `readR`, so a helper can take a record (`size(&t.shape)` in
`tagged_size`). The edits for this module read another slot and change a tag.

A root may return a payload enum. The public encoding is
`{ $tag: "Variant", field: value }` (`{ $tag: "Circle", _0: r }`,
`{ $tag: "Rect", w, h }`, `{ $tag: "Empty" }`). The unit JSON has no Rust
field names, so `payload_views` in the manifest lists the variants in
declaration order with their field names. Variant `V`'s field
`i` reads the record slot named `V_i`. `certify_aeneas_units.py` makes the
views from the LLBC's enum declaration. The emitter (`with_payload_views`)
and the driver read the same views, and the certificate's `tab.views` holds
them. The emitter prints a chain of `record[0] === k` tests, each returning
the object for variant `k`, the last with no test. The symbolic executor
decides `r[0] === k` when the tag is a literal on that path, and the checker
then takes the matching Aeneas arm (`litC`, in `chkT` and `chkLeafB`).
`retOk` accepts the object when its `$tag` names the variant the literal tag
selects and its fields read that variant's slots. `Returns` says so with
`PayAt`. Like export names, the supplied views form part of the claim. A
wrong view could therefore specify the wrong result. The edits for
`shape` rename the variant or a field, move
a field's slot and change the tag tested.

A root may take a plain record of `u32` and `bool` fields (`tools/record_params.rs`).
JavaScript passes it as an object of its named fields, such as `{ w: 3, h: 4 }`.
The compact emitter guards each field in
order (`checkU32(argument["w"])`, `checkBool(argument["open"])`) and passes
`[argument["w"], argument["h"]]` as the private record. In JsCore the
parameter has type `Ty.obj` of its fields. The executor accepts the guards
(`fieldGuards`) and reads a property of the argument as `SExpr.pfield i k`,
which evaluates to that property of the argument object. The checker's entry
for the parameter is a record of those properties (`paramEntsK`), so Aeneas
`field id k (param i)` and the JavaScript read meet in the same `SExpr`.
`export_agrees_k` uses `inputK` to encode the arguments. A record
is an object keyed by the record's field names from `tab.names`. A record
argument of the wrong shape is not yet claimed to throw (the certificate has
no `_rejects` theorem for such exports), and objects with getters are outside
the JsCore model. The emitter reads each property twice. The edits for this
module swap the copied fields, drop a field guard and rename a guarded key.

A root may also take a payload enum of `u32` and `bool` fields (`perimeter`
and `reshape` in `tools/payload_enum.rs`), with an encoding such as
`{ $tag: "Rect", w: 3, h: 4 }`. The compact emitter tests the tag against each
variant in turn (`argument["$tag"] === "Rect"`), guards that variant's fields
and passes the private record `[1, 0, argument["w"], argument["h"]]`, whose
unused slots hold their defaults. An unknown tag throws. In JsCore the
parameter has type `Ty.pay` of its variants. The executor reads each tag
test as a branch on `SExpr.tagIs i name` and, in each arm, refines the
argument to the variant's object (`refineS`, `tag_sim`). The checker peels
those branches (`chkDisp`). In the arm for variant `n` the parameter's entry
is `payEnt`, the record whose tag is `n`'s index, whose used slots are the
argument's properties and whose other slots are `tab.defaults`. Arms for no
remaining variant are unreachable. `GoodP` states what the exporter's
`encodeRecord` gives (the tag in slot 0, fields of their slot's type,
defaults elsewhere), and the certificate proves it per constructor. The edits
rename a tested variant, pass another variant's tag and swap two copied
fields. Wrong payload arguments have no general rejection theorem here.
The nested dispatch in `pair` stays outside the registered fixtures because
of the proof's memory cost. These registrations do not cover records
holding payload enums or loops carrying payloads.

Use the focused [certificate command](ci.md#fast-development-feedback-and-timings)
with `--fixture Results` for that group or `--fixture Fields` for the
[arithmetic fixture](../tools/aeneas_field_arithmetic.rs) with two `u32`
fields, one export at a time.
The [browser fixture](../tools/aeneas_field_arithmetic.mjs) separately certifies
the module with all five exports, including its scalar companion. Its export
list deliberately reverses the source order. Each theorem uses the source
index selected by the public name. A trailing space in a copy must fail
`bytes_match0` even though the parsed program would behave identically.

[RecordEntry](../proof/JsCoreRecordEntry.lean) follows calls from the public
wrapper. It checks the exact decoder, operand reads, arithmetic helper and
return path. The guard tests both own properties and checks each observed
word. Reversing the operands must fail even for addition, where testing
only the sum of two stable numbers would miss the change.
[AeneasJsCoreFields](../proof/AeneasJsCoreFields.lean) connects execution to
the extracted function's source equation, including overflow and underflow.
The positive theorem uses ordinary records built from the two source fields.
A separate theorem checks the resolved two-argument wrapper when both
arguments refer to the very same heap object. Another theorem covers
rejected JsCore inputs. An accessor can change a
value between reads or throw. Those effects remain outside the stable
source theorem and have separate runtime checks.

#### Direct live field reads

Use `--only Projections` for the [by-value and borrowed
reads](../tools/aeneas_word_projection.rs). Each live wrapper decodes a flat
record of two `u32` fields and passes the same object to a unary worker.
The [projection checker](../proof/JsCoreRecordChoice.lean) resolves the
export, decoder, worker and observer and checks their bodies. It verifies
the selected key and the returned value. Substituting the other field,
rejecting zero, changing the receiver, replacing the result with zero or
skipping the decoder must fail the boundary theorem for each export.

The [agreement proof](../proof/AeneasJsCorePaths.lean) uses the extracted
source equation on stable own data properties. The successful call leaves
the modeled heap unchanged. A second theorem covers arguments rejected
by the two-field JsCore guard. The ordinary record argument proof remains
separate. Changing getters, reentry and exception identity require runtime
comparisons.

#### Conditional and nested field reads

Use `--fixture Paths` for the [four single exports](../tools/aeneas_field_paths.rs).
The [browser check](../tools/aeneas_field_paths.mjs) also certifies the
reordered four-export module and rejects stale bytes. Both forms use
the record IDs in the actual source document. For example, the child
can be declared first in the combined module and second when extracted
from a nested read alone.

The [conditional checker](../proof/JsCoreRecordChoice.lean) resolves the
Boolean guard, both branch targets and their property reads. The
[nested checker](../proof/JsCoreRecordPaths.lean) follows both parent
observations, their selected words and the checked operator. Its
[decoder proof](../proof/JsCorePathGuard.lean) covers missing properties
and invalid children. The [source bridge](../proof/AeneasJsCorePaths.lean)
relates each result to the extracted source equation for stable data
properties. The live tests separately exercise replacement children,
shared objects and thrown getters.

#### Live record stores

The [store fixture](../tools/aeneas_field_stores.mjs) checks the seven-export
module used by the browser and a separate series of single-export modules.
The latter also include three by-value controls. The driver reads the
actual source document and emitted module and generates claims checked by
Lean. A trailing space in the module invalidates the byte claim even if
the token stream is unchanged. The [parser](../proof/JsCoreParse.lean) builds
the token list in reverse for kernel reduction. Its theorem
`tokenizeChars_eq_array` proves equality with the forward array accumulator
on every character list, including lexical failures and newline flags.

[StoreEntry](../proof/JsCoreStoreEntry.lean) and
[StoreWorker](../proof/JsCoreStoreWorker.lean) check public binding resolution,
the wrapper, guards, projections, assignments and return order against
the parsed program. [StoreStable](../proof/JsCoreStoreStable.lean) proves
the final JsCore heap and return value on ordinary records. The generated
claims connect the extracted pure result to that run. The copy worker
also has a same-reference case. There are separate theorems for invalid
JsCore inputs and [read-only returns](../proof/JsCoreRecordReturn.lean).
A direct record transfer returns the original heap reference and leaves
the heap unchanged. The fresh construction theorem checks allocation of
a distinct returned record. An extra read observed through a proxy can
distinguish these operations even if their stable field values agree.

The original Rust loan and effect order come from a separately checked
Charon witness. The Aeneas result alone loses that information. The
[effect model](../proof/LiveRecordUpdates.lean) assumes the checked schedule.
It describes the surviving writes when a getter or setter fails. Native
JavaScript accessors, proxy traps, the Rust witness checker and extraction
remain outside the stable JsCore theorem.

#### The default emitter

The [fixture harness](../tools/certify_aeneas_units.py) uses the shared
backend with `backend-js/compact-control` for both groups of local
fixtures. The names in [the registration report](../tools/proof_coverage.py)
identify their inputs.

- `default` groups in `DEFAULT_EMITTER` use `llbc-emit-js` without a
  mode switch. Charon starts from the selected root and its dependencies
  using `--start-from`. Most groups generate one module per export.
  The shared scalar output contains the relevant Oxc-built arithmetic and
  guards. This path does not import the historical `scalar.mjs`.
- `compact` groups use `scalar-unit-emit aeneas` on the source tree and
  manifest, with any explicit boundary flags the group needs.
- [Registry fixtures](#registry-fixtures) reuse the native comparison's
  combined LLBC and JavaScript. They are separate from the local ledger.

The [signed word checks](../tools/certify_signed.py) use one extraction
and one emitted module per selection. They prove agreement on all typed
32-bit inputs for signed AND, OR, XOR, equality and casts between `u32`
and `i32`. Each proof also checks the input guards in the JsCore model.
The checker parses a separate changed copy for each export and proves a
wrong result at a concrete input. Native boundary tests cover negative zero
and other JS values outside the Lean input model.

For LLBC groups, Aeneas normally translates the whole source fixture once.
`PER_EXPORT_AENEAS` groups feed the same selected extraction to both
Aeneas and JavaScript emission. This avoids unrelated declarations that
Aeneas cannot translate. Checking a selected graph does not certify an
different module produced from the same crate, including one built
without compact control flow.

`DefaultLoops` exercises rotated state, a negated flag, dispatch, calls
in a loop, a dead checked addition and nested loops. The symbolic executor
can pin unchanged mutable slots across an inner loop, so later assignments
in the outer loop remain valid. `Branching` includes `both` and `either`
with short-circuiting panic paths. `classify` in [branching.rs](../tools/branching.rs)
remains outside the ledger's registrations. `GuardOrder`, `CheckedAdd`
and `CompareNot` cover ordered checks and comparisons. The byte comparisons
in `CompareNotU8` use the Aeneas frontend.

`const_items.rs` gives `capped`, `enabled` and `tier`, which read the Rust
`const` items `LIMIT`, `ENABLED` and `Tier::TOP`. Aeneas makes each a closed
irreducible definition whose body is a literal. The source proof unfolds it
by its equation. The same fixture covers `MIN`, `MAX` and `BITS` on `u8`,
`u32` and `u64` through `max_distance`, `bit_index`, `byte_limit`, `long_limit`
and `bit_width`. The default emitter checks the core impl and its linked
initializer before printing the literal. The `u64` limits use JavaScript
BigInt literals, and `BITS` always returns a `u32`. The exporter recognizes
the corresponding Aeneas library definitions by name and the source proof
checks the exact values. Aeneas refuses the crate's `f64` constants, so this
fixture is translated one export at a time (`PER_EXPORT_AENEAS`). The fixture
also checks `doubled`, whose `DOUBLE` is computed from `LIMIT * 2`.
The shared constant reader also validates pointer-sized limits against
the source width. Those limits and the `masked`, `shifted` and `scaled`
cases are outside this group's certificates.

The Aeneas exporter reads `Ord::min`, `max` and `clamp` on `u32`.
For `min` and `max`, the functional document compares the operands with
`<=` or `>=` and chooses the first operand on equality. Aeneas defines
`max` with a strict comparison and chooses the other operand on a tie.
The `scalar_order_finish` tactic proves the operands equal in that case.
The source proof for `clamp` retains the `low <= high` assertion and
the two comparisons in the order of Aeneas's `UScalar.clamp`.

The default emitter resolves these exact methods through the `Ord`
implementation on `u32`. The `OrdMethods` fixture checks all three JS
exports. Its mutations swap the chosen operands, change the lower-bound
result and remove the inverted-range guard.

`OptionPredicates` exercises `is_some`, `is_none` and copying a private
`Option<u32>`. The exporter represents the predicates as matches on the
source tag. The JS executor sees the corresponding null tests. Flipping
a null test or overwriting the copy with `null` must fail a certificate.

`DefaultUnwrap` covers the default output of `half_unwrap`, `half_expect`
and `half_or` in [unwrap.rs](../tools/unwrap.rs). The first two panic on
`None`. The third returns the supplied fallback. Their controls include
changing each `None` branch. The `Unwrap` checks for Aeneas units cover
`Result` separately.

`ByteEmpty`, `ByteIndex` and `CompareNotUsize` each use one LLBC extraction
per export for both JS emission and Aeneas. The harness checks the source
target header against the unit's embedded hashes and requires both the
agreement and invalid-input rejection claims. These are 64-bit source
targets with bounded slices or local conversions from `u32`. They do
not expose arbitrary 64-bit `usize` values at the JS boundary. The generic
`Claim` excludes Aeneas `arrayOutOfBounds` errors. Separate
[shared LLBC](../proof/AeneasDefaultIndex.lean) and
[bounded Aeneas-unit](../proof/AeneasBoundedIndex.lean) proofs apply
`export_bad_offset` to each checked module. They check
that the read throws when a valid `u32` index is at least the modeled
byte length, including equality. JavaScript tests also compare getter
order and exceptions on objects outside that pure input model.
The `as_bytes_observations` lemma in [AeneasByteSlices](../proof/AeneasByteSlices.lean)
relates a valid UTF-8 view to its byte length and reads. It makes no
claim about execution of the JavaScript `TextEncoder`.

[`U64Ops`](../tools/u64_ops.rs) checks shifts by a `u64` count and by
in-range integer literals. A count of 64 or more triggers a panic.
Left shift keeps the low 64 bits. Checked multiplication compares the
exact BigInt product with `u64::MAX`. The wrapping operation keeps the
low 64 bits instead. XOR operates on all 64 bits.

The [source model](../proof/AeneasScalar.lean) treats a widening cast and
`u64::from` on a `u8` or `u32` alike. A separate operation narrows a
`u64` to either type. JavaScript takes the BigInt remainder
modulo `2^8` or `2^32` before converting it to Number. In `upper_product` the
operands widen before multiplication and the product shifts right
by 32 before narrowing. Replacing the product with a square, changing
the shift to 31 or using the wrong target width must fail the translation
claim even when the executor can still read the edited program.

`Assertions` checks explicit assertions and an unreachable path. The
failure tree uses the existing panic claim. For the expected-false case
the comparison with `false` stays explicit so the checker can see its
polarity. The mutations remove the throw or reverse the predicate.
The certificate uses the 2024 source with debug assertions enabled. The
native checks additionally exercise a build with debug assertions off
and the Rust 2018 literal-message sequence.

The [local certificate command](ci.md#fast-development-feedback-and-timings)
accepts a whole fixture or individual exports. Both use the same proof
driver and invocation flags as a complete fixture run. For a non-isolated
source, filtering exports preserves the full Aeneas source module.

The other default-emitter edits are a loop bound or step changed, a checked add dropped, a negation
dropped, a literal changed, a condition negated, a constant returned in
place of the result, a checked subtraction changed to addition, a comparison
reversed, a division changed to remainder, or a divisor changed.
The nested-loop fixture requires the loop bound, step, checked addition
and condition mutations. A missing target for any of those edits fails
the suite. All additional applicable edits must also be rejected.

For standalone scalar fixtures, the driver takes one `--batch` of
`--reflected-kernel` requests per fixture. Each original and each edited
module has its own certificate. Each original runs in a fresh Lean process.
For `Loops`, `Stores`, `Paths` and `Fields`, up to five edits of the same
export can share imports. Each edit starts with a fresh command state.
The harness requires all diagnostics in order, checks each failure against
its own file and source location, and rejects a batch if any edit succeeds.
Lean’s elaborator quotes the parsed program so execution and translation
can reuse it. For every module, including edits, the harness checks the exact byte binding and
requires the kernel theorem `parses` relating the quoted program to the
parser's result. Malformed syntax controls run separately.

For the closed execution and translation claims,
[JsCoreDecide](../proof/JsCoreDecide.lean) builds the same decidable proof as
`decide +kernel` and submits it to Lean’s kernel. It reports a failed check
directly. This avoids evaluating the rejected claim again in the elaborator
to format the error. The proof statements, source bindings, byte checks and
resource limits are unchanged. The harness requires a kernel mismatch at
the intended claim. A process or resource failure invalidates the run even
when the output also contains a mismatch.

The `Closures` group covers four directly called closures in
[aeneas_closure_fixture.rs](../tools/aeneas_closure_fixture.rs). The Aeneas
definitions encode a noncapturing environment as `Unit` and a single
capture as the captured type. The exporter reads the `Unit` alias as `()`
and inlines the closure call. The executor can bind a checked operation
returned directly by an inlined callee through `tailBind`.
`ClosureCalls` selects six roots from [closures.rs](../tools/closures.rs).
The first three cover `direct`, `captured` and `bumped`. The
[`selected_bump` proof](../tools/fixtures/selected_bump.lean.in) retains the
higher-order writeback. The [`mapped`](../tools/fixtures/mapped.lean.in)
and [`flag`](../tools/fixtures/flag.lean.in) proofs unfold the pinned
`Option::map` and each extracted `FnOnce` implementation. They check
the even-input quotient and odd-input fallback. Mutations replace the
capture with the payload and make the strict comparison inclusive.
The exporter requires each normalization equation to name the original
root in its own module and checks the proof's axioms.

`BitOpsArith` targets `mul_u32`, `div_u32`, `rem_u32` and `even`.
The shared arithmetic helpers check zero divisors before the floor
quotient or remainder. The source trees use `Tree.div` and `Tree.rem`
with `UScalar.div_spec` and `rem_spec`. For multiplication, JsCore's
`roundDouble` rounds the product to nearest with ties to even.
Rounding a product above `2^53` still leaves it above `u32::MAX`.
The upper-bound guard therefore agrees with the source overflow check.
The mutations target operators, guards and divisors.

`Iterators` selects `classify`, `halves` and `parity_code` in
[iterators.rs](../tools/iterators.rs) with their private helpers. A callee
can bind a remainder, branch, then return an optional quotient. The
checker threads the caller's continuation through both arms. These proofs
do not extend to every iterator adapter in the source file.

`Generics` starts from specialized Aeneas units. `DefaultGenerics` checks
LLBC monomorphization separately. They overlap on cases such as `rect_total`.
The branching helper in `tiles` is registered only on the Aeneas path.
The text groups cover selected integer formatting, parsing, formatting
macros and token-backed maps. Their external definitions and heap
conditions are specific to the [fixture harness](../tools/certify_aeneas_units.py).

#### Direct fixture proofs

The [direct checker](../tools/certify_direct.py) extracts one LLBC module
for the selected exports. It compares the shared JavaScript with native
Rust, runs Aeneas, and asks Lean to parse both the emitted bytes and each
edit. A negative case needs a concrete wrong result. The check fails if
the wrong program only fails to parse.

- `CheckedBits` covers signed complement and shifts. The proofs distinguish
  a negative count and a count of at least 32 from a valid sign-extending
  shift. `SignedWrapping` covers `i32` addition, subtraction and multiplication
  including products that need more than 53 bits of intermediate precision.
- [SignedArithmetic, SignedOrder and ClosureOnce](../tools/certify_signed_arithmetic.py)
  cover eight exports and 15 independent edits. The proofs distinguish
  normal return from signed overflow, including both underflow points in
  `offset`. The pinned Lean matcher cannot compile a negative bit-vector
  pattern. The checker recognizes the entire extracted `sign` match and
  spells the negative arm as `4294967295#iscalar`. The
  [literal equality](../tools/signed_words/sign.lean.in) follows by `rfl`.
  The [closure proof](../tools/signed_words/once.lean.in) executes the two
  integer captures and checks subtraction. It makes no claim about
  arbitrary captures or destruction.
- [`SignedPair`](../tools/signed_words/make_pair.lean.in) checks the generic
  `swap` helper on the reversed arguments to `make_pair`. It covers both
  signed fields, both private arrays, the final named object and invalid
  arguments. Each field is independently redirected to the wrong slot.
- `CheckedOptions` covers signed and unsigned 32-bit `checked_add` and
  `checked_sub`. The [proof](../tools/signed_words/CheckedOptions.lean.in)
  checks the public Boolean or number and the exact final private heap.
  A present result has one value cell and an absent result has none.
  This distinguishes a genuine zero from a fallback with the same public
  value. Eight edits must change a public result. A change in heap contents
  alone cannot count. This proof covers no public `Option` representation.
- `CheckedDivision` and `CheckedUnsigned` cover [signed](../tools/signed_words/checked_div_i32.lean.in)
  and [unsigned](../tools/signed_words/checked_div_u32.lean.in) `checked_div`
  on all 32-bit pairs. They check the private `Option` cell and the returned word, including the
  fallback for a zero divisor or `i32::MIN / -1`. The JsCore parser recognizes
  the final `value` field only when the exact quotient idiom repeats the same
  local identifiers. The unsigned zero branch preserves the input. Node also
  checks JavaScript's `-0` at that boundary. Five edits change the public
  result by swapping operands or altering the exceptional cases.
- `SignedProduct` and `CheckedProduct` check both signed overflow boundaries.
  The [rounding proof](../tools/signed_words/Product.lean.in) shows every
  in-range product is exact and a rounded overflow stays outside the range.
  The shared emitter adds positive zero to the product before comparing it
  with the bounds. This turns a negative zero into positive zero and preserves
  the magnitude of large products. The parser recognizes this operation only
  for an immediately enclosing `+ 0`. A bare negative zero stays outside the
  model. Each group rejects four edits, including early 32-bit truncation.
- `SignedUnwrap` checks a second `checked_mul` consumer with the fallback `-1`
  and [checks the panic](../tools/signed_words/check_unwrap.lean.in) from
  `Result::unwrap` on negative inputs. The success case returns its original
  input and preserves the dense pair representing `Ok(())`. Seven edits
  change a returned word or remove a required panic.
- `CollectionText` checks `copies`, `different`, `same` and `shout` over
  valid Rust UTF-8 slices. [Explicit definitions](../tools/certify_collection_text.py)
  supply the selected opaque library operations. The proof relates an
  owned copy back to its borrowed bytes using the slice's own size bound.
  Node checks lone UTF-16 surrogates outside Lean's string domain. The
  proofs assume sufficient memory.
- `CollectionPop` checks `pop_twice` on every pair of `u32` inputs. It uses
  the fresh Aeneas loop with one explicit [model for `Vec::pop`](../tools/certify_collection_pop.py).
  The model returns the last element and remaining prefix, with an empty
  case. The proof checks both overflow paths and the argument guards.
  Allocation and capacity stay outside the claim. Four edits change the
  executed result or the panic behavior on concrete inputs.

#### Registry fixtures

The [native comparison](../tools/crate_parity.py) extracts selected package
definitions from the [locked dependencies](../tools/crate-parity/Cargo.toml).
The [fixture harness](../tools/certify_aeneas_units.py) reuses those LLBC
bytes for Aeneas and checks the same JavaScript module against each
selected export's model. A single-export selection keeps the other
functions in the module. The scalar fixtures require both agreement and
invalid-input rejection claims. The lookup and branch-hint proofs cover
valid bytes and booleans respectively.

- `NomPredicates` checks all seven selected `nom::character` byte
  classifiers in one module. Each altered classifier must still parse and
  fail the translation claim. The alphanumeric case replaces the call to
  the alphabetic predicate with a call to the digit predicate. The other
  cases change an ASCII boundary or literal.
- `MinimalLexical` checks `lower_n_mask`, `lower_n_halfway` and `nth_bit`
  in one module. Each export has two mutation controls. The checker
  recognizes an inverted branch with its arms exchanged and a checked
  shift. Tightening the guard in `nth_bit` must also invalidate the proof
  for its caller `lower_n_halfway`.
- `PhfDisplace` checks `phf_shared::displace` on all tuples of four `u32`
  values. The harness matches the two opaque `Wrapping<u32>` methods and
  supplies [modular addition and multiplication](../tools/phf-displace/FunsExternal.lean).
  The [proof](../tools/phf-displace/Checked.lean.in) covers the full shared
  module and invalid arguments in the model. The five controls alter the
  low and high product halves, either addition and the last truncation.
- `PhfPtrhash` checks `phf_shared::ptrhash::fast_reduct32` and
  `phf_shared::ptrhash::hash_pilot` in one module. The first combines
  widening, multiplication, a right shift and narrowing. The second
  uses wrapping multiplication and XOR. Changing a shift count or
  duplicating an operand must fail the translation check. Replacing
  BigInt XOR with OR can fail earlier during symbolic execution.
- `VsimdHex` checks `vsimd::hex::unhex`. Both targets must yield identical
  JavaScript, declarations and Aeneas source. [The initializer proof](../tools/vsimd/HexProof.lean)
  shows that each byte gives its hex digit value or 255. A
  [kernel parser check](../tools/vsimd/CheckedModule.lean) binds the full text.
  [Sixteen groups of sixteen bytes](../tools/vsimd/Unhex.lean) establish the
  concrete interpreter result for every `u8`. The kernel must independently
  reject a tightened guard, a changed digit and a constant index. The
  preflight interprets all four modules and compares the complete lists of
  mismatches. The proof does not cover non-byte inputs or prove Node's behavior.
- `OxcHints` checks both inputs of `oxc_data_structures::branch_hints::likely`
  and `unlikely` in the selected two-export module. Aeneas leaves
  `core::hint::cold_path` external. Its [explicit model](../tools/oxc-hints/FunsExternal.lean)
  returns unit without observable effects. The [compiler](../emitter/src/scalar_core/cold_path.rs)
  checks the foreign declaration, signature, call, destination and unwind
  path before emitting that unit value. The [proof](../tools/oxc-hints/BranchHints.lean)
  uses the unchanged generated functions and parses the exact shared
  JavaScript. Both results must equal the input. A changed return on
  each cold branch must still parse and fail on the corresponding boolean.
  Native replay also checks both exports alongside `str::const_str_eq`
  and exercises the JavaScript input guards.

[Cargo root selection](../emitter/src/cargo_roots.rs) checks the package
and the active `ptrhash` feature during extraction. The harness requires
the compiler to reject the same LLBC without the Cargo evidence.
Lean checks the supplied models and module. Package identity, feature
selection and Rust extraction remain assumptions. The registry
harness is independent of `compile_crate.sh`, which does not accept
`--start-from` together with `--certify`.

### The scanner build

This section covers the compact LLBC scanner in `dist/scanner.mjs`.

`proof/ScannerCheck.lean` fixes the loop tree the executor computes for the
scanner's `scan` export and proves, once, that for a byte array of at most
`u32::MAX` bytes and `u32` state it gives the record `scanBytes` gives, or
panics exactly where `scanBytes` overflows. With `ScannerValidation.loop_rel`
it derives model and stream theorems from one fact, `Computes program path`.
[ValidateScannerJsMain](../proof/ValidateScannerJsMain.lean) writes
`proof/generated/ScannerArtifact.lean` for the installed bytes. The
following claims assume modeled byte arrays with stable contents and
lengths at most `u32::MAX`, and `u32` state.

- `bytes_match0`, `characters_match0` and `parses` connect the exact
  scanner module to the quoted program, including its checked-add helper.
- `scan_computes` extracts the scanner tree from `scan`.
- `scan_implements_spec` gives the record `scanBytes` computes or a throw
  on heading-count overflow.
- `scan_implements_model` relates the export to `MarkdownModel.scan`.
- `scan_rejects` requires a throw for modeled inputs failing the guards.
- `scan_bounded` ensures that a valid phase and room for one heading per
  byte give a normal return with phase in `0..=2`.
- `stream_implements_spec` and `stream_counts_markers` relate repeated
  calls to `scanBytes` on the flattened stream. Starting from zero,
  the result counts line-start `# ` markers or throws when that count
  exceeds `u32::MAX`.

`tools/test_counter_validation.py scanner` checks 24 edits plus trailing
code and a duplicate module. Seven must fail during parsing and 19 must
fail the kernel's symbolic execution check. The edits cover loop control,
byte indexing, checked arithmetic, phase updates, boundary guards, imports,
exports, result order and syntax. A separate change after generation must
fail the exact-byte theorem.

### Bitwise operators on `u32`

Rust `x & y`, `x | y` and `x ^ y` on `u32` are pure in Aeneas
(`ok (x &&& y)`) and export as `ScalarExpr.word`. The compact-control emitter
uses expressions such as `(x & y) >>> 0`. JavaScript's operators give a signed 32-bit
result, and `>>> 0` reads it back as a `u32`. The symbolic executor types
`x & y` on 32-bit operands as `Ty.i32` (`SExpr.bit`) and `v >>> 0` as `u32`
(`SExpr.toU32`). `pureE_sound` proves both against JsCore. The checker reads
`word op a b` as `toU32 (bit op a b)`, and `word_js` proves that this equals
Aeneas's `UScalar` operator for every pair of `u32` values. The fuzzer
compares every pair of 19 boundary operands (signs, 2^31, 2^32, 2^53) under
each operator with Node, and wraps random numeric expressions in a bitwise
operator chosen by a hash of their text. `tools/aeneas_bit_ops_fixture.rs`
registers six exports. The edits for this fixture swap one operator for
another, drop the `>>> 0`, and change a hexadecimal constant.


### Wrapping arithmetic and `!` on `u32`

`x.wrapping_add(y)` and `x.wrapping_sub(y)` export as `ScalarExpr.wrap`, and
the compact-control emitter prints them as `x + y >>> 0` and `x - y >>> 0`.
The symbolic executor reads `+` and `-` on 32-bit operands as the exact
`SExpr.sum`, typed `Ty.wide` (magnitude below `2^34`, well inside the exact
range), and `>>> 0` of a wide value as `u32`. The checker reads `wrap op a b`
as `toU32 (sum op a b)`. `wrap_add_js` and `wrap_sub_js` prove that equal to
Aeneas's `wrapping_add` and `wrapping_sub`. `!x` exports as
`ScalarExpr.complement`, is emitted as `(x ^ 0xffffffff) >>> 0`, and the
checker reads it that way (`complement_js`). The fixture groups target
`not_u32` and `low_byte` in `tools/bit_ops.rs`, and
`wrapping_add_u32` and `wrapping_sub_u32` in `tools/wrapping_checked.rs`. The
edits swap `+` for `-`, swap the operands of `-`, and drop the `>>> 0`.

The `DefaultWrapping` group targets `wrapping_mul_u32` on the LLBC
path. The shared backend splits one operand into two 16-bit parts so
both partial products are exact. [JsCoreSymSound](../proof/JsCoreSymSound.lean)
justifies this expansion and [`wrap_mul_js`](../proof/AeneasJsCoreCheck.lean)
relates the low 32 bits to the Aeneas model. Mutations narrow the low
mask, substitute a single potentially rounded product, or square one
operand.

### Wrapping shifts on `u32`

`x.wrapping_shl(n)` and `x.wrapping_shr(n)` shift by `n % 32` and never fail,
so they export as `ScalarExpr.wrap` like `wrapping_add`. The compact-control
emitter masks the count with `m = (n & 31) >>> 0` and
then prints the ordinary shift, including its `if (m >= 32) throw` guard. The
symbolic executor decides that guard. `litBool` reads `(x & k) >>> 0 >= b` with
`k < b` as `false` (`masked_eval` proves it never holds), so the guard leaves
no branch. The checker reads `wrap shl a b` as `toU32 (shl a m)` and
`wrap shr a b` as `shr a m`. `wrap_shl_js` and `wrap_shr_js` prove these equal
to Aeneas's `wrapping_shl` and `wrapping_shr`. The group targets
`wrapping_shl_u32` and `wrapping_shr_u32` in `tools/wrapping_checked.rs`.
The edits widen the mask
to 63 (the guard then stays and is refused), swap the shift direction and drop
the shift. Widening the dead guard to `>= 33` changes nothing and is skipped.

### Shifts on `u32`

`x << y` and `x >> y` on `u32` by a `u32` count fail in Aeneas when the count
is 32 or more. Aeneas represents the operation as a result and the
exporter produces a `Tree.shift`. The shared compact-control emitter
checks the count before JavaScript can mask it to five bits. It then
uses `x << y >>> 0` or `x >>> y`.

JsCore models `<<` on Numbers through `ToInt32` and a masked shift count.
The executor types `x << y` as `Ty.i32` (`SExpr.shl`) and `x >>> y`
for a nonzero count as `u32` (`SExpr.shr`). `chkB_shift_sound` relates
the guard and panic arm to `integerOverflow`. For counts below 32,
`shift_js` proves the value equals Aeneas's. The fuzzer includes `<<`
in the boundary grid and precedence cases. A signed Number right shift
is outside this model. The supported `>>` case uses non-negative BigInts
and counts below 64.

The `ScalarBitOps` group includes `shl_u32`, `shr_u32` and `pack` in
[bit_ops.rs](../tools/bit_ops.rs). Mutations move the guard to 33, switch
shift directions or drop `>>> 0`. Aeneas types an unsuffixed literal
count as `i32`. The exporter reads a literal below 32 as a `u32` literal
and `source_eq` proves the two shifts equal. This profile refuses other
`i32` counts. The [word profile](../emitter/SHARED-CONFORMANCE.md#checked-and-bitwise-word-operations-from-aeneas)
checks signed counts separately.
