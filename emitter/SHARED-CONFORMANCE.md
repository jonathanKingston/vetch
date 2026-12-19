# Shared-backend workload and conformance inventory

Production continues to use the existing emitter. Shared paths are opt-in.
Workload success, complete admission/boundary conformance, Python-tooling removal,
and general formal preservation are separate milestones.

The [shared LLBC compatibility inventory](../tools/retirement.json) records
whole modules and individually selected exports for 18 existing positive
fixtures. Its [driver](../tools/verify_retirement.mjs) requires the production
export list, a matching JS and TypeScript interface on each admitted selection,
and an exact, ordinary failure with no artifacts for each documented gap.
The five additional negative fixtures must stay rejected. Keep those separate
from supported programs awaiting implementation. Move an item to the emit
group with its semantic checks. A successful import alone establishes no
behavioral equivalence. The full gate saves hashes and diagnostics in
`target/retirement-*/report.json`.

The ordinary flagless `scalar-unit-emit llbc` selection yields 148 of 148
individual interfaces and 18 of 18 whole modules. When the scalar admission
refuses an unhosted module, the command tries two existing routes in order and
emits the first that admits it: the [checked live payload route](../LLBC-LIVE-PAYLOADS.md)
for modules whose selected roots use local payload enums, tuples or `Result`
(it keeps the existing emitter's repeated observations), then the standalone
external-view route for exported mutable record roots such as TodoMVC's
(identical bytes to `--host-bindings` with an empty table plus `--wire-views
--external-views`). Everything the scalar admission accepts keeps its bytes,
and a module every route refuses reports the scalar refusal. Across separately authorized profiles
the same fixtures reach 148 of 148 and 18 of 18. The [reviewed three-argument
package and fixed language cohorts](../tools/cli_equivalence/inventory/README.md)
use separate invocations and authority. These counts measure emission and declaration compatibility.
The standalone live Todo checks use separate external authority and stay out
of the ordinary root count.

The [focused Aeneas comparison](../tools/cli_equivalence/aeneas_features/README.md)
rebuilds the independent reference and selects explicit profiles from
the same 46 owned feature inputs. It checks 36 with the stock translator
and lists four floating-point gaps separately from six reference refusals.

* [Checked byte arithmetic](../tools/aeneas_u8.mjs) exercises the thirteen
  [current Rust byte exports](../tools/u8_ops.rs) separately from those
  frozen inventories. Public scalar units check byte operands before running
  the body. Checked sums and products trap above the source width's
  maximum. Unsigned differences trap below zero. Division and remainder
  trap on a zero divisor. The quotient uses the exact multiple left
  after subtracting the remainder and preserves a zero dividend.
  The Aeneas reader requires explicit
  byte operation tags and two byte operands. The reviewed CLI can use
  unhosted scalar byte signatures even when the bindings enable owned
  collections. The unit must have no records and every export must use
  the checked scalar interface. Hosted, collection and Option layouts
  retain their previous restrictions. The [current switch replay](../tools/cli_equivalence/current_bytes.mjs)
  checks two profiles against today's default compiler separately from
  the older reference, which refused both inputs.
  [Model lemmas](../proof/CoreUnsignedValues.lean) cover the arithmetic
  guards and their composition. The kernel also checks the actual source
  and callee equations and exact functional document. For addition,
  multiplication, division and remainder, a changed operation must pass
  with its own encoding, fail the original Rust equation and invalidate
  the original byte proof. [Runtime checks](../tools/aeneas_u8_compare.mjs)
  compare Oxc output with the default and native Rust, including Chromium
  checks for signed zero and noncoercing range errors. The source certificate
  does not verify JavaScript generation or authenticate arbitrary CLI inputs.
* The [browser counter replay](../tools/verify_shared_counter.py) serves
  the original browser files and pinned npm formatter. Only the two
  shared modules and their declarations enter its dist directory. The
  [counter certificate](../proof/generated/SharedLlbcCounterArtifact.lean)
  covers the emitted update functions. The host has separate typed import,
  native, bounds, error and browser checks. Its reviewed
  [import policy](../counter-host-bindings.json) must agree with the
  production binding names. Untyped bindings remain insufficient.
* [Unsigned word operations](../tools/verify_shared_words.mjs) cover twelve
  exports, including checked multiply, division, remainder and shifts. The
  [integer lemmas](../proof/LlbcWords.lean) assume the stated rounding
  properties.
* [Signed and float operations](LLBC-SIGNED-FLOAT.md) include all 30
  signed/float exports, seven signed word exports and both signed generic
  selections. Their [differential](../tools/verify_shared_signed_float.mjs)
  uses the full module in each case.
* [Integer method checks](../tools/verify_shared_methods.mjs) cover all 23
  wrapping and checked u32 and i32 exports. Checked operations produce private
  Option values. A separate sentinel consumer distinguishes zero from absence.
  The [arithmetic models](../proof/LlbcMethods.lean) do not verify the printer
  or the identity of Charon's standard library declarations.
* [Loop panic checks](../tools/verify_llbc_loop_panic.mjs) reuse all eleven
  Rust loop roots. They pin production bindings, modules, declarations and
  runtime from `3769bd9c`. Charon can place a witnessed literal panic inside
  the loop or at its break destination. Both edges must be terminal and have
  silent cleanup. A separate [delayed panic](../tools/verify_llbc_literal_panic.mjs)
  distinguishes overflow from an explicit trap inside Core. The [loop
  model](../proof/LlbcLiteralPanic.lean) preserves bounded observations given
  identical continuing edges. It assumes the witness checker and CFG builder
  identify those edges correctly.
* [Private record branches](../tools/verify_shared_branching.mjs) exercise
  the effectful match subject, returning and panicking arms, and short-circuit
  calls. The [join model](../proof/PrivateScalarExits.lean) intersects only
  paths that continue. It assumes the storage and loan checks succeed.
* [Generic calls](../tools/verify_shared_generics.mjs) cover twelve exports
  together, including bounded specialization, local trait dispatch and private
  immutable receivers. The [source equations](../proof/SharedGenerics.lean)
  assume silent repeated reads. The signed checks cover the other two roots.
* [Live record updates](LLBC-PUBLIC-COLLECTIONS.md) exercise two conditional
  updates with an explicit empty host table. Each single export must match
  the flagless LLBC command byte for byte. The whole standalone Todo
  module has its own inventory checks below.

| Workload | Observed status | Next actual blocker / acceptance |
| --- | --- | --- |
| Unchanged `src/scanner.rs`, LLBC/Core/Oxc | Compiles; separate 300-case and 4,247-history cohorts pass, including native/Core/legacy/JS comparisons, TS and one fresh browser document | The observed changing-own-length gap is fixed by conservative dominating-bound reuse; eight Node/browser controls and a separate fresh 4,247-history cohort pass. Complete combined gate/publication remain required, with broader boundary/edge coverage still distinct. |
| Same scanner, Aeneas/Core/Oxc | The unchanged scanner exports and lowers through Core/Oxc on its explicit 64-bit source target. Its source and byte certificate checked in one cohort. A separate runtime cohort passed all 4,247 histories, 6,526 Core transitions, eight getter cases, strict TypeScript and Chromium. | Run the combined source, provenance, behavior and browser gates on the integration tree before merging. The Rust-to-extraction and Core-to-JavaScript proof bridges remain open. |
| Unchanged `src/todo.rs`, LLBC/Core/Oxc | The [flagless LLBC inventory](../tools/retirement.json) includes all eight individual exports and the whole module. | The [standalone external-view path](src/bin/scalar-unit-emit.rs) preserves live borrows. Browser callbacks and JSON storage are separate checks. |
| Original browser TodoMVC, LLBC/Core/Oxc | The three original Rust exports compile together from the revision in [the fixture pin](../tools/fixtures/original-todo-revision). The [pinned gate](../CI.md) compares freshly emitted output with the existing emitter in Chromium and checks the declarations. | The revised production app remains on its separate existing path. |
| Revised browser TodoMVC, LLBC/Core/Oxc | The [two-export fixture](../tools/verify_revised_app.mjs) compiles unchanged mount and unmount with seven private callback targets. It checks repeat JS and declarations, strict TypeScript, the real browser replay, the renderer and seven [callback histories](../tools/revised-app/checks.mjs) against production. | The registered constructor observes a fresh read-only snapshot before publication. Callbacks retain the mutable App identity. The normalized Lean models assume validated source schedules and codecs. Full translation preservation and performance review are open. |
| Revised browser TodoMVC, Aeneas/Core/Oxc | The [private integration check](../tools/verify_aeneas_revised_source.mjs) regenerates both roots, seven named handlers and the JSON loops. Kernel-checked application roles and teardown drive assembly alongside the original Charon closure. Repeat builds and the separate LLBC build must match byte for byte. The Aeneas TodoMVC gate repeats the scoped extraction and also consumes the full LLBC input used by the shared LLBC route. Both must match in strict TypeScript and the ordinary and differential Chromium histories. [Callback selection](../tools/aeneas_private_callbacks.mjs) removes only disconnected private higher-ranked signatures from declaration order and keeps all bodies and IDs in their original slots. | The [trace proof](../proof/AeneasCallbackSelection.lean) assumes no edges from retained declarations into the omitted set. The Charon decoder and the edge check remain trusted. Charon remains necessary for live storage, helper bodies, failing effects and host authority. Standard-library and DOM imports remain assumptions. The private test driver does not expand ordinary Aeneas admission or prove general translation preservation. |
| Unchanged `src/todo.rs`, Aeneas/Core/Oxc | The [collection profile](../tools/aeneas_collection_join.mjs) assembles all eight exports, including construction, dispatch, snapshot and restore. | Use `--collection-actions` with the authenticated Charon loan and live-read witnesses. A successful returned snapshot alone cannot justify visible writes before a later error. |
| Original browser TodoMVC, Aeneas/Core/Oxc | The [retained application check](../tools/verify_aeneas_todo_retained.sh) assembles all three exports with no fallback, using checked source, host and closure witnesses for this revision. Chromium replay and all 13 ABI controls agree with the existing emitter. Strict TypeScript and repeat emission pass. | The [pinned CI gate](../CI.md) regenerates the scoped witness set and runs the complete original app. General source and target preservation remain open. |

The real observed scanner exotic-input counterexample uses a view `[35,32]`
with an own length getter yielding `[2,2,0]` and repeating the last value.
The existing optimized scanner returns `{phase:1,headings:0}` after three reads;
the initial shared output throws `Rust panic`. A second `[2,2,2,0]` sequence also
produces differing results. These initial failures are retained. Generic bounds reuse at `2fa75b0` now
matches both outcomes/read counts and six further getter controls. It retains
the existing public policy and failure order; unproved paths fall back to the
original check. This does not establish complete exotic-input coverage.

Remaining existing-emitter coverage includes owned vectors/composite recursive
values; Unicode strings/str; Option/Result data; numeric enums/TryFrom; public
mutable references; nested borrowing, movement, aliasing and failure-state
semantics; host DOM imports and callback lifetimes; and untested admission,
budget, declaration and boundary cases. Fixed private arrays do not establish
Vec, public slice or source-write support. Accepted P production semantics must
stay distinct from the broader G experimental LLBC policies.

Aeneas success projections alone do not establish heap state after a failing
mutation. Effect/state provenance or an error carrying the preceding state is
needed before those mutable operations can be admitted. Target-dependent usize
must come from actual source metadata and an explicitly compatible Lean model,
never the compiler host's width.

There is no shared Core-to-Wasm backend yet. Existing native-Rust Wasm controls
are independent reference controls. Compiler implementation uses Rust/Lean/Oxc;
Python validation/orchestration tooling remains. Small checked model facts,
source/byte certificates and passing tests do not close actual frontend,
TypeFact/alias/heap, JS representation, Oxc printing or minifier proof bridges.

Ready foundations are merged only after their dependency-ready combined tree
passes the full gate. Prepared arrays/storage/reference work stays draft until
its actual consumer and acceptance are demonstrated. Production default changes
also require complete conformance, review and scoped performance evidence.

The pinned original browser TodoMVC LLBC SHA-256 is
`079a2d0fa9c6e0ea2f4b9efd59cfb6d1ddbde3ec854da9b47221b26af444aeba`.
The earlier refusal probes for this extraction remain in
`todo-full-workspace-gap-03`. The completed browser runs are functional
comparisons for the original workload. This inventory reports no timings.

### Aeneas read-only field decisions

Without companion source artifacts, the command
`scalar-unit-emit aeneas INPUT SELECTION OUTPUT.mjs --live-products` admits a
flat record of booleans and u32s as the sole argument to each selected root.
For a record containing i32 fields the whole body must directly return
one signed field. Its separate Lean export requires the exact suffix
`--closed-calls --signed-fields`. The signed value has its own typed Lean
constructor. The ordinary Rust document decoder cannot deserialize signed
fields. The live product decoder can supply them to the same Core/Oxc path.
No signed arithmetic, cast, computed signed expression or writeback is
admitted by the field mode.
Only direct field tests and scalar leaves are admitted. Each arm receives the
same receiver. Every function must be exported. The ordinary scalar command
still refuses public record inputs. No Charon companion body is used during
emission.

The [fresh extraction check](../tools/aeneas_live_products.mjs) uses the
actual closed-call exporter and kernel-checks the source, callee and exact
functional document. The CLI consumes a typed document and does not attest
that an arbitrary document came from Rust. The proof checks are separate.
The private Core specialization turns each projection into the existing
nominal field observation, validates both bodies and passes the role table
to the shared Oxc product boundary. A getter may change between the initial
guard and the selected projection. A malformed later value fails the
projection check even where the old emitter returns it.

The [Lean model](../proof/LiveFunctionalFields.lean) proves stable-input
agreement and the branch and failure schedules after the guard. It leaves
the correspondence to the Rust pass and JS printing open. The
[browser controls](../tools/aeneas_live_product_checks.mjs) compare changing
properties and thrown identities. A functional value does not certify the
source borrowing mode or any writeback. This path supplies no mutable
reference, returned alias, host or callback authority.

### Checked and bitwise word operations from Aeneas

The ordinary Aeneas reader supports the [unsigned subset](../TRANSLATION-VALIDATION.md#bitwise-operators-on-u32),
including wrapping addition and subtraction. Both readers use the same
`shl` and `shr` document tags and lower two unsigned operands to the same
Core operations. The ordinary exporter also checks small, nonnegative
`i32` shift literals against the unsigned count it emits. The separate
JavaScript certificates cover the selected unsigned exports. The signed
extension below has functional certificates and runtime comparisons.

The opt-in `--word-bits` profile checks AND, OR, XOR and complement on
homogeneous `u32` or `i32` parameters. It also accepts direct checked left
and right shifts. The count may independently be `u32` or `i32`. The left
operand determines the result width, signedness and right-shift behavior.
A count outside 0–31 takes the panic path before JavaScript can mask it.
The source interpreter uses the pinned Aeneas shift instance. The Core
reader uses the existing checked word operations. Both require the original
parameter order.

The same profile supports checked `u32` multiplication, division and
remainder. A zero divisor or an overflowing product fails before the next
operation. The [functional evaluator](../proof/AeneasScalar.lean) uses the
pinned Aeneas operations, and [Core](src/aeneas_core/word_bits.rs) uses
checked arithmetic. A step can use two parameters in order or a parameter
with a literal right operand. Only shifts accept signed counts. A single
unsigned step can feed equality against a literal. Two unsigned steps
can feed a bitwise combination of their results in binding order. No
general nested expressions, calls or storage are admitted by this profile.

All [nineteen functions](../tools/bit_ops.rs) retain source, callee and exact
document checks. The [controls](../tools/aeneas_word_bits.mjs) reject changed
typeclass instances, reordered operands, invalid constants and local slots,
and total returns around fallible operations. The tests forge unsigned AND and signed XOR as OR,
a left shift as a right shift and division as remainder, with matching
document bytes. The certificate covers the functional source and document.
It does not verify the JS printer.

The [browser replay](../browser/aeneas-word-bits-test.html) compares
all three outputs against Rust over 2,029 inputs, including 500 panics.
It also checks 374 malformed arguments and 103 signed negative-zero
cases per output. Unsigned inputs accept negative zero. Signed inputs
reject it. The native integer oracle cannot observe the sign of zero.
The JS checks use `Object.is` for all results, including 38 negative zeros
from multiplication, division and remainder.

The same opt-in path checks unary `-x` on `i32` and a following shift
whose left input is exactly that result. The evaluator uses the pinned
fallible negation instance. Core subtracts from zero with overflow checks.
For example, `(-x) >> n` panics at `i32::MIN` before evaluating the shift,
even when the count is zero. The [signed cases](../tools/aeneas_word_bits_cases.mjs)
also exercise an assertion that excludes a single signed literal before
returning the original argument. This covers ordinary negation only.
The separate `wrapping_neg` and `checked_neg` methods require explicit linkage.

The same opt-in profile admits the ten direct `u32` and `i32` wrapping
add, subtract, multiply and shift definitions from the pinned library.
The [wrapping fixture](../tools/wrapping_checked.rs) selects only those
roots. Each frontend checks method identity and the exact operands before
using the [shared Core expansion](src/scalar_core/word_methods.rs).
The shift count must be `u32`. Only wrapping shifts reduce it modulo 32.
A signed right shift keeps sign extension. Wrapping arithmetic retains
the low 32 bits and casts the result back to the original type.

The pinned extraction declares both `wrapping_neg` methods and signed
`checked_neg` as axioms. The unbound roots still refuse. The signed checked
case stops at the unsupported optional payload. The wrapping cases
lack unfolding equations. The [focused suite](../tools/aeneas_word_bits.mjs)
checks these three refusals, altered operations with matching document
bytes, and 1,342 wrapping inputs plus 220 malformed and 91 signed
negative-zero cases. The native and browser comparisons are separate
from the Lean source and byte obligations.

The [explicit binding](../tools/aeneas_wrapping_neg_binding.mjs) checks
the exact foreign inherent method in Charon and the corresponding tagged
declaration in the generated Lean file. The caller stays unchanged. In
the linked module, a one-argument wrapper may forward its parameter to the
[32-bit model](../proof/AeneasWrappingNeg.lean). Both methods use wrapping
subtraction from a zero of the same type. The signed minimum maps to
itself. The unsigned maximum maps to one. The exporter checks the alias
and provider before unfolding them in the caller proof. The Rust reader
accepts only a typed zero followed by parameter zero for this unary shape.

The bit-vector lemmas cover the explicit model. Matching a foreign
declaration to this model is a separate assumption. The fixture retains
the original module, refuses unbound declarations and replacement bodies,
and checks coherent source forgeries and stale bytes for each width. The
ordinary Rust emitter and default compiler selection remain unchanged.

The [checked model](../proof/AeneasCheckedNeg.lean) uses signed checked
subtraction from zero. For the minimum i32 it returns `None`. All other
inputs yield the mathematical negative. The linked source requires the
exact standard Option type and its ordered variants. A single immediate
private call consumes the resulting Option. The closed proof checks the
actual consumer and exact document. An unbound declaration, an altered
link or a different operand order still refuses. This does not address
the independent signed remainder mismatch.

A word module may also export independent checked additions or
subtractions of a literal from one `u32` parameter. Both readers require
at least one word operation and all roots in the declared order. A
module containing only these offsets uses the ordinary scalar path.
The same offset check supports a direct borrowed string emptiness test
and a fresh vector constructor. Each profile requires a genuine root of
its own kind. An offset cannot call, alias or return that root.
The [mixed module tests](../tools/aeneas_companions.mjs) compile the
original shift, wrapping shift, linked negation, text and vector modules.
The second export still panics at `u32::MAX + 1` even beside a wrapping
operation. The tests change its literal in both the document and the byte
proof and require the original source equation to reject the change.

### Checked methods with private Option values

`--checked-words` accepts `checked_add`, `checked_sub`, `checked_mul` and
`checked_div` on matching `u32` or `i32` arguments, plus unsigned
`checked_rem`. The [exporter](../proof/ExportAeneasScalar.lean) checks the
pinned method, operand order, return type and use of the result. The
[reader](src/aeneas_core/checked_words.rs) independently checks the same
shapes before sharing the LLBC checked arithmetic operations. The public
boundary uses `checked_rust_scalars`.

For these roots, arithmetic failure produces a private `None`. A local
match can use a literal fallback or forward the successful value. A
private helper can also default the result or test for presence. The
two-step form binds the first successful payload and uses it with the
original first argument. An unsuccessful first step skips the second.
The retained `checked_twice` [audit case](../tools/cli_equivalence/inventory/audit.jsonl)
returns zero on addition overflow and one on multiplication overflow.

The pinned Aeneas signed remainder gives a different answer for
`i32::MIN.checked_rem(-1)`. Lean proves that the extracted fixture
returns zero. Native Rust takes the `None` branch and returns seven.
Both readers for this profile refuse signed checked remainder, even in a
second step. The separate guarded signed remainder path still requires
the original Charon witness for the missing guard. The [tests](../tools/aeneas_word_bits.mjs) keep the counterexample,
zero-divisor and division controls, exact document and callee checks,
a coherent method substitution and refusals for stale slots and helper
misuse. These certificates cover the extracted functional equations
and serialized document. Native, emitted JavaScript and browser behavior
are checked separately.

### A match that returns a fresh payload enum

`--closed-calls --source-target64 HEADER LLBC LEAN --payload-maps`
accepts a single by-value match from a tagged enum to the same enum.
The [fixture](../tools/aeneas_tagged_reads.mjs) selects the unchanged
`reshape` in [payload_enum.rs](../tools/payload_enum.rs). Select
`--payload-maps` with the same source artifacts at emission.

Each arm constructs one variant from bound u32 fields or the checked
sum of two fields. The [reader](src/compilation/payloads/live/tagged/mapping.rs)
compares the active slot, field order, addition and result with the
original Charon graph. It refuses a second source read of a repeated
binding. The emitted kernel reads the live tag after validation, observes
only the selected fields, and constructs a fresh output. A changed
getter that supplies an invalid tag or integer after validation is
rejected more strictly than in the existing emitter.

Lean checks the functional match, its callee and the serialized input.
The live property schedule, Rust layout and Oxc output are checked by
the compiler and differential tests. No JavaScript equivalence theorem
is claimed. Nested payloads, binary matches and helper calls in a map
remain outside this profile.

### Matching two live payload arguments

Use `--closed-calls --source-target64 HEADER LLBC LEAN --payload-pairs`
to export a single binary reader. Give the emitter the same source
artifacts and `--payload-pairs`. Both arguments must have the same
nominal enum type with u32 fields. The result is a u32. The
[reader](src/compilation/payloads/live/tagged/pairs.rs) checks the
argument identities, selected rows, literal guards, field order and
checked addition in both validated graphs. It rejects unsupported
control flow and additional field reads.

In [`pair`](../tools/payload_enum.rs), a circle on the left and a
non-circle on the right cause Rust to match the right argument again.
A getter can change its tag between these tests. The Aeneas equation
uses the first tag for both decisions. The live kernel repeats the
observation only when Charon records it on the same receiver, the
literal table already occurs in the functional tree, and the table
returns the original answer at the selected tag. A match that succeeds
immediately skips the second test. Validation still visits both inputs.

Lean checks the extracted function, its callee and the exact functional
document. The [model](../proof/LlbcLivePayloads.lean) separately proves
the stable result and the behavior of a second read that changes or
throws. The [differential tests](../tools/aeneas_payload_pairs_cases.mjs)
check aliases, reads with side effects, exception prefixes, overflow
and signed zero in Node and Chromium. Three invalid post-validation
values have stricter refusals than the legacy emitter. The graph
comparison, JavaScript printer and browser behavior remain outside the
model proof. This profile does not admit nested payload types or calls.

### Wrapping and checked operations in one module

The [combined fixture](../tools/aeneas_word_methods.mjs) selects all 23
public functions in [wrapping_checked.rs](../tools/wrapping_checked.rs)
and both private Option consumers. Export with
`--closed-calls --source-target64 HEADER LLBC LEAN --word-methods`.
Supply the same source artifacts and `--word-methods` to the Aeneas
interpreter or emitter. The scalar boundary requires ordered exports.

The [reader](src/aeneas_core/word_methods.rs) accepts direct wrapping
operations, checked operations consumed locally or by private handlers,
and exactly one signed checked remainder with a literal fallback.
The original Charon declarations authenticate the three opaque negation
models and the missing Rust remainder guard. The reader compares the
ordered Core operations, call targets, arguments, constants and return
values on both Option paths. It ignores copies and jumps, requires all
blocks to be covered and refuses a second split in the same body.
Only the functional translation supplies the emitted code.

The Lean certificate checks the functional declarations, callees,
serialized document and the guarded remainder equation. The agreement
check between the two Core programs and the JavaScript backend remain
outside that proof. The fixture compares the interpreter, native Rust,
both JavaScript frontends and the frozen reference. It separately tests
the public TypeScript surface, negative zero and malformed inputs.

### Public checked arithmetic results

The `--checked-words` path also accepts direct `Option<u32>` and
`Option<i32>` results under `checked_rust_options`. The result payload
and both operands must agree in width and signedness. The left operand
is the first argument. The right operand is the second argument or a
literal in range for the same word type. Signed remainder remains
excluded. A module can include a plain fallible `u32` addition with
a constant right operand. The public result profile requires at least
one checked result and rejects private callees and Option parameters.

The [comparison](../tools/aeneas_checked_returns_cases.mjs) combines
the retained `opt_plus`, `checked_signed`, `div` and `plus` declarations.
A failed method returns null. Each success produces a fresh object with
one own `value` property, including when that value is zero. Overflow in
ordinary addition still panics. The tests exercise both manifest choices,
malformed operands, signed minimum divided by minus one, a forged method
with consistent document bytes, and mutation of returned objects.

### Scalar choices in generic helpers

With `--closed-calls --word-bits`, a public scalar wrapper may pass its
three arguments in order to a local generic function. The first value
is a boolean. The others share one concrete type, either u32, i32 or
boolean. The original call must use that type's canonical Aeneas Copy
dictionary. The exporter specializes the helper's actual unfolding
equation and requires a direct choice between the two supplied values.
The source proof rewrites both equations. The reader accepts the typed
branch without exposing a dictionary in the JavaScript interface.

The [original wrappers](../tools/generics.rs) pass through the normal
Core branches. [Controls](../tools/fixtures/ChoiceControls.lean) cover
dictionary replacement, foreign helper ownership, argument order and
a reversed definition. This covers three wrappers in the generics
workload. The generic pair checks below have a separate entry point.

### Scalar projections through a generic pair

With `--closed-calls --copy-projections`, a wrapper creates a fresh
two-field record from two u32 or two boolean arguments. It passes the
record to a local generic helper and returns one field. The helper's
unfolding equation must rebuild the same record with each field used
once. The exporter checks the constructor, field projections and exact
Copy dictionary before specializing that equation.

The kernel checks the wrapper against both original equations. The
public boundary checks both arguments, even the unused one. The
[projection checks](../tools/aeneas_copy_projections.mjs) read the
emitted JavaScript in JsCore and check agreement and rejection for both
exports. Swapping the return operand must fail at the affected export's
agreement theorem. [Source controls](../tools/fixtures/ProjectionControls.lean)
cover renamed fields, changed dictionaries, foreign helpers, reversed
arguments, duplicated fields, stale reads and an identity helper.
A generic product cannot cross this public boundary.

### Private discriminant observers

With `--closed-calls --enum-helpers`, public inputs and results stay
u32 or boolean. Only internal helpers may receive a fieldless enum,
and each helper must observe the discriminant of its own nominal
parameter and return it as u32. The decoder is available only after the
public roots. Selecting a helper directly must fail.

The [numeric enum checks](../tools/aeneas_enum_helpers.mjs) use the
[original nonconsecutive discriminants](../tools/numeric_enum.rs),
including u32::MAX. They check the extracted source, callees and exact
interchange bytes. A changed valid constructor must fail the source
claim even when the document and its byte certificate agree.
Native, TypeScript and browser comparisons exercise the generated
module. A general proof for the JavaScript of these observers remains
open.

### Signed literal dispatch

The pinned Lean printer emits a negative `#iscalar` pattern which Lean
cannot compile for the [original signed match](../tools/select_signed.rs).
The [quotation check](../tools/aeneas_signed_patterns.mjs) matches
the printed i32 tags to a single Charon switch in order. It rewrites
only the negative numeral spellings to their unsigned 32-bit residues.
A separate kernel check establishes equality of each changed literal.
The original Charon extraction and projection remain trusted inputs.

With `--word-bits`, the exporter and reader accept a series of i32
literal tests on one scalar parameter. A signed result uses i32
constants for the matching arms and returns the parameter on a miss.
For an unsigned result, every arm including the fallback must return
a u32 constant. The reader checks bounds before interpreting a residue
as a signed integer and rejects duplicate tests.

The [fixture](../tools/aeneas_signed_matches.mjs) checks the corrected
source, callee and exact functional document bytes, then compares the
generated modules against native Rust, the reference and shared LLBC.
Chromium replays the same inputs. The unsigned case selects
[`sign`](../tools/signed_float.rs) with Charon's `--start-from` because
the pinned Aeneas cannot extract the floating-point functions in the
same file. This covers a selected root only. The generated JavaScript
is tested by comparison and reproducibility.

### Signed arithmetic and comparisons

The opt-in word profile also takes direct pairs of i32 arguments for
`+`, `-`, `*`, `/`, `<`, `<=` and `==`. It accepts two successive checked
constant additions or subtractions when the second reads the first
result. Failure stops the computation. Division checks zero and the
minimum divided by minus one. Remainder still requires the separate
Rust overflow witness.

The [nine-root check](../tools/aeneas_signed_operations.mjs) selects
the unchanged integer operations including negation from
[`signed_float.rs`](../tools/signed_float.rs). It proves source and
callee equations and exact functional document bytes. It rejects
changed operations and literals even with consistent byte proofs.
The [native driver](../tools/signed_float_native.rs), frozen reference,
shared LLBC and generated Aeneas modules exercise the same cases.
The unsigned JavaScript checker retains its original input relation.
These signed outputs have differential tests and repeatable builds,
with general JavaScript correspondence still open.

### Checked arithmetic on live record fields

Supply the original Charon and Lean files with the checked 64-bit source
header and select `--live-products`. With this binding the
[arithmetic reader](src/compilation/payloads/live/functional/arithmetic.rs)
compares the closed functional and LLBC operations, including the order of
each receiver and field, the operator and the checked u32 inputs. The
module has one public flat record of booleans and u32s. It may add or
subtract two distinct word fields on one receiver, a word on each of two
receivers in argument order, or a word and a scalar argument. Independent
checked word offsets can share the module. Every root must be exported.
Repeated reads from the same formal and field, writes and calls are outside
this profile. Production selection stays unchanged.

The [fixture](../tools/aeneas_field_arithmetic.mjs) checks the five actual
source and callee equations, exact document and two coherent forgeries.
The [browser cases](../tools/aeneas_field_arithmetic_cases.mjs) exercise
two formals aliasing one object, reentry, checked overflow and every
exception prefix. After a successful guard the old emitter can coerce
a malformed getter result in arithmetic. Both shared paths reject it.
Three such controls are tracked separately from the native cases.
The [model](../proof/LiveFunctionalFields.lean) proves ordered reads,
failure prefixes and stable agreement for two fields after validation.
It assumes the checked operator. A [separate certificate](../proof/AeneasJsCoreFields.lean)
checks the exact generated JavaScript for the two-u32 layout, including
the entry guards and checked addition and subtraction. This covers stable
data properties in JsCore. The LLBC schedule check and its connection to
effectful JavaScript getters still rely on the frontend checks and replay.

### Aeneas fresh vector results

The [explicit fresh-vector mode](../AENEAS-TODO-VECTOR-APPEND.md) joins
closed push sequences to shared Core and Oxc. Tests include nominal record
construction, repeated borrowed text, changing methods and a mutated second
operand. Arbitrary vector inputs and mutable aliases remain out of scope.

### Moving a fresh record through an internal option

The [record-move check](../tools/aeneas_fresh_records.mjs) extracts the
[unchanged fixture](../tools/llbc_moved_slots_fixture.rs). Export with
`--closed-calls --source-target64 HEADER LLBC LEAN --fresh-records`.
Pass the original files in the scalar manifest and use `--fresh-records`
with the Aeneas interpreter or emitter. This has a distinct document
format. The ordinary command and private replay format remain separate.

The one public root returns a local record. Exactly one field is an
empty word vector and the other fields are words or flags. Functions
only receive scalar inputs. They can construct, project and forward
records, call helpers, test an optional record and use checked word
arithmetic. No external array can enter and no operation can change
the vector. The compiler checks the bound Charon signatures and field
layout and lowers the Aeneas bodies into Core.

When a value is present, `select(true, 4294967295)` returns that count.
The absent case computes the increment and panics for the same input.
The browser checks this distinction and mutates earlier results to detect
aliasing. The Lean checks cover the extracted matcher, all five callee
and source equations and exact functional document bytes. Native, Core,
JavaScript and declaration comparisons are separate evidence. Neither
extraction nor the resulting JavaScript bytes are proved by these equations.

### Guarding signed remainder with Charon

The pinned Aeneas operation returns zero for `i32::MIN % -1`. Rust
panics. The [signed remainder test](../tools/aeneas_guarded_rem.mjs)
checks that counterexample in Lean and runs the original `numbers_10`
input from the [comparison inventory](../tools/cli_equivalence/inventory/isolated.jsonl).
For example, `-23 % 7` returns `-2`, `-6 % 3` returns positive zero and
a zero divisor panics. Both Core interpreters distinguish division by zero
from overflow. JavaScript exposes the existing Rust panic in both cases.

Use `--closed-calls --source-target64 HEADER LLBC LEAN --signed-remainder`
for export, then pass both bound artifacts and `--signed-remainder` to
the Aeneas interpreter or emitter. Each unit has one public i32 root with two
ordered i32 arguments. The ordinary Aeneas format stays closed.
The [consumer](src/aeneas_core/guarded_remainder.rs) accepts two forms.

* With `x % y`, the Charon body must return the checked operation
  through scalar copies. Zero divisors and overflow both panic.
* With `x.checked_rem(y)`, the caller must return the payload on
  `Some` and a signed literal on `None`. The checker follows typed
  block arguments through both return paths and verifies operand order
  and the exact fallback. For the
  [method fixture](../tools/wrapping_checked.rs), both failures give
  `7`, including the overflow case where the pinned method gives
  `Some(0)`. The checked method uses the shared Core `TryI32`
  operation and option matcher.

Both forms lower the functional document. Charon supplies the independent
witness for the missing guard.

Lean checks the original functional equation and callee, the guarded
equation and the exact functional document bytes. The guard changes
only the overflow pair. The Rust witness recognizer, extraction, Core
lowering and emitted JavaScript still rely on separate checks. This
route needs both inputs.

### Aeneas text at the public value boundary

Use `--closed-calls --borrowed-text` with the checked external definitions
for trim, string conversion and empty checks. Add `--string-choices` for
a separate group of functions that select between two shared string
parameters using one Boolean parameter. The [exporter](../proof/ExportAeneasScalar.lean)
checks this form before writing either artifact. The ordinary exporter
continues to reject public borrowed results.

The [returned views fixture](../tools/aeneas_text_projections.mjs) selects
`pass` and `norm` from the original `returned_views.rs` with Charon's
`--start-from`. Use `--closed-calls --source-target64 HEADER SOURCE.llbc MODULE.lean
--borrowed-text --string-choices` and supply the linked Lean and original
LLBC bytes in `source_artifacts`. For these unary functions the [Rust
witness](src/compilation/string_arguments/moves.rs) checks the shared input
and output lifetimes and the precise origin of the view. The functional
body must agree on direct return or one trim. Core copies the final contents.
The trim lemma assumes valid UTF-8 and a result fitting the model's u32 bound.
The [two mixed modules](../tools/aeneas_view_offsets.mjs) also return the
result of an independent checked u32 offset in a separate export.
Both frontends must agree on its argument, literal and operator.
An offset alone cannot authorize a text profile.

For all three groups select `checked_rust_text` in the manifest and invoke
`scalar-unit-emit aeneas INPUT MANIFEST OUTPUT.mjs --text-values` or
`scalar-unit-check --text-values aeneas INPUT MANIFEST`. This opts into
the same string validation and diagnostics as the production interface.
The [shared projection](src/compilation/string_arguments/choice.rs)
materializes the chosen contents. Both string arguments are still checked
in order. No lifetime, mutable alias or host call crosses the boundary.

The [replay](../tools/aeneas_text_values.mjs) checks source, callee and
exact document claims separately from the Rust decoder and Oxc. The
[model](../proof/AeneasBorrowedText.lean) proves content and byte agreement
for valid decoded strings. These claims do not certify the JS printer.

### Owned String moves in the Aeneas text profile

An owned `String` identity and a no-op `&mut String` loan can produce
the same functional return. The [negative fixture](../tools/fixtures/aeneas-text-move-loan.rs)
includes the three [native exports](../tools/aeneas_text_moves.rs) and adds the loan. Only the owned return may cross the public boundary.

For this case select `--closed-calls --source-target64 HEADER SOURCE.llbc MODULE.lean`,
attach both exact source artifacts and use `checked_rust_text` with
`--text-values`. The [validator](src/compilation/string_arguments/moves.rs)
checks the public Rust signature, the move and conditional cleanup. It also
checks the operands, operation and overflow policy for independent checked
u32 offsets. Every selected root must be exported once. The functional
program supplies the emitted operations. Charon supplies the ownership
witness and the [source replay](../tools/aeneas_text_moves.mjs) checks
the Lean equations and document bytes separately.

The [JsCore witness](../proof/JsCoreText.lean) resolves the export and the
worker in the parsed JavaScript, checks the guard and proves the returned
string and refusal of missing or non-string arguments. The suite checks the
three single exports and the mixed browser module. The model assumes the
unmodified well-formedness intrinsic and represents Unicode scalar sequences.
Lone surrogates remain a browser and Node test. The witness does not prove
Rust ownership or permit a mutable borrow to cross this boundary.

The reference interpreter accepts owned UTF-8 as hex after `owned:`.
The browser checks Unicode preservation, malformed surrogates and
arithmetic errors using the same native rows as the interpreter.
The linked tests cover the three string programs in their own fixture.
Extraction of the larger `returned_views.rs` with replacement operations
still stops at the upstream Rust Pattern interface.

### Aeneas live vector reads

The opt-in mode accepts a Boolean or u32 vector and a u32 selector,
optionally followed by checked addition or subtraction of a literal u32.
Only the successful result widens to the 64-bit source usize. Constant
indices must be below u32::MAX, as for LLBC. They can select a vector
element directly or through a record with one vector field. A pair of
explicit constant u32 reads may feed a checked addition or subtraction.
Every selected declaration must be exported exactly once. The mode
rejects calls, extra declarations, private proof envelopes, writes and
returned aliases.

Each index operation observes a fresh length. A record field is read
again after validation and its result stays selected through the lookup.
Aeneas can coalesce identical subscripts. In the extracted `twice` example
one binding supplies both operands of the addition. That representation
does not tell us whether Rust read once or twice. The live exporter refuses
this case because each getter can return a different value or throw.

Use the [exporter](../proof/ExportAeneasScalar.lean) with
`--closed-calls --source-target64 HEADER SOURCE.llbc MODULE.lean --live-vector-reads`.
Check its source, callee and exact document obligations with Lean before
using `scalar-unit-emit aeneas INPUT MANIFEST OUTPUT.mjs --live-vector-reads`.
The manifest must supply the original source artifacts and the
`checked_rust_scalars` boundary. The compiler checks the target width
and both artifact hashes. LLBC supplies source provenance for these reads. The
[functional reader](src/aeneas_core/live_index.rs) checks the selected
dataflow and builds the same live Core read schedule used by LLBC. The
ordinary and private commands keep their prior admission rules.

The [source replay](../tools/aeneas_live_index.mjs) checks the pure
vector term. [LiveWordVectors](../proof/LiveWordVectors.lean) models the
additional guard, arithmetic and read order. Agreement with a snapshot
requires stable observations. The JS guard reads the array before checking
the selector. The lookup reads the current length only after arithmetic
succeeds. A malformed value supplied by a later getter throws on the shared
paths even if the earlier compiler would return it. The
[comparison](../tools/aeneas_live_index_compare.mjs) checks both shared
outputs against the frozen compiler, including reentry through the same
proxy. The generator, the source of arbitrary input documents and JS
execution remain outside these model proofs.

### Aeneas field reads from indexed rows

The same opt-in read command accepts a group of independent roots like
[`x[0].tag` and `x[1].active`](../tools/cli_equivalence/record_vectors/values.rs).
Each consumes a vector of the same nominal record, checks one literal
index below `u32::MAX`, then projects one Boolean or u32 field. All fields
must be public and have either of those types. Writes and
mixed scalar modules are outside this form.

The source and byte claims cover the stable vector, lookup and projection.
The [Rust witness](src/compilation/word_vectors.rs) additionally checks
the original move, borrow, drop, layout, selector and selected field.
The [runtime comparisons](../tools/aeneas_row_read_checks.mjs) check
repeated getters, shared row identity, a replacement row, shrinking length
and the exact prefixes before exceptions. The shared paths reject a
malformed late field value that the old emitter returns.

### Aeneas appends of freshly constructed rows

Use `--live-vector-updates` on both sides for a group of roots like
[`add` and `add_flag`](../tools/cli_equivalence/record_vectors/values.rs).
Each appends one fresh nominal row to a mutable vector. One field
receives the function's one u32 or Boolean argument. Every other field
is a literal of its declared type. The Charon witness must agree on
the mutable reborrow, scalar copy, aggregate layout, field values,
push target and releases. Mixed groups and computed fields refuse.

The source equation requires room for the append at the u32 length
limit. The callee and exact document claims have no capacity premise.
The [browser comparisons](../tools/aeneas_row_append_checks.mjs)
exercise aliasing, fresh row identity, a replaced push method, and
exceptions before and after a store. As with reads, a getter can return
different values to separate range tests. The shared paths reject an
invalid first value even when later reads would pass the old guard.

### Aeneas reads through two levels of vectors

The opt-in `--live-vector-reads` group also accepts
[`v[i][j]`](../tools/cli_equivalence/nested_vectors/values.rs) for a moved
vector of u32 or Boolean vectors. Both indices must be usize literals
below `u32::MAX`. The selected row must be the sole local used as receiver
for the second lookup. Such functions can share a module with the
indexed record field reads above.

The decoder for each outer row reuses the checked inner vector decoder.
The source equations model both lookups on stable values. The reader
matches the two exact selectors and leaf type to the caller’s Rust loans,
copy, unwinds and release. Core's nested read schedule checks the first
bound before capturing the row and checks its length before the second
lookup. The [browser replay](../tools/aeneas_nested_vector_checks.mjs)
checks aliasing, reentrancy, wide reported lengths and exception prefixes.
The existing emitter can return a malformed late element where the shared
backends reject it. Deeper vectors and dynamic selectors remain outside
this path.

### Direct f64 vector reads

Select `--live-f64-reads` on both commands in place of `--live-vector-reads`.
This profile admits a direct constant subscript or a widened u32 argument
on a single vector. It requires the original 64-bit source artifacts.
The pinned Lean extraction generalizes `F64` to an implicit type. The
exporter specializes that actual unfolding equation to `UInt64` for opaque
payload transport. The [consumer](src/compilation/word_vectors.rs) also
checks each concrete Rust root, f64 element and selector against Charon.
A generic Lean type alone cannot establish the JavaScript representation.

The source proof concerns indexing. It gives no floating arithmetic or
IEEE representation theorem. The JS ABI returns a Number. The
[Node and Chromium checks](../tools/aeneas_real_vector_checks.mjs) use
`Object.is` for signed zero, infinities, subnormals and NaN. They also cover
changing lengths, reentry, the largest u32 selector and exceptions.
There is no promise to preserve a particular NaN payload.

### Optional vector inputs

The same live reader also accepts a single `Option<Vec<u32>>` or
`Option<Vec<bool>>` input. The None branch must return a literal of
the element type. The Some branch must index the bound vector once
with a constant below u32::MAX. Both the exporter and the consumer check
the subject, first binder, branch order, element type and index.
The [decoder](../proof/AeneasPrivateDecoders.lean) distinguishes
a well-formed None from a malformed payload.

Null returns the fallback. The public guard validates a present wrapper,
then the borrow reads its value again. Length and the selected element
come from that second array. If it is too short, the result is a Rust
panic. The [model](../proof/LiveWordVectors.lean) reduces this case to
the same field-read schedule as a record. The [browser replay](../tools/aeneas_optional_vector_checks.mjs)
checks changing getters, same-array aliases, reentry, a length of
2^32 and exceptions at each step. It tracks late invalid elements separately.

### Aeneas live vector transfers and pushes

Select `--live-vector-updates` in place of `--live-vector-reads` on both
commands above. This opt-in path accepts a top-level transfer of a Boolean
or u32 vector, one owned push, or a linear chain of borrowed pushes. Every
scalar argument must be used. Repeated uses and reordered arguments are
checked against the original sequence. The enclosed document has a
separate `live_aeneas_update` tag.

The [functional reader](src/aeneas_core/live_updates.rs) reconstructs the
operand order, including the vector version consumed at each step. Aeneas
can represent `fn put(v: &mut Vec<bool>, b: bool)` and
`fn pack(mut v: Vec<bool>, b: bool) -> Vec<bool>` with identical state
results. The [Rust ownership check](src/compilation/word_vectors.rs)
therefore requires the original Charon declaration, its moves or borrows
and the same ordered pushes. The JavaScript result is respectively
`undefined` or the original array. Neither frontend copies the array.
Each push observes the current method on the original receiver. Earlier
writes survive a later exception. No public admission is inferred from a
private proof or a functional state result alone.

For stable values the transfer equation is unconditional. The source
equation for a chain of `n` pushes requires `length + n ≤ 4294967295`.
[The dense limit theorem](../proof/AeneasVectorAppend.lean) shows why
dropping this premise would be unsound on the selected 64-bit target.
The callee and exact document proofs have no such premise. The proofs
do not establish a live JavaScript heap simulation. The
[differential tests](../tools/aeneas_live_update_checks.mjs) exercise
alias identity, exceptions at observable steps, reentry and partial
writes in Node and Chromium against the frozen emitter.

### Removing the first element through Aeneas

Use `--live-front-removal` on both commands. This accepts a single public
root with a literal zero index. On a mutable vector it handles a single
u32 push followed by removal from that updated vector, direct removal of
a u32, or direct removal of a flat, nominal row with Boolean and u32 fields.
The [word fixture](../tools/cli_equivalence/word_removal.rs) checks
both `shift(&mut Vec<u32>)` and the owned `take(Vec<u32>)`. The borrowed
root returns an item and an ordered remainder in the functional model.
The owned root projects only the item. The checker rejects exchanging
these two source roles even though both target the same splice.
Other indices, additional operations and other element types remain outside
this mode.

The [linker](../tools/aeneas_front_removal.mjs) retains the original
extraction and replaces the pinned external declaration with the existing
[owned model](../proof/AeneasVectorRemove.lean). The exporter checks the
selected module, definition, allocator and literal. Source, callee and
exact document checks target the linked module. Trust in the external
model and the extraction remains a separate obligation. The
[stable vector equations](../proof/AeneasFrontRemoval.lean) preserve the
removed item and the ordered remainder, including panic on direct empty
removal. The push case requires the initial length to be below 2^32 − 1.

The [functional reader](src/aeneas_core/front_removal.rs) checks the
product and vector version. The [LLBC witness](src/compilation/word_vectors.rs)
independently supplies the move or mutable borrow, nominal field layout and call
order before emitting a live update. JavaScript returns the removed item
and mutates the original receiver in both cases. The owned Rust caller cannot
observe the moved vector after the call. The [Node and Chromium comparisons](../tools/aeneas_front_removal_checks.mjs)
check method receivers, duplicate row identity, reentry, changing lengths
and exception prefixes. Those are runtime observations. The stable
equations make no claim about arbitrary JavaScript effects.

### Combining independent Aeneas vector exports

Use `scalar-unit-emit aeneas SECTIONS MANIFEST OUTPUT.mjs --vector-module`
for two or more independently checked sections. Each section has a
`document` string containing the exact functional JSON and a list of
`slots` indexing the named manifest roots in document order. Every root
must occur exactly once. The manifest uses `checked_rust_scalars` and
binds all sections to the same Charon input, linked Lean module and
64-bit target. Cross-section calls and unrelated private products are
outside this profile.

The [reader](src/compilation/word_vectors/group.rs) checks the existing
live read, update and direct removal roles before assembling a single
Oxc module. For a fresh word vector the private product document must
describe a linear sequence of appends to an empty vector. Charon must
confirm the original word arguments in order, their primitive copies,
the owner, reservations, transfers and cleanup. The
[fixture](../tools/aeneas_vector_module.mjs) regenerates the ten-export
`all_words` input, including the pinned removal link above. Each section
has source, callee and exact functional JSON checks. The mutable Boolean
push proof assumes the resulting length fits in a JavaScript array.

[Runtime tests](../tools/aeneas_vector_module_cases.mjs) check identity,
changing lengths and rows, reentry, bounds, exceptions and prior writes.
Both shared routes reject a late malformed scalar even when the original
emitter returns it. Repeated JavaScript and declaration generation,
native comparisons, strict TypeScript and Chromium exercise assembly.
The section proofs do not establish a theorem about the assembled
JavaScript or arbitrary getters.

### Mixed record modules through Aeneas

`scalar-unit-emit aeneas sections.json selection.json out.mjs --record-module`
assembles independent sections with one Oxc builder. Each section supplies
its role, ordered root slots and an exact functional JSON document. The
[reader](src/compilation/record_module.rs) requires a complete partition
of the public names from a single extraction. It checks the same LLBC and
Lean inputs for every section. Cross-section calls, host imports and
renamed exports are outside this profile. The scalar export command
alone still refuses the whole input.

The [all_complex fixture](../tools/aeneas_record_module.mjs) uses the
original thirteen functions in nine sections. Lean checks the source,
callees and exact functional bytes for each section. Changing the wrapping
increment with consistent bytes breaks the source claim. Stale bytes fail
independently. Vector push requires room for one more array element.
The live update, argument and result checks still require Charon evidence.

The [runtime checks](../tools/aeneas_record_module_cases.mjs) compare the
retained emitter, packaged LLBC and Aeneas against native Rust and exercise
aliases, changing getters, throwing setters and retained writes in Chromium.
Strict TypeScript checks the public surface. Repeated output checks cover
JavaScript and declarations. The section proofs leave the assembled
JavaScript and observable browser effects outside their scope.

### Named event and timer factories through Aeneas

The explicit command is
`scalar-unit-emit aeneas unit.json selection.json app.mjs --host-bindings emitter/NAMED-CALLBACK-HOSTS.json --functional-callbacks`.
It selects an entire constructor and handle projection under the approved
factory policy on a 64-bit target. The ordinary route still refuses the
higher-ranked callback parameter.

The [projection](src/llbc_unit/aeneas_callbacks.rs) checks original
function-item casts and single-use transfers before giving each factory
call a distinct occurrence number. A number identifies a registration
within that input. The same handler may have several registrations.
Projecting only its declaration ID can cause the pure translator to
reuse an earlier host result and omit a call.

The [source check](../tools/aeneas_named_factory_source.mjs) reconstructs
the constructor, getter, optional forwarder and checked increments from
the generated Aeneas definitions. Lean checks their equations and the
functional document bytes. The constructor refers to the two declared
host imports. The [reader](src/compilation/named_callbacks/functional.rs)
requires the original Charon authority for target identity, call order,
host mappings and live effects. Both routes use the same Oxc module builder.
The reader checks the document against the source bindings. Kernel checks
run separately during verification.

The [two fixtures](../tools/verify_aeneas_named_factories.mjs) cover
ordinary and compact output, different layouts, forwarded arguments and
repeated target identity. They compare typed exports and live callbacks,
including re-entry, updates, overflow and interrupted registration. The
proofs leave the higher-ranked projection, host behavior, JavaScript
printing and public object observations outside their scope. The stricter
late invalid-input checks of the shared callback path still apply.

### Fixed array lookups through Aeneas

A whole scalar unit exported with `--closed-calls --source-target64
HEADER SOURCE.llbc MODULE.lean` can select an element of a private fixed
u32 array. Use that document with the ordinary opt-in
`scalar-unit-emit aeneas INPUT MANIFEST OUTPUT.mjs` command. The manifest
must bind the original LLBC and Lean bytes to the same 64-bit target.
No public array, reference or usize parameter is added.

The [reader](../proof/ExportAeneasScalar.lean) checks the elaborated
`Array.index_usize` and `Array.make` declarations, a matching literal
extent of 1 to 256, and a complete list of u32 values. Elements may be
literals, parameters or computed locals. Checked element arithmetic,
index arithmetic and any preceding lookup stay in their original
sequence. The [compiler](src/aeneas_core.rs) uses Core’s immutable
`Array` and `ArrayGet`. It preserves the full usize until the bounds check.

[The lookup lemma](../proof/AeneasCalls.lean) relates the extracted
operation to the model, including out-of-bounds failure. The
[unchanged five-function fixture](../tools/llbc_temp_arrays.rs) exercises
repeated values, checked arithmetic, and two reads followed by addition.
Its generated source, callee and document claims are checked with Lean.
A change to one parameter is tested with coherent replacement bytes
as well as a stale document. The scalar-only JsCore reader continues to
decline the new operation. The claims do not cover Oxc printing or JS
execution.

The [comparison](../tools/aeneas_live_index_compare.mjs) checks the
JavaScript hashes for the two frontend schedules separately. The
frontend schedules order private construction and the widening cast
differently. Their TypeScript declarations must match byte for byte.
[Runtime checks](../tools/aeneas_fixed_array_checks.mjs) compare the
frozen emitter, LLBC and Aeneas, including invalid scalars, signed zero,
and Rust panics.

### Signed elements on the live vector paths

The two explicitly selected live modes also accept `Vec<i32>` at a
top-level argument. The [signature reader](src/aeneas_core/signed_signature.rs)
keeps this type local to these modes. A read takes a constant or a checked
u32 index and returns i32. An update transfers the input or appends one i32.
The ownership check and capacity premise above apply to these operations too.
Signed record vectors, signed arithmetic on two reads, multi-push chains
over signed elements, removal and floating elements remain outside this path.

The [unmodified numeric vector fixture](../tools/cli_equivalence/numeric_vectors.rs)
provides five signed roots. Its native rows supply the original values
before and after removal. Only the read, first element, push, owned push
and transfer comparisons count. The [runtime checks](../tools/aeneas_signed_vector_checks.mjs)
exercise signed endpoints, a changing element, negative zero, exact receiver
identity and throws at each observed step. The source mutation chooses a
declaration by its full identity because a borrowed and an owned push share
the same functional body.

### Signed word conversion through Aeneas

Use `--closed-calls --signed-casts` on the exporter and
`--signed-casts` on `scalar-unit-emit aeneas`. Each public root must
convert a single argument directly from i32 to u32 or from u32 to i32.
The signed input guard rejects negative zero. The unsigned guard accepts
it, and the cast produces positive zero. Both guards reject fractions.
The [functional model](../proof/AeneasScalar.lean) uses the pinned
`IScalar.hcast` and `UScalar.hcast`. It proves reduction modulo 2³²
for the unsigned result and the signed representative of the same
bits for the reverse direction. The [reader](src/aeneas_core/signed_casts.rs)
checks the argument, width, result, complete function list and operation.
Lowering reuses Core’s signed numeric cast and Oxc.

The [fixture](../tools/aeneas_live_product_fixture.rs) still refuses a
cast as a signed field projection. The explicit cast mode has separate
source, callee, exact document, forged argument and invalid selection
checks. The proof concerns the functional model. JavaScript and its
public guard have separate differential checks.

The [mixed numeric source](../tools/signed_float.rs) has thirteen
selected integer roots in four checks. The two casts, nine arithmetic
and comparison roots, and signed match use explicit functional profiles.
The [remainder](../tools/aeneas_guarded_rem.mjs) also needs the original
Charon guard. At `i32::MIN % -1` the pure Aeneas value is zero while Rust
panics. The check keeps both equations and rejects a swapped guard.
These checks use selected Charon roots. Whole-file extraction including
the floating-point functions remains open.

### Scalar Option returns through Aeneas

The `--closed-calls --option-values` exporter and the
`--option-values` compiler flag select direct and conditional moves into
`Some`. A Boolean argument may select either arm. Signed payloads use
`checked_rust_options`. Owned String payloads use `checked_rust_text`
with the Rust String guard. They require separate units because these
boundaries admit different inputs. The result is either `null` or a
fresh object with a `value` field. Empty strings and signed zero-valued
integers are present payloads.

The [reader](src/aeneas_core/option_values.rs) checks the guard slot,
payload slot, branch polarity, missing-value tag and result type.
[The fixture](../tools/aeneas_option_values_fixture.rs) includes the
unchanged optional text file and covers both payload kinds.
The [verification](../tools/aeneas_option_values.mjs) checks both
source documents, including changed payloads with coherent replacement
bytes. The browser exercises invalid argument order, malformed Unicode,
scalar bounds and object identity. The result constructors exclude input
options, record fields, callback effects and mutable writeback.

The same explicit mode accepts a separate unit of direct `Option<String>`
presence tests with opposite Boolean arms and the `checked_rust_options`
boundary. The caller cannot access or forward the payload. The public
guard validates one own `value` read for a present input. The [test](../tools/aeneas_text_presence.mjs)
selects `absent` from the unchanged [typed host](../tools/typed_host.rs).
The source, callee and exact document certificates cover the functional
match. Node and Chromium check the observable guard and getter exceptions.
This discriminant profile excludes both effectful exports.

A separate guarded query profile selects `find` from that same unchanged
crate. The Aeneas exporter takes the checked 64-bit source artifacts,
`--host-optional-text` and one declared opaque host. The shared emitter
requires the same source binding, the checked Option ABI and
`--host-bindings emitter/src/optional-text-host.json --host-optional-text`.
It checks a local free caller, the standard nested Option and String
declarations, and the authorized opaque signature. A skipped call returns
`null`. A taken call returns a fresh `{value: reply}` without observing
the checked platform's inner `null | {value: string}` reply.

The [query checks](../tools/aeneas_text_query.mjs) pin the opaque host
assumption in the caller and callee proofs, check exact document bytes
and reject altered declarations, callees, replies and bytes. JavaScript
identity, exceptions and re-entry are differential Node and browser tests.
The host implementation, extraction and JavaScript lowering remain outside
these proofs.

The [combined test](../tools/aeneas_hosted_values.mjs) uses the explicit
`--hosted-values` profile with the same 64-bit source binding and reviewed
table. It compiles `find`, `absent` and `evaluation_order` into one module
and keeps the scalar choice helper private. Straight-line calls can bind
words from a checked import or a pure two-word choice. Each append uses
a previously computed word and the latest fresh vector. The sequence has
at most 32 bindings and a final append, so it cannot reach the dense
array capacity limit. Helpers cannot borrow or return the vector.

Lean checks all four source and callee equations and the exact combined
document. Each equation uses the common resolver, which depends on the
two declared host operations. Altering a call argument with matching
bytes, substituting the host decoder or leaving stale bytes must fail at
the intended claim. Both build profiles run against the original emitters
in Node and Chromium, including exceptions at each host call and nested
re-entry. This selection still requires the original Charon metadata.
It adds no general mutable vector, arbitrary callback or host guarantee.

### Static host text passed directly to a sink

The [host check](../tools/aeneas_static_text.mjs) extracts the unchanged
[counter host](../src/host.rs) as one unit. The exporter requires
`--closed-calls --source-target64 … --static-text-host --host-declarations …`.
The Aeneas emitter requires `--host-bindings counter-host-bindings.json
--static-text-host` and an ordered scalar manifest with both source files.
The normal command retains its previous refusals.

The Aeneas body passes the input word to a formatter, then passes a
promoted label and the returned text to a void sink. The original Charon
declarations and call sites still supply the erased static lifetime,
borrow, builtin and import facts. The checker follows copies of both
arguments and requires the original UTF-8 label. Only the Aeneas bodies
reach code generation. Neither arbitrary imports nor escaping borrowed
results are supported. Pure siblings include an explicit panic and an
indexed fixed array. A panic message in a trap block is not a host call.

Lean checks the three source and callee equations and exact functional
document bytes. The equations depend on both declared hosts through the
shared resolver. The byte claim has no foreign assumptions. These checks
do not prove extraction, host behavior or JavaScript generation. Node
and Chromium exercise the real browser adapter against the original
emitter and shared LLBC. Separate Node imports test re-entry, exception
identity and malformed replies. Checked profiles reject non-string and
ill-formed UTF-16 replies before calling the sink. The original emitter
trusts the host here, so that extra refusal is a boundary difference.

### Option fields in fresh records

With `--closed-calls --option-values`, the exporter also recognizes
flat record results over u32 and Boolean inputs. Both branches must
construct the same record. An optional field is present on exactly
one branch. Every plain field must move the same argument on both.
Record inputs, arbitrary Option parameters and stateful updates stay
outside this mode.

The existing scalar consumer reads this document with
`checked_rust_scalars` and no extra emitter flag. The outer object
and every present wrapper are fresh, including for zero and false.
The [same Rust fixture as the LLBC CLI](../tools/cli_equivalence/option_fields.rs)
runs through both Core interpreters and both Oxc emitters.
[Validation](../tools/aeneas_option_fields.mjs) includes a forged
Boolean selector with coherent bytes, stale bytes, ordinary export
refusal and native results. The [browser checks](../tools/aeneas_option_field_checks.mjs)
mutate individual results and verify argument failure order. The
[allocation model](../proof/OptionalRecordBoundary.lean) describes
the returned values and fresh identities independently of JS printing.

### Scalar Option inputs returning Rust Result data

Select `--option-results` on the closed Aeneas exporter with its 64-bit
source target and on `scalar-unit-emit aeneas` under `checked_rust_options`.
The admitted shape is one direct match on the first parameter, a scalar
Option, with direct Ok or Err constructors carrying a u32 or bool literal,
payload or scalar argument. Rust Err is a successful evaluation carrying
data. The ordinary mode still refuses these inputs.

The functional branch values determine the new Core body. Its live receiver
also needs the matching Charon declaration. In particular, Some(_) does
not read the payload after validation. Bound Some(x) reads it again after
the other arguments have been validated. Both the Rust control flow and
the typed operands have to match before emission. Invalid late payloads
can be rejected more strictly than in the original emitter.

The option_results.rs comparison checks native Rust, the original emitter,
packaged LLBC and Aeneas outputs, separate repeat bytes, declarations,
reentrant getters and exact exception prefixes. The LLBC branch may carry
extra unused parameters. Lean checks the extracted pure source, callees
and exact interchange bytes. These claims exclude arbitrary JavaScript
getters and do not prove the Charon or Oxc lowering.

### Match Rust Result inputs through Aeneas

Select `--result-inputs` on the closed exporter with the 64-bit source
target and on `scalar-unit-emit aeneas` under `checked_rust_scalars`.
The first argument must be a Rust Result with u32, i32, bool or flat record payloads.
The success arm can also carry unit when the error is u32 or bool.
At the JavaScript boundary, `Ok(())` requires an own `ok` property containing
`undefined`. The unit arm cannot project a scalar. Unit errors remain excluded.
A branch can return a scalar or construct a Result with u32 or bool
payloads. Its operand is a checked literal, the arm's payload or a scalar
argument. Signed literals carry their i32 bounds in Lean. The reader checks
the signed range before constructing a Core constant. The outer Aeneas
evaluation can still fail. The
[decoder](../proof/AeneasPrivateDecoders.lean) checks only the active
payload and has round-trip and soundness lemmas.

The [reader](src/aeneas_core/result_inputs.rs) builds independent Core
blocks and checks their binding, constructor and operand against the
original Charon branches. This comparison matters for JavaScript callers.
A getter can change which property exists during validation. Dispatch
observes the current tag. A wildcard can skip a late read that a bound
payload requires. A changed tag, projection or branch in the document
must agree with the source witness before any output is written.

One checked operation is admitted inside a branch. A bound u32 payload
can be added to a u32 argument and returned directly. The witness must read
the selected payload once after dispatch, add the specified argument with
checked overflow and return that sum. Returning the argument or swapping
the operands fails the check. Overflow after the live read raises the Rust
panic. The [unit and arithmetic fixture](../tools/cli_equivalence/unit_results.rs)
checks both tags, changed getters, reentry, exception identity and signed zero.
Its subtraction forgery has a valid byte certificate but fails the original
addition's source equation.

There is a boundary difference for malformed u32 payloads. A getter
returning `-1` or `2 ** 32` makes both shared routes throw on the first
read. The original emitter tests integrality, lower bound and upper bound
on separate reads. It can call a second getter, propagate its exception,
or accept a later in-range value. The [unit controls](../tools/aeneas_unit_result_checks.mjs)
check each route separately and report these counts outside the matching
histories. The stronger shared check remains in place.

The `result_inputs.rs`, `returned_results.rs` and `signed_results.rs` tests
cover both Rust arms, reentrancy, getter exceptions, strict declarations and repeated
emission. Source, callee and exact document claims cover the extracted
pure program. The live observation checks and browser replay are separate
evidence. Arbitrary branch computations and effectful calls are outside
this mode.

For a flat record, the branch must return a single scalar field of the
bound payload. The checker links the top-level nominal declaration, ordered
public fields and types to the Rust source. The live adapter observes the
selected row once after testing the current tag. Validation can have seen
different rows. The `result_records.rs` tests change the tag, replace the
row, reenter from a field getter and throw at each observation. Lean checks
both per-record codecs in addition to the source and document claims.

### Borrowed text returning a Rust Result

Pass `--borrowed-text --text-results` after the closed 64-bit source target.
The scalar unit uses `--text-results`, `checked_rust_text` and both original
LLBC and bound Lean source bytes. A boolean selects either an owned copy
of the borrowed string or a u32 error from a literal or argument. The
[reader](src/aeneas_core/text_results.rs) checks the argument positions,
branch order, single successful transfer and error value. Charon still
authorizes the borrow, standard conversion, release and unwind schedule.
Moved String inputs remain outside this mode.

The [test](../tools/aeneas_option_results.mjs) keeps the pristine extraction
and binds the exact standard conversion declaration to the existing
[UTF-8 model](../proof/AeneasBorrowedText.lean). Conversion failure is an
outer evaluation failure, separate from the Rust error returned as data.
Lean checks the bound callees, source equations and exact document bytes.
Native, browser and strict declaration tests exercise the eight existing
[text cases](../tools/cli_equivalence/text_result_flow.rs), including
guard order and negative zero. These tests do not establish correctness
of the standard library binding, extraction or JavaScript printing.

### Fresh owned text from a promoted literal

The [unchanged owned-text fixture](../tools/llbc_owned_text_fixture.rs)
returns a `String` directly or moves it into a new record. The explicit
`--source-target64 --borrowed-text --owned-literals` path requires one
closed literal conversion and optionally its zero-argument caller.
The public result is owned. Each call constructing a record must produce
a distinct object.

This path still uses Charon evidence. The [quotation check](../tools/aeneas_promoted_printer.mjs)
ties the broken raw spelling to the original bytes before binding the
pinned `String::from` model. Lean checks the corrected source, callee
equations and exact document. The [reader](src/aeneas_core/owned_literals.rs)
checks the conversion target, global metadata, nominal layout and move.
It reuses the shared String ownership check for normal and exceptional
cleanup. Only the Aeneas document supplies Core operations.

The [fixture](../tools/aeneas_owned_literals.mjs) exercises malformed
ownership, target, UTF-8 and record witnesses. It checks a coherent
forgery against the source and stale bytes against the original proof.
Native, reference, LLBC and Aeneas observations include a write to the
first returned record followed by a fresh call. Rust extraction, the
projection, ownership checker and generated JavaScript remain outside
the Lean theorem.

### Bounded reduction of a private vector observation

The [original Rust fixture](../tools/llbc_private_vector_observation_fixture.rs)
constructs a private vector, reads each row and returns a word for a Boolean
input. The [opt-in reduction](../tools/aeneas_finite_vector.mjs) works on
fresh extraction in the verification tools. The ordinary exporter continues
to refuse the allocation and the pinned printer still needs a correction
for promoted strings. The correction checks the spelling against both
length fields, the UTF-8 bytes and the immediate conversion of each borrow.

The check accepts a closed three-function call graph with one Boolean
root, a nullary constructor and a shared-row consumer. The constructor
has two to eight promoted strings. Only a complete reduction for both
inputs can supply the two candidate words. Lean applies the bounded
append theorem at each push, unfolds the loop once per row plus the
exit test, and proves the result for arbitrary Boolean input. The final
certificate checks the resolver, the scalar tree against the original
function and the exact functional JSON bytes. Only then does the driver
invoke the fixed-width Core/Oxc reader. The vector never crosses the ABI.

The [controls](../tools/aeneas_finite_vector_check.mjs) include another
three-row program with distinct outcomes, malformed Charon identities,
a false branch result with coherent bytes, a wrong callee and stale bytes.
Native execution, strict declarations and browser comparisons are separate
checks. Charon and Aeneas extraction, the printer correction, ordinary
JavaScript generation and the runtime remain outside this proof.
This technique does not handle mutable arguments, host effects, arbitrary
vector loops or inputs with an unbounded domain.

### A promoted text choice consumed by a private call

The pinned Aeneas printer emits an invalid Lean escape in the
[original fixture](../tools/llbc_promoted_str_fixture.rs). The
[projection](../tools/aeneas_promoted_printer.mjs) matches both
`toStr` operands to the original promoted Charon globals in branch
order. It checks the exact printer spelling and UTF-8 lengths, then
quotes the scalar contents for Lean. Raw and corrected modules are
retained separately. This is an assisted extraction.

With `--source-target64`, `--borrowed-text` and `--promoted-choices`,
the closed exporter admits a boolean choice of two literal strings
passed with a u32 literal to a private function returning its second
argument. The public result is a u32. The
[reader](src/aeneas_core/promoted_choices.rs) checks the source binding,
both pointer lengths and the named call. It follows the two paths in
the typed Charon witness, including the selector, copies and arguments.
The private helper must return its second parameter. Only the Aeneas
document supplies the emitted program. The borrow stays private. Both branches return the same word, so runtime observations
alone cannot distinguish a corrupted string. The
[checks](../tools/aeneas_promoted_choices.mjs) mutate the literal, the
source metadata, condition, private helper and scalar argument separately. Lean checks the
corrected source, both callee roles and exact document bytes. The Rust
extraction, printer projection and typed Charon comparison remain
outside that proof. The JavaScript checks compare repeated emission and
runtime behavior. They provide no general proof about printed JavaScript.

### Live record updates through Aeneas with a Charon witness

Use the existing closed-call exporter with the checked 64-bit source
target. Select `--live-record-updates` on the Aeneas scalar-unit CLI
with a scalar boundary and the exact original LLBC and Lean bytes.
The [reader](src/aeneas_core/record_updates.rs) checks the original
borrow, field layout and store order. Two existing patterns return unit.

* A nested replacement follows the original child projections after
  validation. Unchanged siblings in the functional result add no live
  reads. The last write reaches the observed child object.
* A sibling replacement reads one field, assigns that value to a
  different field and replaces the first field with the argument.
  Both setters run in Rust order. A throwing second setter leaves the
  first write visible.

An extracted record result alone cannot authorize either operation.
The Rust witness checks the mutable place and ordered operations.
The [model](../proof/LiveRecordUpdates.lean) assumes that schedule and
proves stable pair and path results plus failure and state propagation.
The [fixture](../tools/aeneas_record_updates.mjs) also checks the
actual four source and callee equations, exact document, forgeries,
native results and strict declarations. The [browser checks](../tools/aeneas_record_update_checks.mjs)
exercise changing child identity, setter reentry and exceptions.
A sibling getter returning a malformed word after validation can still
write that value in the older emitter. Both shared paths reject it
before writing. General mutation, alias and JavaScript preservation
remain open. Production selection stays unchanged.

The [flat update reader](src/aeneas_core/record_updates/flat.rs)
also handles u32 assignment, Boolean toggle, a word copied from a
shared argument, and a two-word exchange in either order. A by-value
Rust record can be assigned a word and then read at the same field.
The live JavaScript ABI makes both operations observable on the caller's
object. The getter can even return a different word. A separate scalar
companion must match the original checked u32 offset.

The [field store fixture](../tools/aeneas_field_stores.rs) keeps the
functional ambiguity visible. Both exchange orders and fresh construction
return the same extracted fields. Likewise, ignoring the receiver and
returning the argument gives the same pure value as assignment followed
by a reload. Only the original by-value construction and unused receiver
qualify for the corresponding read-only `--live-products` paths.
A direct move uses the same read-only CLI option. The original argument
must be moved directly to the return place and retired. Both Core bodies
must return that argument without another operation. This path reuses the
validated receiver. Reconstruction produces a fresh object
even when the fields happen to be equal.
The pure result cannot authorize a write or decide its position.

[Translation validation](../TRANSLATION-VALIDATION.md#live-record-stores)
checks the ordinary JsCore heap and source equations. The
[runtime controls](../tools/aeneas_field_stores_cases.mjs) separately
exercise receiver identity, aliases, reentry and exceptions at every
observed step. Three malformed late reads in the copy case
(`null`, `-1`, `2 ** 32`) still differ. The original emitter writes
the observed value, while both shared paths reject it before assignment.

For a direct replacement of the sole field of an i32 record, add
`--signed-stores` after the source target arguments to the exporter.
The same `--live-record-updates` consumer requires a mutable borrow,
one signed assignment from the value parameter and a unit return.
A separately checked owned function with the same functional result
fails this check. Signed writes do not enable signed fields in other
record documents or authorize a sibling copy. The signed fixture checks
the two complete source documents, a changed-field forgery, strict
signed bounds including negative zero, reentry and setter failures.

For a direct `&str` replacement of a single owned String field, use
`--text-stores` after the source target arguments and select
`--live-record-updates` with the checked text boundary. The fixture
preserves the unlinked module and its refusal, then binds only the
pinned standard conversion to the existing checked text model. The
header binds the resulting Lean module and the original Charon bytes.
The live path validates the borrow, conversion, destination, destructor
and unwind edges. It reuses the LLBC lowering for one copy and one write.

Rust can assign the local unit return immediately after the write or
after retiring the moved temporary. The order of the external write and
all cleanup steps stays fixed. The Lean model shows that moving a silent
unit assignment across retirement preserves the modeled outcome. It
assumes the checked schedule and does not model allocation or prove the
full Rust destructor implementation. Browser controls cover Unicode,
receiver identity, reentry, and an exception after the setter commits.

### Live scalar Option fallback, choice and addition

The opt-in `--option-inputs` profile checks a scalar fallback, an ordered
choice between two optional Booleans, or a checked sum of a present u32
with itself. It also permits a checked u32 addition by a literal alongside
the optional roots. The ordered choice keeps a present false and skips the
second match. The sum preserves None and can fail on overflow.

The [input checker](src/aeneas_core/option_inputs.rs) compares the
extracted body and the operations from the bound Charon source. It
requires the original public Rust declaration, ordered parameters,
typed copies, projections and checked arithmetic. The Aeneas proof
describes stable Rust values. The live boundary uses the shared LLBC
option operations so validation and subsequent payload reads remain
distinct. Tests cover changing getters, aliases and exceptions at the
observation that raised them.

For each of the three groups, three deliberately malformed late reads
are compared separately. The shared path rejects an invalid value on a
later read even when the old emitter trusts it. These cases remain
observable differences.

### Internal enum conversions

With `--enum-results`, the Aeneas closed-call exporter and scalar unit
reader accept `u32 -> u32` observers of internal `Result<E, ()>`
conversions. The success payload is a fieldless enum with checked
`u32` discriminants. The input and returned tags can differ. Conversion
runs before the result match, including any checked assertion used to
construct the error. A failed assertion aborts before the error arm.

The [original fixture](../tools/try_from_enum.rs) exercises two distinct
layouts, overlapping discriminants and a rejection that can panic.
The [verification harness](../tools/aeneas_enum_results.mjs) checks the
source equations, enum observations, callees and exact document bytes.
Rust validates the ordered roots, layouts and payload slots. Public enum
and Result exports remain outside this mode. The mode does not establish
a kernel proof for the emitted JavaScript or the upstream extraction.

### Scalar constructors of a local enum

The explicit Aeneas `--payload-outputs` option accepts one public top-level
constructor function with `bool` or `u32` parameters. It may select a
variant by a Boolean argument or by comparing a word argument with a
literal. Payload fields come from parameters or literals. The monomorphic
enum must have 2–32 variants, at least one with data, and at most 16
Boolean or word fields per variant. A unit arm has an empty payload.

For example, the original [shape](../tools/payload_enum.rs) builds
`Shape::Rect { w: a, h: b }` when `kind == 1`. Its checked functional tree
puts those two arguments in order in the second payload slot. Exactly
one slot is present. The public result for `shape(1, 6, 7)` is a fresh
`{ $tag: "Rect", w: 6, h: 7 }`. The private slots never appear in the
declaration or the value returned to JavaScript.

The [exporter](../proof/ExportAeneasScalar.lean) proves the constructor
tree against the extracted declaration, callees and exact document bytes.
Lean erases the distinction between two positional fields and two named
fields. The [layout check](src/compilation/payloads/word_outputs.rs)
therefore requires the paired Charon and Lean source files, bound to
the same 64-bit target. It checks the public declaration, parameter and
result identities, variant order, field types and positions before
restoring Rust labels for the shared tagged boundary. Charon supplies
layout evidence. The control flow comes from Aeneas. The
[fixture](../tools/aeneas_word_outputs.mjs) includes a byte-consistent
wrong-field forgery, the independent `sums_1` input, and comparisons with
native Rust and both prior emitters. The ordinary reader still refuses
this envelope. Enum inputs, nested payloads and calls require separate
support. Source pairing, upstream extraction and the emitted JavaScript
remain outside the constructor theorem.

### Nested output constructors

The separate `--nested-payload-outputs` mode checks a scalar entry that
chooses a variant and may call a scalar helper to construct one child.
The child may be another payload enum or a fieldless tagged enum. Use
this flag with `--closed-calls --source-target64 HEADER SOURCE.llbc MODULE.lean`
and the same flag on `scalar-unit-emit aeneas`. Bind both original inputs
in the scalar manifest. The flat output profile still refuses a nested
field.

In [the original Rust example](../tools/payload_enum.rs), `event(0, 1, 37, false)`
calls `shape(1, 37, 1)`. The outer result is a fresh `Draw` with a fresh
`Rect` whose width is 37 and height is 1. A signal carries a tagged
`Light` and its original delay. The [reader](src/aeneas_core/nested_outputs.rs)
checks that each constructor activates one row and places its bound
helper result exactly once. [Layout validation](src/compilation/payloads/nested_outputs.rs)
matches local type identities, variants, positional fields and all three
function signatures against Charon before restoring Rust field names.

[The test](../tools/aeneas_nested_outputs.mjs) checks the extracted
caller and helpers, exact document bytes and independently changed
branches. It compares the public values, fresh identities, invalid
arguments and declarations across native Rust and JavaScript where
applicable. These proofs cover the functional document. Input pairing,
field label recovery and JavaScript behavior have separate checks.
The constructor profile accepts only scalar arguments.

### Nested enum reads

Use `--nested-payload-reads` with the same source and target arguments
as the constructor profile, and request this mode on the scalar emitter.
It accepts a single by-value tagged input, a match on a child, and one
private helper that reads a child. Both functions return `u32`.

For example, [score](../tools/payload_enum.rs) applied to
`Draw(Circle(2), false)` calls `size` and returns 5. In JavaScript the
flag may be a getter. If the first two reads after validation give
`false` and then `true`, the original Rust match falls through to 3.
The helper must never run on this path. An empty shape has no fields,
so Aeneas can reconstruct its nullary constructor. In the live module
the helper needs a fresh read of the original field. The [lowering](src/compilation/payloads/live/nested/lower.rs)
recovers this place only in the corresponding selected arm.

The functional document supplies the program. Charon separately supplies
nominal layouts and an observation witness. The [comparison](src/compilation/payloads/live/nested/trace.rs)
checks captures, reads, branches, helper calls, checked operations and
terminal results on both live graphs before emission. It discards copies
and block parameter renaming. A disagreement refuses the whole module.
The Lean certificates cover the caller, helper and exact document bytes
for stable inputs. They do not prove the live comparison or the JavaScript
printer. [Node and Chromium](../tools/aeneas_nested_reads_cases.mjs)
exercise changing receivers and throw at each read. Both shared routes
also reject three invalid late getter values that the original emitter
returns. This remains a boundary difference.

### Multiple public payload functions

`--payload-module` accepts an ordered JSON array of exact functional
document strings and a single manifest. Select at least two public
functions from the same extraction. Each export keeps its original
name and slot. Constructors and observers use the same admission checks
as their individual modes. A mismatched root, source pair, role or live
observation rejects the entire output. The [assembler](src/compilation/payloads/live/group.rs)
keeps the checked calls local to each document and builds a single
Oxc module. Private helpers can occur in several sections.

[The module test](../tools/aeneas_payload_module.mjs) compiles all eight
public functions in [the unchanged Rust file](../tools/payload_enum.rs).
It checks the four earlier proof receipts from the same build against
the current input hashes and Lean completion records. It exports and
checks the other four functions afresh because their single-function
tests use another namespace. The combined tests replay all eight
individual histories, including getter interruptions, then pass
public results between exports. Twelve invalid late reads across four
observers still get stricter checks than in the old emitter.

This profile uses paired Charon and Aeneas inputs. The individual Lean
theorems cover functional programs and their exact JSON documents.
Module assembly, the live checks and JavaScript printing are separately
tested. The production command continues to select the original emitter.

### Live unary payload matches

The separate Aeneas `--payload-reads` mode accepts a single public
by-value enum input with an exhaustive match, optionally forwarded once
to a helper. Each arm returns a u32 literal, a bound u32 field or the
checked sum of two bound fields. The [exporter](../proof/ExportAeneasScalar.lean)
checks the constructor and binder positions and emits the pure match
in nominal order. Lean checks the functional source and callees and the
exact document. The [reader](src/compilation/payloads/live/tagged.rs)
requires the paired Charon declarations, nominal labels, forwarding
arguments and matching arm computations in the same observation order.
A repeated use of a single binding captures its value once. Two separate
source observations of the same field are outside this contract.

The public boundary validates the object first. The match then reads
the live tag once and only the fields of the selected arm. The
[regressions](../tools/aeneas_tagged_reads.mjs) cover the direct
`sums_0` match and `payload_enum::perimeter` through its borrowed helper.
They compare every tag transition and throwing prefix in Node and
Chromium. An invalid tag or field returned *after* validation still
causes a stricter refusal on the shared paths. These cases are separate
from valid-input parity. Nested patterns, multiple inputs and arbitrary
calls remain excluded. The source pairing, live specialization, browser
observations and JavaScript bytes are outside the pure Lean theorem.

### Scalar Result returns

The opt-in `--scalar-results` mode handles pure Rust values, a direct observer and short chains of checked calls.
A Boolean can select between directly constructed results whose payloads
are parameters or literals of type `u32` or `bool`. Success may also
carry `()`. A comparison between `u32` parameters can select a checked
addition or subtraction followed by `Ok` or `Err` of the bound value.
Only the selected branch runs. An arithmetic trap aborts before the
constructor. Returning `Err` is ordinary data.

The [unchanged checked subtraction](../tools/result_try.rs) returns
`{ err: 5 }` for `(2, 7)` and `{ ok: 5 }` for `(7, 2)`.
A two-word observer can call a checked producer with both parameters
and immediately match its `Result<u32, u32>`. The success arm replaces
one literal and otherwise returns the payload. The error arm adds a
checked literal to the missing amount. For example, `recover(7, 7)`
returns 100, `recover(2, 7)` returns 1005 and `recover(0, u32::MAX)`
panics in that addition. The producer may be private. The match runs
only after the producer succeeds and binds the selected payload.

For `Result<u32, u32>`, one to eight calls to two-word producers can
propagate errors with Rust's `?` and finish with a checked sum or
difference. The extractor checks the pinned `Try::branch` and
`FromResidual` implementation, including the identity conversion.
Each success adds a payload in scope for later calls. The first
error returns immediately. For example, `chain(8, 3, 2)` returns
`{ ok: 8 }`, `chain(8, 3, 7)` returns `{ err: 2 }` and
`chain(u32::MAX, 0, 0)` panics on the final addition.

A single two-word producer can also feed a
`Result<Result<u32, bool>, u32>`. The caller propagates the original
error and compares a successful payload with a literal. Equality
constructs the inner Boolean error. Otherwise the inner success carries
the payload. The unchanged `nested` function returns `{ err: 3 }` for
`(4, 7)`, `{ ok: { err: true } }` for `(4, 4)` and
`{ ok: { ok: 3 } }` for `(7, 4)`. The success branch alone invokes the
inner packing helper. The helper follows all source functions, including
a private producer when the consumer is the only selected export.

For a checked `From<u32>` conversion, the exporter resolves the source
dictionary and checks the selected implementation as a private callee.
The error arm passes the original word to that callee. The admitted
implementation adds a literal with overflow checking, then constructs a
single-field nominal record. The unchanged `widen(1, 4)` returns
`{ err: { code: 4 } }`. The conversion in `widen(0, u32::MAX)` overflows,
while `widen(u32::MAX, 0)` succeeds without invoking the converter.
If a nested Result shares this module, its private packing layout follows
the source record. The two layouts have distinct identities.

The [direct examples](../tools/aeneas_scalar_results_fixture.rs) exercise
two layouts in one module, including `{ ok: undefined }`. The emitter
uses Core's checked Result and the same two-slot elimination and typed
Oxc boundary as LLBC. The JavaScript boundary retains the reference
emitter's signed zero for `checked_sub(-0, 0)`.

The [fixture](../tools/aeneas_scalar_results.mjs) checks extracted
equations, callees and exact functional JSON bytes in Lean. It also
checks stale bytes and coherent changes to a constructor, literal or second call.
The public emitter validates the typed document and ordered selection.
The proof runs separately. Neither that certificate nor the runtime
comparisons establish general preservation through Oxc. This mode
refuses Result parameters, other nested layouts, host calls and other residual conversions.

### Mixed reads and edits of the same record

The explicit `--mixed-products` mode accepts a closed module with one
flat record layout, u32 arithmetic readers and mutable record updates.
It requires the complete ordered root set and the same checked source
binding as the separate modes. It classifies each root once. Both the
arithmetic reader and the update reader must accept their section and
agree on the layout. The backend links them in one Oxc AST and uses the
original export order. There is no call across the two sections.

The [mixed fixture](../tools/aeneas_sections.mjs) regenerates all source,
callee and document claims together. A coherent change to an operand
must fail the source theorem. Refusals include a changed receiver, a
shared loan in place of the writable one, a missing role, a changed
operator, conflicting exports and stale source bytes. [Browser replay](../tools/aeneas_sections_cases.mjs)
reenters the setter through a getter with both separate and aliased
receivers.

[The JavaScript checker](../proof/JsCoreFlagged.lean) checks the numeric
tag and Boolean field in both the decoder and the writable entry point.
The fixture proves each export separately and checks the exact combined
browser module. It covers ordinary records, rejected arguments, arithmetic
failure, the returned heap after a store and both arguments referring to
one record for the two readers. Eighteen JavaScript mutations must fail
the kernel checks. The stable heap model excludes live getters and
reentry. The browser checks cover those effects separately.

### Optional records and live field reads

The explicit `--record-options` mode requires the original target binding
and at least one optional record operation. The functional document and
the [original caller](src/compilation/record_options/aeneas.rs) must agree
on a single flat nominal layout with Boolean or u32 fields. Reads project
one field from a present record and return a literal of that type when
absent. A Boolean argument can also select between a fresh record built
in field order and absence. The existing ABI uses `null` or a wrapper
with a `value` field. The same module can export an independent checked
offset after the original operand, operator and literal are authenticated.

A [two-input sum](../tools/aeneas_option_field_sums.mjs) may share this
layout. Each by-value formal contributes one u32 field in argument order.
The compiler checks the exact reads against the original caller and uses
the live record arithmetic backend. Both exports share one Oxc module.
The [mixed cases](../tools/aeneas_option_field_sums_cases.mjs) reenter
the constructor during a sum, use both aliased and distinct receivers,
and check the observable prefix and surviving changes on exceptions.
The emitted JavaScript is checked by repeated generation and differential
tests. The Lean source theorem does not cover the live JS behavior.

The [live checks](../tools/aeneas_record_option_checks.mjs) retain the
validation and projection order even when each getter returns a different
record. They check fresh result identity and throws at each observation.
A getter returning an invalid field after validation is a separate
discrepancy. Both shared paths reject it even where the original emitter
would let it through. The Lean certificate covers the functional source,
callees and serialized document. The live effects rely on the retained
Charon witness and executable comparisons.

### Independent Rust Result matches and live vector reads

The opt-in `--mixed-result-reads` exporter and reader bind all selected
functions to one 64-bit input. They require both a direct
`(Result<u32, bool>, u32) -> u32` match and a word-vector read with a
checked u32 selector. They accept multiple independent functions in
source order. Each export must use its own index. A caller can choose a
public alias. Calls between the two groups, extra helpers and hosted
operations remain outside this profile.

The [reader](src/aeneas_core/result_inputs/mixed.rs) checks the receiver
types before lowering the bodies. The [assembler](src/compilation/payloads/result_inputs.rs)
checks the Charon branches and the vector borrow and selector separately,
then emits one Oxc module. The stable functional equations do not model
mutable JavaScript getters. The [runtime cases](../tools/aeneas_mixed_result_reads_cases.mjs)
cover a changing Result tag, reentry across the two exports, full-width
bounds, exception identity and the order of validation.

The [fixture](../tools/aeneas_mixed_result_reads.mjs) pins the Rust source
from `mix_complex_flag_words_at`. It checks the source and callee equations
and the bytes of the functional document. Changing either the successful
payload or the index must fail the corresponding source theorem even
with a consistent byte witness. The JavaScript and declarations are
checked separately by repeated emission, strict TypeScript and comparisons
against the original emitter, shared LLBC and native Rust.

### Checked scalar offsets alongside vector operations

The opt-in profiles `--mixed-vector-reads` and `--mixed-vector-updates`
accept independent checked u32 offsets and require at least one vector
operation. A source root identifies its original declaration even when
the public filter changes order. The [source checks](src/compilation/word_vectors/mixed.rs)
require matching types, literal and arithmetic operation, the original
Copy witness and the correct vector receiver and borrow. Charon still
supplies the Rust move, borrow and release evidence.

The [mixed read cases](../tools/aeneas_mixed_reads_cases.mjs) observe
the order of validation, live length checks and element reads. They
include a proxy reporting a length of 2^32 at a `u32::MAX` selector,
reentry and injected throws. The [vector controls](../tools/aeneas_live_index.mjs)
require a spare-capacity premise for each pushing root and reject a
proof that silently drops it. Independent arithmetic and identity
transfers receive no such premise. The pure source, callee and serialized
document certificates complement the executable checks for live effects.
The mixed module byte pins check reproducibility. They do not establish
a general JavaScript execution theorem.

### Independent scalar exports beside live operations

The live profiles `--result-inputs`, `--live-front-removal` and
`--live-pair-updates` also accept independent checked offsets. The
[selection check](src/compilation/offsets.rs) keeps the original positions
and names when composing Result and removal exports. Mutable product
updates reuse the existing record compilation unit. Only a removal can
receive its vector length assumption. The original Charon body still
authorizes each live effect, including move versus mutable borrow.

The [live cases](../tools/aeneas_effect_companion_cases.mjs) check
reentrant payload reads, a changing vector length, removal through an
alias and a separate read after the setter. Injected exceptions must
preserve identity and all earlier writes. Five pairs each include three
cases where a validated accessor or splice later produces an invalid
value. Both shared routes reject those values. The original emitter
can return them or panic during later arithmetic. The replay records
that difference separately from agreement on valid inputs.

### Selected fields, nested reads and owned string cleanup

The opt-in source-bound `--live-products` route checks a Boolean choice
between two fields and checked sums or differences of two nested words.
It matches the original branch edges, receiver and field order. The
[layout check](src/compilation/payloads/live/functional/nested.rs) matches
qualified Rust types and their fields even when the frontends number
parent and child types in different orders. Each nested observation
starts again at the parent, so a getter can replace the second child.
The [field path tests](../tools/aeneas_field_paths.mjs) check source
equations, callees, the functional document and the four-export browser
module. The [path certificates](../proof/AeneasJsCorePaths.lean) connect
the exact JavaScript to the source for stable data properties in JsCore.
The checker also proves refusal of invalid modeled inputs. It checks each
single-export module independently and retains the original five-export
arithmetic certificate.
[LiveFunctionalFields](../proof/LiveFunctionalFields.lean) models the
selected observation and the order of effects.

The text boundary of the opt-in field update reader also accepts a
consumed record containing standard strings and unsigned words when
Charon confirms its actual terminal drop, place and cleanup paths.
The [drop tests](../tools/aeneas_consumed.mjs) bind the original caller
and check for spurious reads, writes and deletions after validation.
These cases still require Charon for live behavior. The source proofs
cover the successful functional computation.

The separate `--owned-projections` mode authenticates a terminal `u32`
read through an owned record. A sibling may release another input and
return unit. Use the 64-bit target binding and the private product,
vector, fieldless enum and optional word decoders. The ordinary reader
and mutable update reader still refuse that private document. The mode
requires the original Charon declarations, nominal layouts, field path
and generated drop with its normal and unwind exits. A custom destructor
is refused. No field read or release can register a host operation.

[The fixture](../tools/aeneas_owned_projection.mjs) checks the extracted
source and callee equations, exact functional document and forged claims.
[The terminal read model](../proof/LiveFunctionalFields.lean) assumes
validation has succeeded and dropping the product needs no user action.
Stable fields agree with a pure projection. A changing getter observes
the current receiver and a throwing getter stops the trace in that
state. The model does not prove the Charon drop checker or the JavaScript
printer. [Runtime controls](../tools/aeneas_owned_projection_cases.mjs)
cover reentrancy, aliasing and the final read. A value that first becomes
invalid at that read raises a range error on the shared routes. The
original emitter returns that invalid value.

### A single live write selected by an event code

The opt-in `scalar-unit-emit aeneas --live-scalar-dispatch` path uses
the [private functional export](../tools/aeneas_scalar_dispatch.mjs)
and both original source artifacts on the 64-bit target. It accepts
a public mutable record with one public `u32` field, a code and a raw
handle. A local constructor wraps the handle. An identity
`TryFrom<u32, Error = ()>` selects a fieldless enum case. A miss
returns without writing. A hit stores a literal or the handle, including
a call to a closed helper that copies the handle.

The [reader](src/aeneas_core/record_updates/dispatch.rs) checks the
returned record, constructor, conversion and all arms against the
[Charon witness](src/scalar_core/dispatch_prefix/writes.rs). The latter
checks the original writable places, loans and cleanup. A returned value
alone gives no write permission. The shared emitter uses the checked
schedule directly, so even a write of the old value invokes the setter.

The [Lean model](../proof/CoreDispatchPrefix.lean) proves that distinct
tags with the same assignments select the same abstract store, even
when the cases are ordered differently. The fixture checks source and
callee equations, exact functional document bytes, coherent mutations
and refusals with no output. [Live tests](../tools/aeneas_scalar_dispatch_cases.mjs)
cover changing reads, nested calls and exceptions before and after a
write. The generated JavaScript and declarations must match the direct
LLBC path byte for byte. This comparison leaves the connection between
the executable readers, abstract store and JavaScript semantics open.

### Conditional writes to Boolean fields in a vector

The optional `--live-boolean-map` reader accepts a public mutable record
containing one vector of flat records with Boolean and `u32` fields.
It returns whether any assignment was made. The [source certificate](../proof/AeneasBooleanMap.lean.in)
checks the original entry, loop, and step, including the single-use
indexed continuation, checked cursor and full-width guard. The
[proof driver](../tools/aeneas_boolean_map_proof.mjs) substitutes
identifiers, checks their owners and binds the exact role document.
The ordinary scalar exporter still refuses this program.

The [reader](src/aeneas_core/record_updates/boolean_map.rs) checks both
source files, the root, the field order and the public layout. It uses
the [original Rust traversal](src/scalar_core/vectors/bounded_map/set_all.rs)
for permission and timing. The length guard and the indexed borrow
capture the vector separately. A setter runs only on a mismatch. Its
effect is visible before the next checked increment. The functional
source equation describes pure inputs and cannot establish these live
effects on its own. The Rust reader checks the role and its source
binding. The [verification driver](../tools/aeneas_boolean_map.mjs)
separately replays the Lean proof before emission.

The [differential cases](../tools/aeneas_boolean_map_cases.mjs) include
repeated rows, replacement and shrinking arrays, a length of 2³²,
reentrant assignments and exceptions before and after a write. These
cases compare the original emitter with both shared paths. Only the
two shared paths must emit identical JavaScript and declarations.

### Indexed removal, toggling and clearing

The opt-in `--live-indexed-edits` route accepts one to three public
operations on a mutable record containing a vector of flat rows.
Two wrappers select opposite modes of a private worker. That worker
stops after the first matching ID. Clearing revisits the same index
after removing a completed row. Signed indices, different captures
and calls to a different worker are outside this profile.

The [site check](../proof/AeneasIndexedSites.lean.in) runs against
the pristine extraction with its opaque removal declaration. The
[functional proof](../proof/AeneasIndexedEdits.lean.in) runs on a
separate module with that exact declaration linked to the ordered
removal model. It checks both steps and loops, wrapper equations,
cursor widening and the guard before indexing. The
[driver](../tools/aeneas_indexed_edits_proof.mjs) also checks the exact
role and unit documents. These byte claims concern the input documents.
They do not prove the JavaScript printer or Rust allocation behavior.

The [reader](src/aeneas_core/record_updates/indexed.rs) checks
the source bindings, names, layout, flags and Rust traversal.
It uses Charon for the live guard, reads, write target, removal,
release and failure order. An immutable functional result by itself
cannot establish effects on aliases or exceptions after a setter.
The ordinary scalar exporter still refuses the vector lengths.
The [runtime cases](../tools/aeneas_indexed_edits_cases.mjs) cover
each standalone export and the combined module. They test adjacent
removals, duplicate IDs, aliases, replacement rows, a length of 2³²,
shrinking arrays and exceptions on both sides of each mutation.

### Copying a live vector into an owned result

The opt-in `--live-copy` profile checks a readonly traversal that
copies an integer, a Boolean and an owned string from each row,
calls a private version helper and reads a final integer from the
owner. The [snapshot fixture](../tools/llbc_bounded_vec_traversal_fixture.rs)
exercises the whole module and the selected operation.

The [functional equations](../proof/AeneasLiveSnapshot.lean.in)
check the body, loop, root, version, full-width cursor and exit before
indexing. The [copy proof](../proof/AeneasLiveCopy.lean) shows that a
successful borrowed UTF-8 view copies back to the same string.
The [driver](../tools/aeneas_live_copy_proof.mjs) links the two pinned
string declarations, checks the source and exact document in Lean,
and preserves the original Charon input. The ordinary scalar route
still refuses this loop.

The [reader](src/aeneas_core/record_updates/live_copy.rs) joins these
roles with Charon's checked read, borrow and cleanup order. This remains
a two-input profile. The pure model cannot establish the behavior of
changing getters. The [browser cases](../tools/aeneas_live_copy_cases.mjs)
check repeated length reads, replacement vectors, aliases, reentrancy,
a length of 2³² and exception identity at each observation.
They also retain three differences for fields that turn invalid after
the entry check. The original returns those values. Both shared paths
reject malformed integers, strings and Booleans during result construction.
The document theorem covers the input to Core. Emitted JavaScript and
declarations have repeat, differential and strict TypeScript checks.

### Filtering live rows into an owned view

The same flag accepts a traversal with a three-way selector, an active
count and a total count. Both the [conditional traversal](../tools/llbc_conditional_vector_traversal_fixture.rs)
and [live view](../tools/llbc_live_view_fixture.rs) fixtures use tags
17, 7 and 9000. The reader checks the declared order and each tag's
branch against the retained Charon decisions. The selector can change
between rows and again when constructing the result. The active count
uses the first observation of each row, including rows later filtered out.

The [Lean equations](../proof/AeneasLiveSelection.lean.in) check the
actual row copier, loop body, recursive driver, result fields and the
full-width exit condition on stable inputs. The Charon read schedule
remains necessary for effects. The [observable cases](../tools/aeneas_live_selection_cases.mjs)
exercise the whole module and single export, including changing selectors,
repeated completion reads, row aliases and replacements, a nested call
and errors at every read. The three late-invalid field differences above
also apply here. A fourth case returns an invalid selector after validation.
The original forwards that tag and both shared paths throw a TypeError.

### Live writes with a structural pair on success

The opt-in Aeneas flag `--wrapping-stores` checks an increment of one
`u32` field by a literal. Charon must identify the mutable receiver,
the exact wrapping method and a load and store to the same field.
The `--live-record-updates` reader then uses the shared field schedule.
The [runtime tests](../tools/aeneas_wrapping_store_checks.mjs) cover
a setter that throws and a getter that changes value. The independent
addition in the same module still traps on overflow and must use the
original primitive `Copy` implementation. If the getter supplies a
malformed word after validation, both shared paths reject it before
the setter. The original emitter coerces that input.

Select `--live-pair-updates` at both the closed Aeneas exporter
(after `--source-target64` and its three inputs) and `scalar-unit-emit`.
The envelope describes a mutable root returning a value and its updated state.
It carries the same functional body as the private product. Neither
ordinary mode nor the existing field-update mode can consume it.

* A Boolean assignment or checked word increment can return a fresh
  read of the same field in a flat record of Booleans and words. The
  [browser checks](../tools/aeneas_store_reload_checks.mjs) exercise a
  changing getter, setter re-entry, overflow before a write and a throw
  after a committed write. No sibling reads are added. Both shared
  routes check the returned type even where the original emitter returns
  a malformed getter value.
* A transfer copies the other argument's word into the first receiver
  and writes a constant into the second. If two JavaScript arguments
  alias, the reset is the last visible write.
* Two checked increments of the same field perform three live reads.
  The final getter supplies the return value. Overflow at the second
  increment leaves the earlier write visible.

The [pair decoder](src/aeneas_core/record_updates/pair.rs) checks the
record identities, product fields, operand order and local indices.
The [Charon witness](src/llbc_unit/external/word_fields.rs) independently
checks the writable formals, load and store order, arithmetic policy
and operands. The emitter uses that schedule directly. Aeneas alone
would lose the visible prefix on failure.

The [model](../proof/LiveRecordUpdates.lean) gives stable-input
agreement and separate live ordering results. The [test](../tools/aeneas_pair_updates.mjs)
regenerates both envelopes and checks their exact functional document
bytes. It also checks mutations, native outputs and strict declarations.
The [browser controls](../tools/aeneas_pair_checks.mjs) exercise changing
getters, write prefixes and exception identity. These checks do not
prove general heap or JavaScript printer correctness.


## Mutable storage and failure-state findings

These come from a bounded storage probe run on 2026-12-09 against the legacy
emitter and a pinned Aeneas extraction (closed PR #57, branch
`feature/shared-backend-conformance-inventory`, `tools/storage-order-probe/`
and `tools/conformance/`). They describe current behavior that any shared
mutable-storage lowering must preserve or explicitly replace.

- **Writes before a panic stay visible.** Legacy JavaScript writes through
  `&mut` record arguments at their source positions, with no rollback. On
  overflow, native Rust (overflow checks, unwind) and legacy JS agreed across 20
  observations: `pair.right = 7` before a failing `increment(pair)` remains 7
  in caller storage, and in `distinct_arguments(first, second)` the write to
  `first.left` remains when incrementing `second.left` panics.
- **Aeneas loses that write order.** Aeneas extracts `write_then_check` as
  `increment { pair with right := 7#u32 } : Result Pair` and
  `distinct_arguments` as returning `(U32 × Pair × Pair)` only on success.
  Its `Result.fail` carries no heap write or updated value. A wrapper that
  copies returned records back at function exit would therefore drop writes
  that native Rust has already made visible when the call fails. Aeneas
  mutable lowering needs original LLBC order and borrow provenance, or an
  explicitly justified restriction, not functional source equality alone.
- **No alias check on public `&mut` inputs.** `owned_public_arg` in
  `emitter/src/owned.rs` validates record and list shapes and passes the
  caller's object through without cloning or cross-argument alias checks.
  Passing the same object as both `&mut` arguments to `distinct_arguments`
  succeeds in legacy JS (`{"left":8,"right":19}`), which Rust itself cannot
  express. This documents existing raw-JS behavior, not a policy; the shared
  boundary must choose one. Getter, proxy, reentrant host and nested-alias
  inputs were not tested.

### Independent returned string views and Boolean vector reads

The opt-in `--mixed-text-reads` profile uses `--borrowed-text` and a
64-bit source target on the exporter, with the checked Rust text
boundary on the reader. It accepts independent shared string returns
(identity or trim) and constant-index Boolean vector reads. Both groups
must be present. All roots use the same extracted module. The reader
checks the Rust loan, lifetime and vector index against Charon and
preserves the original export slots when it assembles both Oxc sections.

The [source fixture](../tools/cli_equivalence/mixed_text_reads.rs) retains
the original `mix_text_norm_words_bit` module. The [proof checks](../tools/aeneas_mixed_text_reads.mjs)
link the existing pinned trim model before certifying the extracted
calls and exact functional document. Separate tests change the returned
view or index while supplying consistent bytes, change the loan or
lifetime, and check for partial output. The [runtime comparison](../tools/aeneas_mixed_text_reads_cases.mjs)
covers Rust whitespace, lone surrogate rejection, reentry, a changing
length including 2^32, and exception identity at each read. Getter
behavior is tested separately from the pure Lean equations.

### Independent borrowed pushes and field copies

The optional `--mixed-borrowed-writes` mode assembles independent
vector pushes and single field copies into one Oxc module. The exporter
requires a bound 64-bit target, both families, and one flat record.
The reader checks the order, original Charon loans, push argument,
nominal fields and write schedule. It refuses a missing or duplicated
export and never infers permission to write from the returned value.

The [unchanged module](../tools/cli_equivalence/mixed_borrowed_writes.rs)
comes from `mix_words_put_complex_addr`. Its [Lean checks](../tools/aeneas_mixed_borrowed_writes.mjs)
cover the two functional equations, callees and exact document. Only
the push requires capacity for one more item within the u32 limit.
The [runtime comparison](../tools/aeneas_mixed_borrowed_writes_cases.mjs)
covers updates to the original receiver, reentry, aliased arguments,
signed zero and exceptions before and after a visible write. These
JavaScript observations are outside the pure source equations. For
a getter returning an invalid u32 after validation the shared paths
refuse before writing. The old emitter stores the invalid value.

### Records containing a fresh enum value

The opt-in `--payload-records` profile checks a scalar constructor call
whose result fills one field of a fresh Rust record. Other fields come
from Boolean or u32 parameters. This covers the unchanged [tag function](../tools/payload_enum.rs).
For example, `tag(5, 1, 7)` returns a fresh object with `id` equal to 5 and
`shape` equal to `{ $tag: "Rect", w: 7, h: 5 }`. Both the enclosing object
and its shape are fresh on each call.

The [exporter](../proof/ExportAeneasScalar.lean) keeps the constructor
and caller in separate equations. The [reader](src/compilation/payloads/word_outputs.rs)
checks the original Charon signatures and field order and restores
the erased Rust labels. Control flow comes from the Aeneas document.
The [fixture](../tools/aeneas_payload_records.mjs) checks changes to
the caller and helper independently, including coherent and stale
document bytes. It also checks nominal, binding and signature refusals.
The existing scalar and bare enum profiles still refuse the enclosing
record. This profile does not admit nested enum inputs or observation
of an enum field through a borrowed record.

### Reading a fresh payload record

The same opt-in profile also checks an exhaustive match on the enum
in a newly constructed record. Each arm can return a sibling u32
field or pass that exact enum to a shared read helper. The reader
checks the borrow against the constructor's nominal Rust result.
There are four separate source and callee obligations for the
[unchanged tagged_size example](../tools/payload_enum.rs). They
cover the caller, the record builder, the reader and the enum builder.

For example, `tagged_size(5, 1, 7)` returns 12. Selecting the empty
variant with `tagged_size(5, 2, 7)` returns 5. A sum above u32::MAX
raises the existing Rust panic. The [observer fixture](../tools/aeneas_payload_records.mjs)
runs with `--observe` and checks the caller, helper, exact document
and typed JavaScript outputs. These checks rely on paired Charon
source evidence and the fresh local value. They do not cover reading
an arbitrary caller-supplied record.

### Fresh signed generic pairs

The explicit `--signed-copy-records` mode accepts one closed two-field
return when both parameters and both fields are i32. It checks the
concrete Copy dictionary, the local constructor, the helper's unfolding
theorem and the two permutations. For the original
[make_pair](../tools/generics.rs), swapping the reversed arguments
returns a fresh record in the original order. The ordinary interchange
and the older scalar projection still reject this result.

The [fixture](../tools/aeneas_signed_copy_records.mjs) checks both
source equations through a single public declaration, its callee
equation and the exact functional document. It checks each field
independently with a matching forged document and with stale bytes.
The second source uses different labels and the opposite ordering.
The signed boundary rejects negative zero. JavaScript and declarations
are checked by repeated generation, native and reference comparisons,
strict TypeScript and Chromium. The earlier projection JavaScript proofs
remain separate. No general signed record JavaScript theorem is claimed.

### Returning tagged errors from checked calls

[The Result workload](../tools/result_try.rs) exercises a flat error
enum, a success record with two `u32` fields and a checked observer.
The opt-in Aeneas `--tagged-results` traversal checks the selected
callee at each `?`, the type of its residual and the selected match arm.
For example, `guarded(true, u32::MAX, 1)` returns a flag error before
calling `span`. With `false` the addition runs and panics. A failure
inside the observer also remains a panic.

The [proof and runtime checks](../tools/aeneas_tagged_results.mjs)
export the three tagged roots individually and together, then export
the other five roots with `--bound-scalar-results`. All five documents
carry the same source and target header. Lean checks the source,
callees and exact document bytes separately. The [reader](src/aeneas_core/tagged_results.rs)
uses retained Charon declarations for identity and payload labels.
The [module builder](src/compilation/payloads/live/result_group.rs)
accepts two disjoint groups from one extraction, with ordered indices
and no imports, under `scalar-unit-emit aeneas … --result-module`.
It preserves the public export names. It rejects reordered indices,
changed layouts and mismatched source headers before writing output.

This profile requires both extracted inputs. The source certificates
do not establish a general correctness theorem for JavaScript output.
[Runtime comparisons](../tools/aeneas_tagged_results_cases.mjs) check
the generated exports, error payloads, overflow and invalid arguments
against native Rust and the existing JavaScript boundary.

### Closed trait instances

For the unchanged [generic functions](../tools/generics.rs), the explicit
`--closed-calls --closed-instances` exporter mode keeps the recursive
helper as a call. Each private resolver entry fixes one local function,
its concrete record type and its named trait dictionary. Two calls with
the same type and different dictionaries use distinct entries. The
exporter checks the original unfolding equation at the selected type
and dictionary. Runtime parameters, method calls and checked arithmetic
remain in source order. Internal entries cannot be requested as source
roots. Pass the resulting document to `scalar-unit-emit aeneas` with
`--generic-module` to inline single-use forward continuations.

The [replay](../tools/aeneas_instances.mjs) checks the five source and
callee equations for `repeated`, the exact JSON bytes, a coherently
altered recursive operand and stale bytes. The [runtime cases](../tools/aeneas_instances_cases.mjs)
exercise zero through 2,000 iterations, overflow and invalid arguments.

### Multiple concrete instantiations in one module

For the [whole generic module](../tools/aeneas_generic_module.mjs),
use `--closed-calls --generic-module` in the Lean exporter and
`--generic-module` in the opt-in scalar emitter. The exporter inlines
nonrecursive generic calls, specializes recursive calls and retains the
checked scalar choice, product projection and fresh signed pair rules.
The [reader](src/aeneas_core/generic_module.rs) requires ordered checked
scalar exports. Records with unsigned or Boolean fields stay private.
Only a fresh permutation of two signed inputs can return a signed pair.
The reader rejects hosts, pointers, mixed signed fields and unused layouts.

The [Oxc backend](../crates/backend-js/src/forward.rs) splices single-use
forward continuations into their predecessors without duplicating or
reordering instructions. Each recursive call still uses the JavaScript
stack. Plain block printing exhausted the stack at 2,000 iterations
locally. The opt-in replay checks this depth in Node and Chromium.
There is no general stack bound.

The source, callee and exact IR document checks cover 14 roots and eight
helpers. The [native and browser comparison](../tools/aeneas_generic_module_cases.mjs)
also tests fresh record identity and overflow. The generic JavaScript
checker cannot certify the recursive record call tree. Its current
parser also rejects the combined JavaScript module. Ordinary public
compiler invocation and default selection are unchanged.

### Selected local roots in a complete LLBC file

The [opt-in selector](../tools/aeneas_local_roots.mjs) takes the original
compact Charon bytes and an ordered, nonempty selection of distinct
public functions. It follows direct calls to earlier local definitions
and keeps referenced scalar records and the unit type. The selection
preserves table positions, type IDs and the complete bodies of reachable
functions. The pinned Aeneas prepasses inspect bodies outside the declaration
order. Only unselected, unreachable local bodies become opaque in the
temporary input. No opaque definition supplies a call implementation.

[The replay](../tools/aeneas_selection_replay.mjs) checks the input hash,
retained IDs, ordering and exact projected bytes against a reconstruction
from the original file. It also asks Charon to extract just these roots
independently from the same Rust and checks for byte-identical generated
Lean before the existing kernel checks or any signed-pattern correction.
This is a reproducibility check. The selector and upstream translation
remain outside the Lean proof.

The [standalone JSON check](../tools/verify_aeneas_standalone_json.mjs)
reuses the original model and JSON codec, the checked standard-library
pattern identities and the same structured transfers as the browser
workload. Both inputs check the [JSON lemmas](../proof/AeneasStorageWitness.lean)
and all 34 escape pairs. The [browser callers](../proof/AeneasStorageCallers.lean)
also check load, save and apply. An altered escape-loop exit must fail
in each source. Opaque library operations remain explicit assumptions.

The standalone JSON check selects the real model constructor for
functional source, callee, enum, byte, native and browser comparison.
The unextended public codec export must refuse without output. Source
reconstruction alone does not implement the JSON codec in Core.

The separate opt-in command
`scalar-unit-emit aeneas unit.json selection.json out.mjs --collection-actions`
checks a public text dispatcher over one mutable collection. The
[functional description](../tools/aeneas_collection_source.mjs) supplies
the original tag conversions, append, keyed toggle or removal, setter
and no-change returns. The [live checker](src/llbc_unit/external/standalone/dispatch/functional.rs)
requires the same nominal records, receiver, row fields, alternatives
and private calls from Charon. The original loans and cleanup govern live
effects. A successful functional result alone cannot license those writes.

The [two crate checks](../tools/verify_aeneas_collection_actions.mjs)
regenerate the source and check both conversions, both wrappers, the
loop and its body, the callee equations, the caller and the encoded
functional document. The library assumptions are trimming, empty-text
testing, owned string construction and vector removal. The kernel
rejects a changed wrapper, swapped calls and stale bytes. The JavaScript
comparison checks failure prefixes, changing getters, alias retention
and the visible append before a late counter failure. The exact byte
claim covers the functional input. The generated JavaScript is checked
by repeat emission and differential execution.

The same command also accepts explicitly listed updates to the same
nominal collection. The [write claims](../tools/aeneas_collection_writes.mjs)
cover a trim-and-edit loop, conditional Boolean writes and in-place
removal of flagged rows. Removing a row resumes at its original index.
A blank edit must call the authenticated removal wrapper. Aeneas describes
the returned state. The original Charon loan fixes the live receiver
and when earlier writes survive a later exception. Separate module checks
keep the single dispatch and the four-function groups for both inputs.

The six-function group adds a filtered copy and a versioned snapshot.
The [projection claims](../tools/aeneas_collection_views.mjs) recover the
selector predicates, clone helper, row mapping and version constant.
Each must agree with the independent [live traversal](src/llbc_unit/external/standalone/dispatch/functional/reads.rs).
The native comparisons cover the original stable values. The browser
tests separately require changing receivers, selector reads, independent
output rows and exceptions at every prefix. An equation about a pure
Aeneas vector cannot guarantee those effects on its own.

The eight-function group also constructs a fresh model and restores
a borrowed snapshot. The [source claims](../tools/aeneas_collection_restore.mjs)
check the constructor, fallback calls, version, strict key ordering,
title trimming and loop updates. The [Charon check](src/llbc_unit/external/standalone/dispatch/functional/restore.rs)
binds the corresponding field reads, reborrows, calls and control flow
before ordinary loan validation. The [replay](../tools/aeneas_collection_model_cases.mjs)
compares stable round trips with Rust, then tests a live length of 2^32,
a replacement row, a shrinking vector and failures at each observation.
The live schedule is additional evidence beyond the stable equations.

The same mode also checks the ten-export [storage fixture](../tools/todo_json_fixture.rs).
The [storage test](../tools/verify_aeneas_collection_text.mjs) starts with
the completed model receipt and checks each input digest. It matches ten
specific Rust text declarations and replaces them with [Lean definitions](../proof/AeneasTextPrimitives.lean).
It checks all 34 escape pairs against the bound source, then checks the
formatter and parser, including row fields, Boolean tags, the remaining
input after a match and the loop exits. The functional document has its
own byte check. Earlier mutation helpers still depend on the extracted
vector removal declaration. Neither new codec root needs that assumption.

The Charon check still governs the live reads, call order and effects.
The [replay](../tools/aeneas_collection_codec_cases.mjs) covers escaped
Unicode, exact wire text, failed parsing, independence of decoded values,
getter order, shrinking vectors and exceptions before later reads.
These tests compare the generated JavaScript with Rust and the original
emitter. The document theorem does not certify the JavaScript printer.
This is the standalone storage crate. Browser DOM callbacks remain a
separate workload.

The [loop test](../tools/aeneas_selected_loops.mjs) exercises six public
roots and their private helper in the unchanged [loop source](../tools/loop_fixture.rs).
It checks missing and forged helpers, duplicate and private selections,
a changed helper with coherent document bytes and the stale proof.
The browser and native tests include overflow, late initialization,
simultaneous updates, signed zero, fresh records and deep iteration.
The signed arithmetic, cast, classification and guarded remainder tests
use the same selection check on the mixed numeric source. The remainder
still requires the separate original Charon guard and target witness.

The [outer break check](../tools/verify_aeneas_outer_break.mjs) selects
the nested root separately from that same full extraction. A private word
distinguishes normal exit, outer continue and outer break at the inner
loop's original position. The [Lean model](../proof/AeneasOuterBreak.lean)
checks the dispatch and every finite prefix given the original step,
state and trace. The Charon selector, slot freshness and projection remain
trusted. Replaying the original document must reproduce every projected
byte before extraction and after emission. Separate generated proofs check
the projected Aeneas source, callees and functional document.

The projection is limited to one directly enclosing loop. It requires an
explicit transfer on every normal inner exit. The selected check excludes
the unconditional infinite loop.

The [whole-module check](../tools/verify_aeneas_loop_module.mjs) combines
that projection with a [silent cycle](../tools/aeneas_silent_cycle.mjs).
It accepts only a nullary word result with one return slot and an exact
terminal, empty self-edge. There can be no observable instructions in
that cycle. The slot alternates between zero and one. This supplies the
syntactic exit required by the pinned extractor, outside both reachable
states. [Lean](../proof/AeneasSilentCycle.lean) proves divergence by
fixed-point induction for the generated definition, call resolver and
functional program. Both the single export and all eight exports check
their own source, callee and byte claims. Moving entry to the exit must
fail the source claim even with a consistent new document.

Seven returning roots replay against native Rust in Node and Chromium.
The eighth has separate declaration, Core step-budget and bounded
[instrumented JS](../tools/observe_silent_cycle.mjs) checks. A timeout
fails the run. The Charon projection and final JS printer remain trusted.
This is an explicit extraction step. The default command and its
acceptance rules are unchanged.

## Aeneas literal replacement

The opt-in Lean exporter accepts `--literal-replacement` with an exact
64-bit source header, original LLBC and bound Lean file. The public
compiler entry is `scalar-unit-emit aeneas ... --text-values`. This
profile checks a direct `&str` receiver and two promoted string literals.
The same module may contain shared views, an owned String move, an empty
test and checked u32 offsets. Dynamic patterns, indirect calls and
mutable loans remain outside this profile.

Charon supplies the Pattern and StrSearcher identities, lifetime arguments
and exact moved operands. The direct call checker requires three distinct local moves. The ordinary borrowed
pattern planner still requires its Copy evidence. The projection keeps
the ID tables and specializes only witnessed sites. Each printed literal
must match its original promoted global. The pinned Lean model consumes
Unicode scalar values left to right, matches non-overlapping occurrences
and inserts at both ends and between scalars for an empty pattern.
The returned value is owned. Checked Core operations preserve argument
positions even though the Rust body loads the replacement first.

The [fixture](../tools/aeneas_literal_replacement.mjs) uses all five
exports of [returned_views.rs](../tools/cli_equivalence/returned_views.rs).
It checks the original input, callee and source claims, exact functional
bytes, coherent forgeries, stale proofs, invalid UTF-8, alias and trait
refusals, native Rust and Core observations and repeat generation.
The [package comparison](../tools/aeneas_text_moves_compare.mjs) checks
the frozen production CLI and the standalone shared LLBC package, including
strict declarations. The older explicit `--shared` invocation refused
this full input in the local replay. Browser coverage uses all three
independent outputs. Exact functional byte claims end at the exported
document. The JS replace implementation, Charon-to-Aeneas projection and
source-authority bridge still require separate preservation arguments.
