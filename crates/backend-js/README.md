# Checked u32 addition → Oxc (shared backend PR 4)

This isolated backend consumes `core_ir::ValidatedFunction`, constructs code with
PR 2's restricted builders, and uses Oxc AST/codegen/parser/scope checks through
`js-tooling`. PR 5 adds an explicit opt-in dependency from the LLBC emitter; default compiler
output remains unchanged. See [the scalar path](../../emitter/SCALAR-CORE.md).

## Admission and API

`lower_checked_u32_add(function, export_name)` accepts:

- A u32-only signature and one block ending in return.
- Ordered u32 literals, copies, and checked u32 additions.
- Any validated value IDs, parameter count, literals and operand arrangement
  within that subset, with no application/function/source fingerprint selection.

Unsupported signatures, blocks/terminators, widths, casts, comparisons and other
arithmetic—including wrapping add—return `LoweringError` before construction.
Every instruction is inspected and emitted, even an unused addition whose trap
must be preserved. The Core validator still establishes types, bounds and
preceding definitions. The new `ValidatedFunction::ir()` view is immutable;
mutating a raw clone requires validation again.

A module contains one private checked-add helper if any addition needs it, plus
one exported entry function. Literal/copy/parameter-return functions omit the
helper. Symbols are allocated hygienically, exports use separately validated
aliases, and output remains deterministic. There is no raw Oxc or JavaScript
fragment path in this crate.

The helper is assembled entirely from AST builders:

1. Bind the sum of its two parameters once.
2. If the sum exceeds `u32::MAX`, throw the private `CoreIR.Overflow` token.
3. Return the sum after that check.

The entry body emits each instruction as a fresh const in original order and
returns the selected value. No narrowing/bitwise/wrapping operation occurs.

## Private typed ABI

Generated exports require exactly the declared arity of **primitive canonical u32
Numbers**: integers in 0..=4294967295, with positive zero. This backend does not
validate arbitrary raw JS callers, coerce inputs, accept callbacks, or implement
the interpreter's argument-admission errors. Every successful addition has an
exact Number result; even an overflowing sum of two u32 operands is below 2^53.

`CoreIR.Overflow` is a private trap representation, not the production public
panic/Error ABI. A future checked boundary must admit inputs and translate traps
before exposing generated code publicly. Negative zero and malformed/foreign
inputs are outside this initial representation contract. No existing scalar
signed-zero or public failure policy is changed.

## Tests and verification

```sh
cargo test --locked --manifest-path crates/backend-js/Cargo.toml --target-dir target/lint
cargo clippy --locked --manifest-path crates/backend-js/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
```

Node loads generated modules directly. Differential tests compare zero, maximum,
overflow-frontier and seeded full-domain operands with the Core interpreter,
native Rust `checked_add` and an independent BigInt oracle. They cover chained
adds, sparse/reordered IDs, literal/copy paths, unused overflow, helper privacy,
helper omission/reuse, deterministic output and export-name injection refusals.
V8 independently checks generated syntax. Other operations/control/signatures
remain explicit refusal cases. Raw JS appears only in the test runner, not
maintained generated helper/runtime templates.

The backend has only local Core IR and js-tooling dependencies; Oxc remains
pinned to 0.162.0. Its own lockfile pins the dependency closure. PR 5 adds the emitter path dependencies and their pinned lockfile closure;
the backend and js-tooling Oxc pins remain unchanged. The standard lint, verification and
Lean build entry points include the new crate/models.

## Initial Lean proofs

`proof/CoreAddJs.lean` imports the existing CoreScalar model and proves:

- Helper overflow-guard semantics agree with checked Core addition.
- The mathematical sum of valid u32 operands lies within Number's exact-integer
  range (the actual IEEE/JavaScript correspondence is not proved).
- Successful helper results remain within u32 range.
- Literal/copy/add instruction lowering preserves results/errors in an abstract
  list-environment model.
- Ordered instruction-list lowering and final return preserve results/errors,
  including an error in a discarded-result instruction.

These six general lemmas are kernel-checked with warnings as errors and axiom
ledgers. No custom axioms or sorry are introduced. The list model uses positions;
actual arbitrary Core ValueIds and hygienic JS Symbols need a mapping theorem.

Still open: Rust admission/lowering correspondence, concrete helper AST structure,
Oxc binding/printer preservation, native Number arithmetic and the thrown-token
representation, frontend typing/effects and public boundary composition. These
are model proofs and execution evidence, not a verified Rust-to-JavaScript path.

## PR 5 private scalar DAG API

`lower_scalar_private` accepts validated u32/Boolean/Unit Core functions with
literals/copies/not, comparisons, checked add/sub, branches/jumps and returns.
It returns an unexported module and its generated entry name for composition
inside an existing checked wrapper. Unsupported operations and trap kinds other than explicit panic
refuse. Reverse declaration order satisfies conservative lexical admission;
explicit function arguments carry block values simultaneously. Native Rust-panic
Error helpers are AST-built and differ deliberately from PR 4's private token ABI.
See the emitter scalar-path document for integration tests and proof boundaries.

## PR 6 complete scalar modules

`lower_unit(&CompilationUnit)` consumes a frontend-independent collection of
validated functions, export references and an explicit boundary policy. All
helpers, wrappers, declarations and exports share one Oxc construction context;
no legacy source fragments are concatenated. The private PR 5 API reuses the same
internal lowering. See [shared units](../../emitter/SHARED-UNITS.md) for admission,
execution tests, proof limits and the future Wasm boundary.

## Typed Unit support

Private kernels also admit Unit literals, copies, block arguments, equality and
unit-returning control flow. `Expr::unit()` builds Oxc's `void 0` node without a
global `undefined` reference. Complete modules preserve primitive argument guards
on unit-returning exports, even when the kernel ignores the argument. Public Unit
arguments remain rejected, matching the existing emitter; private typed Unit
parameters are available for later call lowering. Declarations use `void` results.
Unit results do not remove preceding checked effects. Native tests and functional
source certificates cover this contract; the native JavaScript/printing bridge
and general Core-to-AST preservation proof remain open.

## Closed call graphs

Complete modules admit validated `Operation::Call` instructions through one
hygienic symbol per function entry. Private Unit parameters/results are preserved.
Call operands reference already evaluated SSA values; no argument expression is
recomputed. Source identity is absent from this backend. All member signatures
and operations must be supported, including unexported members.

A pure function-declaration group permits forward/mutual references and preserves
ordinary constant initialization restrictions. The existing call-free allocation
and emission path stays unchanged. Calls use native JS invocation and exception
propagation; interpreter fuel is never emitted. Physical stack/resource behavior
and general Core-to-AST correctness remain open. The two standalone private APIs
continue refusing calls because they have no closed module context.

Paths to recursion in unhosted checked scalar units with no external ABI,
record or enum layouts now use the existing single-use block inliner. Removing
leaves of the validated call graph identifies these paths, including mutual
calls. This avoids retaining a block frame at every step. It leaves the
recursive call itself in place. The planner keeps the 64-block limit and
refuses cyclic control, multiple incoming edges and implicit payloads.
The Lean model in [CoreCalls](../../proof/CoreCalls.lean) checks that replacing
captured block arguments by saved SSA names preserves the continuation and
any earlier failure. The model assumes immutable operands. A general proof
for the Rust implementation and JS printer remains open.

The Node and Chromium tests start with direct recursion at 3,072 and mutual
recursion at 3,073, before the existing 95 cases. In cold Node 26.7.0
processes on Apple silicon, both shared outputs had exhausted the stack
at `triangular(3072)`. With the inliner both returned 4,720,128, as did the
original emitter. Stack limits still depend on the runtime and the program.

The example `call-fixtures` and `browser/core-calls-test.html` are diagnostic
harnesses, not compiler frontend adapters or application packaging. The full
verifier emits their modules under ignored `target/browser-fixtures`, then checks
95 call/recursion cases in Chromium in addition to Node/native Rust controls.
Both source frontends now admit their supported closed monomorphic helper calls through this API.


## Immutable record values

Whole-unit lowering admits validated nominal records with u32/Boolean/Unit or
nested record fields. Private representations are dense arrays with statically
validated ordinal accesses. Updates construct a fresh array; they do not mutate
saved values. Validation-derived block type facts select each update's layout.
There is no arbitrary property-read or source-snippet API.

Public record results are converted to fresh named objects by one AST-built
helper per layout. Helpers support forward layout references through pure
function groups and create independent nested public values even when internal
immutable storage is shared. Computed string keys keep labels as data, including
prototype-sensitive spellings; source frontends still apply their own admission
policy. Public record parameters, unsupported widths and reference storage refuse.
The scalar-only allocation/emission path is unchanged.

The diagnostic record fixture is handbuilt Core, compared with independent native
Rust and the legacy emitter; it is not record source-frontend lowering. The LLBC frontend now lowers the by-value record subset; the Aeneas frontend also admits its supported by-value record subset. Tests cover private calls, snapshots,
copy isolation, empty records, signed zero, overflow, guard order and helper
privacy. Public declarations use a shared Rust printer with escaped field labels
and hygienic type aliases; runtime JS remains entirely Oxc built.

`CoreRecords.lean` supplies initial immutable-value model laws. Actual Core type
facts, array/object conversion, alias/heap/source mapping and printer/native-JS
bridges remain unproved. No record benchmark or new performance claim is made.

## Cyclic intraprocedural control

`lower_unit` and `lower_scalar_private` admit typed backward/self edges. Functions
with any backward edge use one AST-built dispatch loop, with fresh immutable
locals per selected block. An edge first snapshots the ordered operands into a
new argument array, then sets the numeric block selector and continues. Returns
and traps leave that invocation normally. No recursion or interpreter fuel is
introduced for block transfers. Calls inside a cyclic block remain native JS
calls; stack safety for source recursion remains open.

Forward-only functions outside the inlining policies retain their prior allocation and generated bytes. There
is no performance claim: the initial dispatch is a linear sequence of selector
tests and deliberately favors auditable control semantics. Tests and the browser
fixture use handbuilt Core, clearly separate from frontend extraction. The LLBC frontend
now lowers its supported scalar and by-value record loops to this control;
shared Aeneas `loop`/`ControlFlow` admission remains open. See `proof/CoreControl.lean` for
initial conditional simulation laws and the remaining proof gaps.

## Typed unsigned values (backend-only admission)

The general `lower_scalar_private` / `lower_unit` APIs now admit existing Core
`u8`, `u32`, and explicitly profiled `usize` literals, copies, comparisons and
unsigned casts, including closed calls, cyclic transfers and immutable record
fields/results. This change leaves both source frontends' admission unchanged.
The dedicated `lower_checked_u32_add` API retains its narrow admission and output.
Existing u32 checked add/sub lowering is unchanged. Other arithmetic still
refuses, including unused operations and operations in unreachable blocks.

Core has no separate `UInt::U64` variant. This stage adds no u64/u128 Core type
or corresponding shared-frontend admission. Only `usize` under the explicit
64-bit profile uses the wide lane below; the u128 AST literal constructor is
syntax capability, not another admitted Core integer type.

The representation contract is:

- u8, u32 and usize32 use bounded primitive Numbers.
- usize64 uses Number through 9007199254740991 and BigInt above that threshold.
- Public handbuilt-Core usize64 arguments admit nonnegative safe Numbers or
  unsigned full-width BigInts. BigInt bounds are checked **before** conversion;
  only small admitted BigInts convert to Number. Objects and coercible strings
  refuse without calling user conversion hooks. u8/u32/usize32 reject BigInts.
- Private callers must provide canonical values; this makes strict equality
  valid without mixed-lane conversion. Relational operators also compare exact
  canonical unsigned values across Number and BigInt lanes.
- Identity and widening casts are copies, preserving Number `-0`. Narrowing is
  modulo 256 or 2^32. Wide inputs branch on primitive BigInt, take the BigInt
  remainder first, then convert that bounded result to Number. Number inputs
  use exact unsigned remainder by a power of two. Number remainder retains `-0`.

New guard helpers are emitted only when an exported parameter needs one. Cast
helpers are deduplicated per function. Existing u32-only paths allocate no new
symbols/helpers and retain their emitted bytes. Existing legacy private usize
lowering uses bounded Numbers; this does not establish a legacy public usize ABI.
No array/byte/slice primitives or additional arithmetic are claimed by this stage.

`tests/unsigned.rs` contains explicitly handbuilt-Core fixtures, differential
native Rust/Core/Node checks for both pointer profiles, all cast and comparison
forms, boundary/seeded full-width samples, closed calls, cycles and immutable
records, hostile inputs, signed zero and instrumented conversion ordering.
They are behavioral checks, not extracted-Rust conformance certificates.
`proof/CoreUnsignedValues.lean` models canonical encoding injectivity, ranges,
strict equality and exact-domain narrowing using `CoreScalar.cast`. Its Nat
model excludes signed zero. Actual validator/TypeFacts preservation, native
JavaScript arithmetic/conversion and Oxc printing bridges remain open; these
small model laws do not prove Rust-to-JavaScript compilation correctness.

The small `unsigned-values` diagnostic example takes an explicit `32` or `64`
pointer profile and emits synthetic validated Core through the backend. Its
shared `tools/core_unsigned_checks.mjs` adapter checks canonical representations,
full-width bounds before Number conversion, casts, hostile admission and signed
zero in Node and `browser/core-unsigned-test.html`. The browser document imports
`target/browser-fixtures/core-unsigned32.mjs` and `core-unsigned64.mjs`. These are
handbuilt Core ABI checks, not extracted Rust or generated TypeScript; declaration
frontend admission has not been widened by this work.

### Explicit lazy wire target fixture

`lower_unit_with_wire_targets` is a separate opt-in target API. A trusted caller
supplies `CheckedWireImport` for an already checked producer with the fixed
`null | { value: payload }` ABI. As with `HostImport`, the caller authenticates the
module and its schema contract; the backend does not infer or verify JavaScript
exports. Source/BrowserBoundary metadata authorization remains outside this API.
An ordinary `HostImport` still refuses structural results.

`WireFieldTarget { capability, field }` accepts exactly one nominal `WireRecord`
receiver. The index selects the receiver's Core layout field; its type must equal
the capability result and be an admitted primitive (unit, bool, u32 or text).
Labels are derived from that layout into module-owned literal schema fields.
Unknown, duplicate, out-of-range or mismatched mappings refuse, including unused
wire mappings. Nonprimitive observations and wire public boundaries remain out
of scope.

Optional wire matches test exact null and read `value` only on the Some edge,
once per match. Both forward and dispatcher lowering pass the resulting object
identity. Field HostCalls emit ordered ordinary property reads, so repeated reads
remain repeated, a captured payload survives wrapper replacement, and exceptions
propagate unchanged. There is no eager structural copy, coercion, read validation
or second boundary normalization. The trusted wire contract and its preservation
under later JavaScript alias writes are separate from the Core value model.
Owned-record options retain the existing dense-array/undefined representation.

`examples/wire-observation.rs` supplies the actual Snapshot/SavedTask field layout
for a scoped observation of two version reads. `tools/wire_target_checks.mjs`
uses unchanged checked `dom_read_json` and native task-owned Node localStorage.
Its controlled getter writes are **after** the existing normalizer, explicitly
JavaScript alias observations, not native Rust evidence. It checks null,
structural invalidity, empty/nonempty Some, semantic invalidity, getter and failure
order, captured child identity and absent `value`. A test-only producer companion
calls the unchanged checked producer before exposing the alias hook; all module,
companion and generated authority-table bytes are recorded. This is not a full
Snapshot codec, Rust/LLBC admission, restore implementation or TodoMVC milestone.

## Private immutable arrays (prepared backend stage)

The general lowering path also accepts flat `Core::Array { element, length }`
values of U8/U32/Usize in private kernels and closed calls. Elements keep the
existing scalar representations: Numbers for U8/U32/usize32; canonical Numbers
through `2^53-1` and BigInts above that for usize64. Private callers must supply
dense arrays with the exact validated shape and canonical element values.
There is no public array parameter/result ABI, source admission, slice/vector
semantics, array-valued record field or mutable-array storage policy here.

The backend refuses any array length above `u32::MAX`, including unused/dead
block parameters, results and ArrayLength operands. This is a backend limit of
the constant-bound NumericIndex interface; Core's profile-dependent u64 length
contract is unchanged. The dedicated `lower_checked_u32_add` subset stays narrow.

Array construction emits a dense array literal; immutable Copy shares it.
ArrayLength emits the validated static length. Get checks its full usize index
through the opaque NumericIndex API before a property read. SetCopy checks the
index before allocation/copying, copies the dense payload into a fresh array,
and writes only that fresh array. Its private helper uses a checked numeric
index on each read/write; empty copies execute no loop-body check. Helpers are
selected by static length only when needed. No prototype methods, raw dynamic
keys or raw source fragments are used. Operand evaluation and traps stay in
Core instruction order, including unused operations. Number `-0` is preserved
when elements are copied or replaced; the mathematical Core value model does
not distinguish signed zero.

The new tests are handbuilt validated Core compared with the reference
interpreter and generated Node modules, not Rust extraction. They cover widths,
profiles, closed calls, cyclic array transfers, snapshot immutability, full-width
bounds before conversion/copy reads, empty arrays, error ordering and refusals.
Complete backend tests (32 integration cases) and strict all-target Clippy passed.
Both scalar-only unsigned fixture profiles remain byte-identical to the retained
baseline. The shared Node adapter and focused pinned Chromium158 document passed all four
scalar lanes, including explicit usize32/64 profiles. These are correctness
checks, not timing measurements. The build/verify hooks are prepared; a complete
integrated gate remains for the owning integration branch. Existing CoreArrays model laws describe
immutable get/set and failure-before-conversion. No new array semantics were
introduced to justify duplicate model lemmas. Actual TypeFact preservation,
private shape/alias discipline, native JavaScript operations and Oxc printing
remain open proof bridges.
