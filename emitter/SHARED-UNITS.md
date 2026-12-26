# Shared scalar compilation units

Both scalar frontends now return `core_ir::CompilationUnit`. A unit contains
validated Core functions, named exports referring to function IDs, and the
explicit `CheckedRustScalars` boundary policy. It has no source-language flag,
application name, fixed argument positions, JavaScript fragments, or Oxc nodes.
The unit constructor checks export identity and references; each backend admits
its supported signatures and operations. A future Wasm backend would consume
this unit directly, independently of Oxc. No Wasm backend is implemented here.

`scalar-unit-emit FRONTEND INPUT MANIFEST.json OUTPUT.mjs` selects `llbc` or
`aeneas`. Frontend selection happens before backend invocation. The
[application compiler](src/main.rs) selects the shared LLBC frontend
from three positional paths. The `--shared` switch retains a separate
explicit binding policy. Both use Core and Oxc.

A manifest selects roots and names their exports, for example:

```json
{"roots":["choose","flag"],"exports":[{"name":"calculate","function":0},{"name":"enabled","function":1}],"boundary":"checked_rust_scalars"}
```

Selected roots occupy the initial function IDs; LLBC appends reachable private dependencies. Exports may refer only to selected roots. Multiple exports may refer to the same
function. This is an explicit application configuration, not a compiler rewrite
of mutable functions. The [single-root LLBC](../scalar-counter-unit.json)
and [Aeneas](../aeneas-counter-unit.json) comparison manifests expose the
pure kernel under both demo names. The [browser manifest](../shared-llbc-counter.json)
selects two roots, including the actual `update_mut` wrapper.

### Scalar branch joins

The ordinary compiler shares large branch continuations through the same
block-argument graph used for loops. With `--shared --canonical-output`
the narrower rule applies after validation to unhosted, loop-free
`u32`/`bool` functions without a storage plan. It counts the blocks
required by copying the remaining statements into each branch. If that
lower bound exceeds 128, the graph keeps one shared continuation and
passes live values as block arguments. Both lowerings enforce the same
128-block limit. The plain `--shared` adapter keeps its original limits
and diagnostics. A refused lowering is final.

## Closed procedures

The [LLBC procedure frontend](src/compilation/procedures.rs) handles
scalar exports that use local generic helpers together with private
payloads. Selection follows direct calls from the approved public roots.
Only checked 64-bit LLBC is admitted. A separate `fixed_arrays` binding
enables typed buffer references and slices of byte blocks. The procedure
graph has no host calls. Each call names a concrete function, a statically
resolved closure or a supported library operation.

[Core](../crates/core-ir/src/procedures.rs) checks layout identities,
field and operand types, scalar overflow modes, calls, initialization
across branches and loop backedges, and public signatures. The
[backend](../crates/backend-js/src/procedures.rs) renders this closed set
of operations with fixed runtime helpers and numeric slots. Oxc parses,
checks and prints the module and verifies it again after printing.
Only validated export identifiers cross into JavaScript names. The
[monomorphic byte experiment](src/mono_llbc/mod.rs) has a separate
Charon decoder and uses the same Oxc printer checks.

The [differential tests](../docs/translation-validation.md) exercise
these boundaries. No certificate follows from successful emission.
The scalar unit construction below describes `CompilationUnit`.

## Whole-module JavaScript construction

`backend_js::lower_unit` allocates one restricted `ModuleBuilder` and symbol
supply for the entire module. Admission helpers, checked arithmetic helpers,
Core block functions, checked export wrappers, and named exports are all AST
built. The final source is generated once by Oxc. There is no concatenation of
kernel source with legacy wrappers. PR 5's private-kernel API reuses the same
internal block lowering and keeps its generated output unchanged.

The two new builder intrinsics admit only primitive u32 Numbers or Booleans.
They construct fixed `Number.isInteger`, `typeof`, `RangeError`, and `TypeError`
AST operations, with no caller-selected global/member/constructor access.
Foreign objects are rejected without coercion. JS accepts negative zero and
preserves its observable arithmetic/copy behavior; the mathematical Core model
does not distinguish zero signs. Declared arguments are checked in order;
missing arguments reject and extra JS arguments are ignored. Checked arithmetic
throws `Error("Rust panic")`. These contracts assume the standard builtins.

The initial scalar profile covered u32/Boolean/Unit/record Core with typed intraprocedural edges, closed calls, checked add/sub,
comparisons, literals/copies/not, branches/jumps, explicit traps and returns. Forward-only functions emit a function
per block; functions containing a backward edge use one local dispatch loop with
immutable block constants and simultaneous argument snapshots. Both retain
conservative value transfer. Helpers may be duplicated
between distinct functions, and guards are emitted even for an unused scalar
kind. This PR establishes composition and correctness checks, not optimal size
or performance. There are no new browser performance claims.

## Aeneas admission and interchange

The Lean exporter reads elaborated expressions from an explicitly selected module
and declaration. It accepts explicit u32/Boolean parameters in any order and
`Result u32`, `Result Bool` or `Result Unit` results. Unit parameters are legal
in the internal interchange, but public Unit arguments refuse at backend
admission, matching the legacy boundary. Supported forms include checked add/sub,
scalar lets and monadic bindings, comparisons, Boolean not, nested branches and
explicit panic/assertion failure. Binding results use scoped local indices.
Each continuation lowers once to a shared Core block; branches transfer captured
values and the result together. Unused checked expressions still execute.
The default single-declaration export mode refuses calls/recursion; closed-call mode is described below. Records, references, other widths/operations and implicit or generic binders refuse. Depth, expression and Rust block budgets remain explicit
resource limits. LLBC scalar admission still refuses the formatting locals/calls
introduced by literal Rust panic; the Aeneas path handles its assertion effect.

The closed version-1 JSON format contains `functions`, each with `name`,
`parameters`, `result`, and a tagged-array `body`. Scalar expressions include `param`, scoped `local`, `literal`, `boolean`, `unit`,
`equal`, `different`, `less`, `greater` and `not`. Result nodes include `ret`,
`add`, `sub`, `branch`, typed `bind`, `panic` and `assert_fail`. Old tags keep
their existing encodings. JSON is data. The Rust decoder checks the schema,
indices and literal bounds, lowers to Core, then invokes its validator. The LLBC
adapter uses PR 5's typed scalar lowering. Both adapters support explicit root
selection and reject ambiguous/duplicate roots and malformed export references.

## Unit values and unit-returning functions

Both frontends preserve typed Unit values through literals, copies, bindings,
block arguments and returns. LLBC admits only the empty builtin tuple aggregate;
other aggregates still refuse. Aeneas reads the actual `Unit.unit` constructor
and retains assertion results as typed Unit binds, including their failure path.
A unit result never erases an unused checked computation.

Oxc builds unit results as `void 0`, matching the existing emitter's `undefined`
return value, and declarations return `void`. No global lookup or raw source is
needed. Public numeric/Boolean guards still execute for unit-returning functions
whose parameters are unused. Public Unit arguments remain rejected by both
shared frontends and the legacy emitter. The Core model allows private Unit
parameters; both closed-call frontends preserve those values through the shared call backend.

## Literal unsigned matches

The LLBC frontend admits typed u32 literal switches with an explicit fallback.
It evaluates the subject once and carries that value through a sequence of Core
comparisons. Grouped tags point to one compiled arm. All dispatch tests precede
their targets, retaining the existing forward-only layout for loop-free functions. Duplicate/mistyped or
out-of-range tags, missing fallback, unknown targets and unselected branches
refuse. Existing Boolean lowering keeps its output unchanged.

The Aeneas exporter reads Lean matcher metadata and validates the closed shape:
one u32 discriminant, literal unit-thunk alternatives and a final u32 fallback
binder. It reads patterns from the elaborated matcher signature and lowers them
to equality branches. The fallback binder aliases the already computed subject;
checked subject computations remain sequenced in their original bind. Other
matcher shapes refuse. Nested literal matches and Boolean results use the same
mechanism, with no source-text recognition or application-specific names.

Source certificates discover the actual auxiliary matcher names through metadata
and delta-expand them before proving equivalence. They do not hardcode Lean's
unstable auxiliary spellings or suppress its warnings. The exporter enables Lean
initializer execution to load environment extensions; this is an isolated IO
runtime action on pinned modules, not a theorem or extra kernel axiom. The new
`u32_cases` and `dispatch_uint` facts justify scalar-wrapper elimination and
functional equality dispatch. General frontend-to-Core preservation remains open.

Both frontends reuse the existing Core/Oxc branch backend. This is behavioral
conformance work; LLBC dispatch currently uses functions and comparisons rather
than the legacy emitter's JavaScript switch. There is no new performance claim.
Calls in match subjects require closed-call mode; borrowed subjects still need
reference lowering. Existing block/depth limits remain admission restrictions.

## Validation and proof limits

The standard build adds separate `counter-unit-llbc.mjs` and
`counter-aeneas.mjs` modules, declarations and `counter-aeneas.json`.
The pages import `counter.mjs`, installed from `counter-shared-llbc.mjs`.
Functional verification also loads the comparison modules and checks
their TypeScript declarations.

`AeneasScalar.lean` defines a small functional evaluator and general return/branch
facts. The untrusted exporter writes a separate certificate whose kernel-checked
`source_eq` relates the extracted tree to the actual Aeneas declaration, and
`json_matches` checks the exact interchange file. Neither evaluator nor format
assumes counter argument slots. Fresh Rust fixtures cover renamed functions,
reordered three-argument signatures, Boolean results and zero-argument constants.
Each extracted fixture receives its own source/JSON certificate. Twenty-six fresh
sequencing, literal-match and unit-returning declarations additionally check shared joins, captured values, unused
overflow, short-circuiting, scalar comparisons and extracted assertion failure
against native Rust and the existing emitter. Match fixtures cover grouped and
full-width tags, checked and branched subjects, mixed Boolean/u32 environments,
nested dispatch and fallback bindings. A further source certificate covers an internal Unit parameter whose public
export is rejected. The LLBC panic gap is tested as a refusal. Negative tests
alter JSON and a matching source witness, and reject unsupported operations/widths.

The full Aeneas counter module receives a second exact-byte certificate from
the general JsCore symbolic executor (`JsCoreSym.lean`, see
[translation validation](../docs/translation-validation.md)): the kernel parses the shipped bytes with the shared
parser, checks that both exports compute the exported tree, and derives both
model theorems and the bounds corollary from one soundness proof. The LLBC and
Core counter builds are checked the same way, so no counter build keeps a
reference AST or fixed helper bytes.

No custom axioms or sorry are introduced. These checks do not prove the Rust
functional-to-Core adapter, unit validator, value/symbol mapping, Oxc printer, or
native ECMAScript behaviour beyond the fuzzed JsCore model. Tests, evaluator lemmas and the two
artifact checks do not complete Rust-to-JavaScript verification. Next proof work
is a general typed environment simulation into Core and a concrete Core/AST
preservation theorem, with a printing/ECMAScript bridge afterward.

## Shared call API and frontend handoff

The shared Core/Oxc layer now supports closed typed calls, including recursive
calls, private Unit parameters and trap propagation. The LLBC adapter discovers local nongeneric scalar helper calls by declaration ID, including self/mutual recursion. The Aeneas adapter accepts closed scalar helper calls with the explicit exporter mode below.

Frontends should build `Vec<core_ir::Function>` with stable `FunctionId`s, append
reachable private dependencies, and preserve selected-root/export identity. Call
instructions hold the callee ID and ordered SSA argument IDs. Finish with
`CompilationUnit::validate(functions, exports, Boundary::CheckedRustScalars,
PointerWidth::Bits64)` for the current pinned source profile, then pass that unit
to `backend_js::lower_unit`. Do not validate contextual functions individually or
supply a trusted caller-side result type. The unit derives callee signatures.

The next frontend tasks are record/reference representations and collection/control features listed in the roadmap. Their shared integration file
and conformance fixture should be coordinated by one integration owner. Existing
source admission, unsupported-effect refusal and public guard/error behavior
must be retained. General source-name/ID correspondence, signature preservation,
explicit-stack simulation and native call/printing proofs remain open.

`tools/call_frontend_fixture.rs` is the common frontend handoff fixture. The
backend's independent native Rust controls already compile this exact source.
Fresh pinned Charon/Aeneas extraction confirms regular private calls, erased Unit
sequence results, and `partial_fixpoint` declarations for self/mutual recursion.
Frontend work must retain these distinctions and report any staged admission
restriction explicitly; Core support alone does not establish source conformance.


## LLBC closed-call frontend

The frontend resolves manifest roots uniquely, keeps their indices, and appends
reachable dependencies once by serialized declaration ID. It validates the closed
raw Core table as a unit; call arity and argument types come from the actual
callee bodies. Duplicate IDs, missing/external/non-normal dependencies, generics,
unsupported locals or effects, and malformed signatures refuse. Unselected,
unreachable declarations are not lowered. A 256-function admission budget remains
an explicit resource restriction, not a source-language semantic guarantee.

Calls read all scalar operands from the saved caller environment before assigning
the destination. Private Unit arguments and checked effects are retained. Unwind
bodies must consist only of known-local StorageDead statements followed by one
UnwindResume; arbitrary cleanup, panic replacement or recovery refuses. The legacy
single-function scalar API still refuses contextual calls. The default
compiler uses checked compilation units for closed calls.

The standard verifier freshly extracts `tools/call_frontend_fixture.rs`, compares
95 observations among independent native Rust, closed-unit Core execution and
Node (including the legacy emitter control), then checks the same cases in Chromium. Generated declarations also receive positive and negative TypeScript checks. This covers reordered arguments,
private Unit transfer, unused overflow, recursive frame restoration and mutual
recursion. Diagnostic modules stay under ignored target/browser-fixtures. These
are functional checks, not timing measurements or a source preservation proof.

`ScalarCallLinking.lean` kernel-checks three initial abstract facts: admitted
source IDs cannot alias, linking preserves the selected body's outcome given a
correct inverse ID map, and appending dependencies retains root positions. The
map/signature correspondence, Rust dependency discovery, LLBC-to-Core semantics,
frame simulation and native/Oxc bridges remain proof obligations. No custom
axioms or sorry are introduced. Existing artifact-specific source and counter
certificates remain unchanged and do not certify these new recursive functions.


## Aeneas closed-call mode

`ExportAeneasScalar.lean MODULE ROOT1,ROOT2 OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE --closed-calls`
exports selected roots plus reachable monomorphic scalar dependencies from the
same imported source module. It reads actual kernel unfolding-theorem metadata,
checks declaration applications and binder order, and reifies the equation's body.
This retains `partial_fixpoint` self/mutual calls as explicit call nodes, rather
than unfolding an arbitrary number of recursive invocations. The original
five-argument call-free mode and existing distribution bytes are retained.

The added interchange node is `["call","fully.qualified.callee",[operands...]]`.
It carries no trusted result-type assertion or executable source. The Rust
frontend resolves full names, preserves selected-root indices, appends reachable
private dependencies and validates the exact raw Core table. Missing/duplicate
identities, bad arity/argument/result types, unsupported expressions or effects,
foreign-module callees and generic/implicit binders refuse. Existing tree/block
limits and the explicit 256-function budget remain admission restrictions.

The Lean `evalCalls` semantics resolves calls to actual Aeneas source functions.
Each generated body certificate proves a single compositional unfolding step;
callee-link equalities independently check the resolver's typed name/argument
mapping. One exact-byte theorem covers the complete declaration bundle. Two
small generic model facts preserve saved argument reads and failure-before-
continuation behavior. The legacy `evalWith` remains call-free and rejects call
nodes with `undef`, so a new call can never silently acquire call-free semantics.

These are source-body and resolver checks, not a recursive module equivalence or
termination proof. Source/JSON-to-Core environment/type/name correspondence,
recursive simulation (including divergence/resource behavior), Oxc printing and
native JavaScript representation/call semantics remain open. No custom axioms or
sorry are introduced; ordinary Lean foundational axiom dependencies are reported.

Fresh pinned extraction of the common seven-function Rust fixture checks all
seven body/callee certificates and complete bytes. Mutation checks reject changed
argument bytes and a matching forged tree witness. The 95 public observations
compare Aeneas Core/Oxc output with native Rust and the existing LLBC/legacy
controls, plus signed-zero and positive/negative TypeScript checks. An additional
Chromium page loads the actual source-generated modules from ignored
`target/browser-fixtures`, outside the production distribution. This is functional
validation, with no new performance claims. Compiler implementation stays
Rust/Lean/Oxc; the existing 13 Python tooling scripts remain.


## Shared immutable record foundation

Core and Oxc now support nominal layouts, construction, projection and immutable
field replacement. The LLBC adapter now lowers the by-value record subset below. The Aeneas adapter
still admits only scalar/Unit signatures and refuses record syntax. Aeneas record
extraction and shared mutable-reference lowering are the next work; this stage does not compile
`&mut` as a value copy or claim reference conformance.

Closed units validate all record layouts, types, arities, field indices and
acyclic by-value dependencies. The validator reconstructs immutable per-block
SSA type facts consumed by the backend. The interpreter uses opaque immutable
record payloads, checks nested input shapes/ranges, and preserves saved values
through calls and updates. Record handles cannot be repackaged under a different
layout table. A future mutable-storage layer must give borrows explicit aliasing
semantics; immutable updates alone cannot implement borrowed mutation.

JS private records are dense ordinal arrays. AST-built converters produce named
public result objects and independent nested copies. No public record inputs are
admitted yet. Declaration emission escapes field names and allocates type aliases
against the public export namespace. The normal scalar output path is retained.

`record-fixture` is a diagnostic handbuilt-Core module, not a source adapter. Its
16 snapshot cases compare with independent native Rust and the existing emitter,
with additional empty-record, mutation-isolation, signed-zero, public guard,
TypeScript and Chromium checks. Diagnostic artifacts stay outside `dist`.
`CoreRecords.lean` checks small general typed-record laws; actual type-fact,
source, heap/alias, Oxc and JS representation preservation remain unproved.


## LLBC by-value records

Selected normal functions and their private dependencies discover local nongeneric
named struct definitions by declaration ID. The shared frontend result carries
raw functions and layouts; the same Core unit validator and Oxc backend consume
it. Layouts include only u32/Boolean and admitted nested record fields. Duplicate,
foreign, generic, unknown, cyclic or malformed layouts refuse. A 256-layout budget
remains an explicit experimental admission limit. Source record copies, aggregate
variants, public record parameters, uninitialized partial-record writes and
references remain unsupported.

Every place path is checked against its declared base type, field index and field
type. Reads become typed `RecordField` operations. A by-value field assignment
computes its RHS, saves the enclosing record values, replaces the leaf field,
then rebuilds its parents in reverse path order. Calls retain ordered arguments
and actual callee result types, including record results. Branch environments
carry the updated record and captured scalar values together. This does not
simulate a mutable borrow by updating a copied object.

Local trait methods whose Self type involves an admitted record are rejected,
except generated drop glue. This preserves the record subset's trait/destructor
restriction even for a root that simply returns a record and has no explicit
Drop statement. Actual cleanup effects and mutable-reference sources still
refuse. The shared decoder retains generic-definition metadata; the legacy field
reader also checks it consistently with its existing generic-use restriction.
No supported nongeneric production output changes.

Fresh Rust extraction tests 48 public snapshot/nested-update observations against
native Rust, Core execution, Oxc output and legacy controls. They cover private
record calls, nested writes, branch captures, Boolean siblings, empty records,
overflow, signed zero, guard order and helper privacy. Separate real-source Drop
and borrow cases reject before output. The new source-generated browser modules
and declarations stay under ignored target/browser-fixtures, outside dist.
The diagnostic interpreter prints record results as JSON; this transport format
is separate from the public JavaScript ABI.

`CoreRecordPaths.lean` proves generic lawful lens composition, outside-observer
preservation, associativity and lawful typed record-field lenses. These are small
model laws for the reconstruction design, not a proof of the actual Rust place
walker, layout discovery, source-to-Core preservation, ownership/heap semantics,
Oxc conversion or native JS behavior. Existing source/counter certificates are
retained; no complete compiler-verification claim is made.

Field labels use the legacy ASCII Rust-property spelling rule, rather than the
export binding rule. Reserved properties such as `type` and `default` are data;
eight additional native/Core/Oxc/legacy cases and declaration/browser checks
cover Rust raw field identifiers. The owned-record `__proto__` refusal is retained.

## Module export names

Module export aliases now accept restricted ASCII JavaScript IdentifierNames,
including keywords such as `default`, `class` and `await`. Export names remain
data: the restricted builder constructs Oxc export specifiers referencing owned,
validated top-level symbols. Local symbol hints keep their strict binding-name
policy. Quoted names, source fragments, escapes, Unicode and invalid ASCII names
remain refused; this adds the legacy ASCII keyword exports without a raw-source
escape hatch.

Declarations retain their previous bytes for binding-safe names. A keyword export
uses a fresh private declaration and an export alias instead:

```typescript
// Simplified declaration example; generated private suffixes depend on the unit.
declare function $Export0(p0: number, p1: boolean): number;
export { $Export0 as default };
```

Private declaration names avoid all exported names, layout aliases and earlier
private declarations. Both default imports and namespace property access are
checked by TypeScript. `tools/export_names.mjs` generates both frontend modules
from the freshly extracted counter, and Node/browser tests check 52 aliases,
signed zero, results, boundary exception classes/messages, and guard order against
the existing counter control. Invalid-name admission is checked separately.
Existing default artifact bytes and all source/model Lean checks must still pass.

No Core operation or arithmetic proof changes here. Parser/scope checks and runtime
comparisons are evidence for syntax, hygiene and behavior, not a formal proof of
Oxc printing, JavaScript module linking or TypeScript declaration correctness.
Those bridges remain open alongside the existing source-to-Core proof gaps.

## Aeneas nominal record units

The functional exporter discovers monomorphic, nonempty named structures from
Lean's constructor and projection metadata. A registry assigns nominal layout
IDs and follows nested field types. It accepts u32/Boolean fields and other
admitted records; generic, inherited, recursive, foreign-module, unit-field and
otherwise unsupported types refuse. Discovery follows the selected roots and
closed private call graph. Unrelated source structures do not enter the unit.
The existing 256-function/256-layout and expression/tree depth limits remain
explicit experimental admission policies.

The version-1 interchange has an optional `records` table. A record type is
`{"record": id}`. Pure expressions include `["record", id, fields]` and
`["field", id, ordinal, base]`. Existing scalar-only document bytes retain their
previous shape. Rust decodes this table and lowers constructors, field reads,
record binds and private calls into the same Core operations and whole-unit
validator used by LLBC. Duplicate labels, cycles, unknown nominal IDs, mismatched
field counts/types, wrong-tag projections and malformed nodes refuse. The older
standalone function APIs reject record contexts instead of discarding layouts.
No new JavaScript emitter or runtime representation is introduced.

Aeneas expands nested record updates into constructors/projections with local
aliases. Expression aliases are substituted only when their value is an immutable
parameter, saved local or field path. Calls, checks and allocations are not
substituted through this rule; outer functional lets/binds retain explicit
sequencing. Private arrays remain immutable, and the existing Oxc converter
returns fresh named nested objects at public boundaries. Public record arguments
remain unsupported; private record parameters are admitted with whole-unit types.

Generated certificates define one actual-source-value encoder per layout and
resolver patterns that reconstruct actual source constructors from exact nominal
field sequences. For each selected function and private callee, the kernel checks
the resolver link and body equivalence against its real unfolding equation.
The exact-byte theorem also covers the complete layout and body document.
The expression encoder uses the nested kernel recursor directly, preserving
`rfl` byte witnesses for scalar and record documents. The pinned Lean native
compiler uses a separate executable encoder (`implemented_by`); its bytes are
checked against the kernel definition in a separate certificate invocation.
This executable printer is outside the trusted proof boundary. There is no native-decide
shortcut, custom axiom or admitted theorem. General
model lemmas cover constructed-field reads, nominal tag rejection and the refusal
of record equality. Standard Lean axioms are reported by the checks.

`tools/aeneas_records.mjs` freshly extracts the record fixture, checks the four
source bodies/callee links and exact bytes, rejects changed layout labels and a
matching forged field projection/tree witness, and compares 48 snapshot/nested
update cases with native Rust, both Core interpreters, both Oxc frontend paths
and the existing emitter. TypeScript and a separate Chromium document cover the
public record shape, private helper isolation, copy isolation, signed zero and
boundary behavior. The checked artifacts stay under ignored target directories.
These are functional tests, not browser timing measurements.

An empty Rust struct is extracted as a named reducible Unit alias. Without
nominal source metadata that erased type still refuses. The optional nominal
metadata path below preserves its `{}` boundary shape; ordinary primitive Unit
functions retain their unit result. References and collections have
separate admission and [conformance checks](SHARED-CONFORMANCE.md).

The new source certificates relate the functional evaluator to the actual Lean
functions under explicit encodings. They do not prove the Rust decoder or Core
validator/alias/type-fact implementation, source field-label reconstruction,
Rust-to-Aeneas extraction, Core-to-Oxc printing, native JavaScript representation
or module/front-end bridges. Passing these checks is not complete compiler
verification. Compiler implementation remains Rust/Lean; the 13 existing Python
tooling scripts remain separate, with no new Python script.


## Erased nominal empty products

`--closed-calls --nominal-types TRANSLATION.json INPUT.llbc` enables empty-record
identity using the pinned Aeneas `-emit-json` table and the original Charon input.
`AeneasNominal.lean` joins entries by actual declaration ID and checks versions,
crate/preset, local/foreign status, nongeneric empty Struct shape, emitted Lean
file/name and canonical Rust path. Duplicate/unknown IDs and inconsistent tables
refuse. Trait implementations on an empty Self type prevent its admission,
matching the existing record restriction; generated drop glue is excluded.
The actual Lean declaration must also be an owned, monomorphic Type alias whose
body is exactly Unit. Names alone and definitional equality to Unit do not grant
empty-record identity. Unrelated types never enter the selected Core layouts.

Reification carries expected result/field/call argument types and typed lexical
values. A monadic bind uses its explicit input type, checked definitionally
against the continuation binder, because elaboration can erase the binder to
Unit while preserving the original empty type on the bind. A Unit literal or
unit-valued place becomes a nominal empty constructor only in an admitted erased
record context. An already nominal value cannot change to another nominal tag.
Ordinary Unit and Rust aliases of Unit retain `void`/undefined results. Rust
aliases of an empty struct retain that struct's nominal layout.

The existing Core record operations and Oxc converters need no changes. An empty
product is an immutable private empty array and a fresh public empty object.
Nested empty fields are converted independently. Checks and calls preceding an
empty result remain explicit binds, so uniqueness of zero-sized values cannot
justify dropping a panic. Private callee links use ordinary constructor cases
where erased unit-valued fields make reconstruction only propositionally equal.
Small kernel laws establish Unit eta and injectivity of distinct empty tags.

The fresh fixture covers two nominal empty structs, both kinds of Rust type
alias, branch joins, nested fields, private whole-record calls and unused checked
addition. Ten actual-source bodies/callee links and full document bytes are
checked; a matching wrong-tag tree/byte witness refuses. Twelve mutations of the
actual translation/LLBC pair refuse before output. Twenty-nine native cases
compare both Core/Oxc paths and the existing emitter; TypeScript and a separate
Chromium document check the public distinction, fresh objects, signed zero and
boundary order. An ordinary Unit root also compiles with an empty hint table.

Metadata admission and contextual type reconstruction are executable compiler
checks, not general proofs of the JSON decoder, original Rust type identity,
Charon/Aeneas extraction, Core type-fact preservation or native JavaScript
representations. Source certificates check functional bodies under the explicit
encodings. The previously documented compiler proof gaps remain open. No Python
compiler implementation or new Python tooling script is introduced.

## Exact-byte witnesses and trait metadata admission

The record certificate path selectively reuses the compositional encoder from
PR45 (`ac36558573f005f6787861f216ae062e8150adcb`). Each encoding node receives a
kernel-checked equality to its literal bytes, and parent nodes reuse child
witnesses. The interchange JSON and JavaScript remain unchanged; no native
oracle, custom axiom or larger kernel budget replaces an equality check.
Coherent-forgery controls first check the altered encoding without source
proofs, then require the complete source certificate to fail. Empty-tag mutation
is scoped to one program and its own encoding witnesses.

LLBC record admission checks original expressions, places and calls before CPS
can discard a continuation, using disposable typed values that never initialize
live source locals. Selected records require present trait metadata; aliases,
opaque or ambiguous trait arguments cannot silently establish nonapplicability.
The Aeneas nominal decoder likewise inspects the complete trait table, including
implementations with omitted methods and aliases of selected empty records.
These executable admission checks and their controls do not establish a formal
Rust/Charon/Aeneas metadata-join or frontend preservation theorem.
## Cyclic Core foundation

Core validation now admits backward/self edges without relaxing target, arity,
block-local SSA, type, record or call checks. The shared Oxc backend emits these
functions with a local `while` dispatch, so block iteration does not consume the
JavaScript call stack. Calls inside blocks retain ordinary native JS call and
exception behavior; recursive source calls are not made stack safe by this stage.

The restricted JS construction language adds owned mutable bindings, symbol-only
assignment, `while`, and unlabelled `continue`. Immutable/out-of-scope/foreign
writes refuse, as does a continue outside its own function's loop. No source
snippet, arbitrary property mutation or parser escape hatch is introduced.

`core-cycles-test.html` exercises explicitly handbuilt Core fixtures, including
100,000 iterations, swap/captured operands, checked direct/private-call additions,
unused traps, Unit/Boolean/record results, signed zero and boundary rejection.
These are backend checks, not evidence of Rust `Loop`/`Break`/`Continue` admission.
The LLBC source adapter now admits the subset described below. Aeneas explicit
`loop`/`ControlFlow` admission remains separate work; ordinary closed recursive
calls retain their existing path.

`CoreControl.lean` proves small general transition/transfer laws with no custom
axioms or `sorry`; its simulation theorem has an explicit commuting-transition
hypothesis which the actual backend has not been proved to satisfy. Existing
forward-only and default production output must remain byte identical.

## Compositional exact-byte certificates

Record-containing Aeneas units retain the same `json_matches` proposition:
`documentWithRecords layouts declarations = include_str "unit.json"`.
`AeneasEncoding.lean` supplies constructor encoder laws and a proof-construction
helper. Generated postorder witnesses check each expression/tree's bytes once;
parent witnesses rewrite checked child equalities. The final document proof
rewrites those witnesses and compares character lists. String literals are
changed to `String.ofList` using Lean's definitional-equality check; the helper
does not replace the proposition with a hash, JSON round-trip or native oracle.
The original logical encoders, extracted source statements and public compiler
outputs remain unchanged. Scalar-only certificate generation retains its prior
path. These witnesses increase generated certificate size in exchange for
avoiding repeated whole-string reduction inside kernel equality checking.

The motivation is a local resource regression in the original `by rfl` document
proof: even a 1,000-character literal append could consume gigabytes. This is a
proof-construction change, not a JavaScript performance optimization. The helper
uses ordinary kernel-checked terms and reports standard Lean axioms; it adds no
custom axiom, `sorry` or executable/native decision primitive. It does not close
the extraction, JSON-reader, Core-lowering or ECMAScript proof gaps above.

The build checks a 1,000-character concatenation under an explicit 4 GB Lean
limit, Unicode, escaping and NUL, and rejects changed bytes and whitespace.
Fresh record and empty-record tests separately check exact bytes and source
identity. Matching forged trees update every affected byte witness; a control
with source proofs removed must pass before the complete forged certificate is
required to fail. Resource exhaustion or process termination never counts as a
successful negative-proof check.
## LLBC loops and initialization

The LLBC adapter admits `Loop`, `Break` and `Continue` for its existing typed
u32/Boolean/Unit and immutable by-value record subset. Jumps resolve through the
actual structured loop stack, including exits and continues to an outer loop.
Calls in loop bodies participate in the same closed dependency discovery as
calls outside loops. Loop-free functions keep their prior lowering path.

Loop functions first become a graph whose basic blocks still name source
locals. A descending definite-initialization fixed point intersects predecessor
outputs; whole-local assignments generate initialization and storage lifetime
changes kill it. Only definitely initialized locals become typed Core block
parameters. This handles both per-iteration temporaries and locals assigned on
all loop exits without inventing an uninitialized Core value. A synthetic entry
keeps the original function ABI independent of loop-header parameters.

Boolean and u32 switches evaluate their subject once, share grouped literal
arms and transfer captured values into the selected target. A fallback-only
switch retains earlier effects, including an unused overflowing addition.
Source syntax is admitted before unreachable graph nodes are discarded.
Malformed targets/tags, unknown storage, uninitialized reads, unsupported effects,
reference storage and unsupported widths refuse. The existing 128-block budget
remains an explicit admission limitation. This is not a liveness optimization.

`tools/loop_fixture.rs` is freshly extracted for 252 native Rust/Core/Oxc/legacy
comparisons, strict declaration checks and seven malformed-input refusals.
Two additional 100,000/100,001-iteration swap cases check native-controlled
results and stack-safe Node/Chromium execution; the bounded Core diagnostic is
not used for those large cases. A separately compiled divergent function is
checked for interpreter `StepLimit` without invoking its unbounded JS export.
The fixture uses conditional Boolean assignment because the legacy emitter
refuses unary Boolean `Not` in that record function. No timings are collected.

`CoreInitialization.lean` kernel-checks nine general gen/kill/intersection laws
with no axioms. These do not prove the actual Rust graph construction, fixed
point, SSA type-fact preservation or source-to-Core simulation. Existing alias,
heap, Oxc printing and native JavaScript proof gaps remain.
Compositional byte witnesses resolve the earlier focused record-certificate
resource failure without increasing kernel budgets. The complete combined
integration gate remains required; focused checks are not a completed full gate.

A diagnostic extraction with the pinned Aeneas release produces explicit
`loop`/`ControlFlow.cont/done` for ordinary loops. It reports outer-loop breaks
and loops without breaks as unsupported, leaving incomplete declarations. The
shared Aeneas adapter must continue refusing those declarations; tests or a
handwritten replacement cannot turn them into proved source definitions.

## Combined cyclic/LLBC loop integration checks

The integration retains the existing typed call validator and immutable
`write_place` reconstruction in both CPS and CFG effects. Original-source
preflight runs once before graph reachability, including every loop body and
switch subject/schema. The same `SwitchPlan` drives CPS, CFG and preflight;
disposable preflight values never enter the real initialized-local environment.
Schema controls cover live and discarded switches inside loops, dead calls,
record-field destinations, captures and uninitialized bases. These synthetic
controls are not extraction-preservation proofs.

The bounded combined check passed 133 Rust test executions (Core27, Oxc32,
backend17, emitter57) and strict all-target Clippy. Eight fresh kernel modules
included `CoreScalarJs`, `CoreControl` and `CoreInitialization`, checked at
4 GB with one worker, asynchronous elaboration disabled and warnings as errors.
A fresh loop cohort compared 252 native Rust/Core/Oxc/legacy cases, checked
TypeScript and seven strict malformed-input refusals, and distinguished normal
reference `StepLimit` from a Rust trap. A separate repeated cohort retains the
exact process streams and source/binary hashes in
`tools/fixtures/pr42-43-loop-refusals.json`; the two 252-case runs are not pooled.
Cyclic Core Node checks remain separate handbuilt backend evidence.

The preserved scalar corpus independently passed twenty generated programs with
176 inputs each across native Rust, Core and five output modes. Its 24 emitted
profiles and declarations remained byte-identical to the frozen pre-loop
compiler on the same LLBC inputs and bindings; hashes are recorded in
`tools/fixtures/pr42-43-no-loop-bytes.json`. An earlier focused corpus attempt
omitted its staged runtime and failed during module loading; that setup failure
is excluded from the successful fresh cohort. Local Rust builds used a dedicated
external cache, two jobs, no incremental compilation and debug-symbol reductions;
normal Linux gate flags remain authoritative. The full combined merge gate is
still required. No browser or performance result is claimed by these bounded
checks, and the source/Core/Oxc preservation gaps above remain open.

## Aeneas loop-state proof foundation

`AeneasLoopState.lean` proves a representation theorem for the actual pinned
`Aeneas.Std.loop`, using its least-fixed-point induction principle. If a target
step at an encoded state equals the source step with continuation states encoded,
then both complete loops return the same `Result`. No termination measure,
iteration bound or surjectivity of the encoding is assumed. The two inequalities
are established separately by admissible fixed-point induction, so the result
also applies when iteration diverges. Return values retain their original type;
conversion of returned values is a separate bridge.

The commuting-step premise must still be proved for an actual lowering. Fresh
Rust extraction tests instantiate the theorem with a simultaneous three-slot
swap and a loop with a captured value and unused checked addition. The test
adapters are handwritten Lean definitions, explicitly separate from compiler
output. Both whole-source equalities quantify over all typed inputs. Changing
the swap order or deleting the checked addition must produce a Lean checking
error; process/resource failures do not count. Malformed target state shape is
also checked. Printed axioms contain only the standard Lean axiom ledger.

This foundation does not yet admit Aeneas loop nodes into the interchange or
lower them into Core. That stage still needs loop-step reification, explicit
capture/state slots, type/effect validation, exact-byte witnesses and Core edge
construction, followed by source/native/Core/Oxc/browser comparisons and forged
interchange checks. The theorem does not establish actual TypeFact preservation,
Core/Oxc simulation or native JavaScript arithmetic and heap semantics.

## Functional loop interchange (exporter integration pending)

The functional adapter accepts an explicitly typed value node
`["loop", resultType, stateTypes, initialOperands, step]`. The step language
shares branch/bind/panic nodes with value computations, and has explicit
`["continue", operands]` and `["done", operand]` terminals. A bind's value is
an ordinary value computation; its continuation retains the current step/value
mode. This permits nested loops and private calls without making control-flow
results part of the public scalar ABI.

Loop entry evaluates initial scalar expressions once and transfers the current
lexical frame followed by the state slots into a fresh Core header. Inside a
step, the original parameters and enclosing locals remain captured; state slots
follow the enclosing locals, and subsequent binds append new locals. Continue
transfers the captured prefix plus all new state operands simultaneously. Done
checks the declared result type and transfers its result to the enclosing value
continuation, dropping loop-private slots. Nested loop completion restores the
correct outer frame and step context.

Initial/continuation arity and type mismatches, unknown result layouts, invalid
step terminals and control outside its loop refuse. Both branch alternatives
are checked. The existing block/expression budgets and complete Core validation
still apply. The Oxc backend is shared with the LLBC path and unchanged here.

The tests in `aeneas_loops.rs` use explicitly synthetic interchange to exercise
this adapter/backend contract. They are not extracted Aeneas output. Automatic
loop-step reification, source certificates and exact loop-node byte witnesses
remain separate integration work before this is an end-to-end Rust source path.

`AeneasLoopResult.lean` adds the result-representation bridge. A partial decoder
must round-trip encoded source values, and every successful decoding must encode
back to the original target value. These premises establish an order adjunction
on Aeneas `Result`; fixed-point induction then preserves both continuation-state
and returned-value encodings. Invalid target values need not decode, and no
iteration/termination assumption is added. The adjunction's use of bottom is
proof machinery, not a runtime fallback or a new error policy.

Fresh source tests instantiate this bridge with the existing `Value.uint`
representation, prove decoder soundness/roundtrip and whole-loop equality, and
reject a wrong returned slot and an unsound decoder. These remain explicitly
handwritten proof adapters. Automatic production of the step/codec witnesses and
the connection to the printed loop interchange are still required. Printed
axioms contain only the standard Lean ledger; actual Core/Oxc/ECMAScript
preservation is not established by this theorem.

## Automatic Aeneas source-loop certificates

Closed-unit export now also recognizes pinned Aeneas named loop headers. It
identifies the callback's local monomorphic body helper from the elaborated
term and its `Result (ControlFlow state result)` type, not a benchmark name or
fixed parameter ordering. Nested product state is flattened into typed slots;
outer arguments stay captured. Only tuple projections are reduced during this
normalization, preserving scalar operators and literals for scalar reification.
State depth/slot budgets and existing expression/function/Core budgets apply.
Unknown callback shapes, unsupported effects/types and foreign dependencies
refuse rather than falling through to raw code.

The canonical `Tree`/`LoopStep` model evaluates with the actual pinned
`Aeneas.Std.loop`. `AeneasFunctionalLoops.loop_source` connects it to the
state/result representation theorem. The untrusted exporter proposes explicit
state encoders, partial result decoders, roundtrip/soundness proofs, initial-read
proofs and commuting-step proofs against the actual helper's unfolding theorem.
A separate kernel invocation checks these obligations, whole-source equalities
and compositional exact-byte witnesses. Proof semantics are noncomputable
because they include Aeneas's partial fixed point; executable code generation
and the reference interpreter remain in Rust. All closed units now use
compositional byte witnesses, including scalar-only units, following PR #51.
This changes certificate construction rather than the source or byte theorem
statements; raw whole-String reduction exceeded the 4 GB kernel budget on Linux.
The single-declaration certificate path and default distribution bytes remain
unchanged. A coherent closed-call argument-order forgery additionally checks
that matching byte witnesses cannot hide a source mismatch.

The fresh positive Rust fixtures cover simultaneous swaps, captured unused
checked addition, Boolean state/results, literal matches, private calls,
conditional panics and nested loops. The original 240 native/Core/Oxc/legacy comparisons
are supplemented by Node/Chromium stack-safety, noncoercion, signed-zero, panic
and TypeScript checks. Tests first kernel-check
coherent forged IR/byte pairs with source proofs removed, then require actual
source proof rejection for a broken swap and deleted checked addition. Resource
failures do not count. Product/record-valued loop results are extended below;
mutable-reference-backed source cases still need admission work. The synthetic
IR tests in the preceding section do not establish source coverage.

This closes the automatic-source-certificate gap for these admitted loop
shapes. It does not prove actual TypeFacts, Rust extraction, Core/Oxc lowering,
JavaScript printing, native arithmetic, heap behavior or minifier preservation.
The default compiler uses the shared LLBC path. Python coordinates build
and verification steps.


Aeneas may fold conditional panics into pure compound guards. The exporter
lowers supported Boolean/propositional And/Or/Not formulas through existing
branch nodes, preserving short-circuit selection without adding runtime scalar
operations. Atomic predicates retain their previous tree encoding. Guard leaves
remain restricted to the existing pure scalar expressions; this does not admit
arbitrary effectful calls inside an expression. Unknown formulas and existing
resource/type/effect limits still refuse.

Three generic conditional identities in `AeneasScalarTactics.lean` normalize these
formulas when checking source certificates; they use only standard Lean axioms.
They are proof construction aids, not an assumption of compiler preservation.
`AeneasPredicateSourceTests.lean` is explicitly handwritten functional source,
separate from Rust extraction. Its eight Boolean truth-table cases exercise
logical And/Or and Boolean And/Not in non-loop guards. Both source certificates
and their exact bytes are checked, and a coherent conjunction-as-disjunction
forgery must fail source equivalence after its bytes independently check.

Rust's explicit `assert!` and the pinned Charon representation of no-argument
`panic!()` use an `Assert` node outside the legacy parser's tested accepted
subset. The native/legacy loop cohort therefore uses supported literal-message
conditional `panic!("loop guard")` expressions; the frontend's internal Aeneas `massert`
guards must not be confused with a new Rust syntax-admission claim.

## Internal Aeneas products and record-valued loops

Closed-unit export additionally admits monomorphic `Prod` intermediates whose
components are already supported non-Unit scalars, products or nominal records.
Each structural product type is interned as an immutable two-field layout using
the existing aggregate interchange and Core operations. Its identity remains
separate from nominal records, even when their field shapes agree. Synthetic
diagnostic names are fresh against imported and registered declarations; no
fixture name is used to recognize products.

Product constructors/projections and Aeneas's pure `Std.uncurry` continuation
shape are normalized explicitly. Non-lambda bind continuations are eta-expanded
with lifted free variables, retaining checked effect order and captured values.
This admits actual record-valued loop results and products containing records in
loop state. No new backend opcode, frontend flag or raw-source API is required.
Public signatures recursively containing products still refuse before output;
public nominal record results retain the existing checked conversion and ABI.
Unit product components, unsupported formulas/effects, foreign dependencies,
recursive layouts and existing depth/layout/function budgets still refuse.

The cohort definition adds `record`, `snapshot`, `multi` and `complex` to the
prior seven loop roots: **400 total** native/Core/Oxc/legacy comparisons (240 prior
cases plus 160 aggregate cases), including overflow,
nested snapshots and private record-producing calls. Node and Chromium share
checks for independent public snapshots, mutation isolation, signed zero,
noncoercing inputs and stack safety; generated declarations receive TypeScript
checks. These adapters observe outputs and are not compiler lowering rules.

Generated certificates use the actual Lean product types and constructors, plus
the existing tagged-record encoders. Every admitted loop checks a commuting
step, decoder roundtrip and decoder soundness for arbitrary target `Value`s.
The new `scalar_decoder_sound` tactic constructs kernel-checked case proofs; it
adds no axioms or trusted decoding premise. A wrong-tag decoder mutation must
pass a byte-only control, then fail when codec/source laws are restored. This is
in addition to the coherent swap, unused-overflow and Boolean-guard mutations.

Source-to-canonical-IR certificates are not a proof of extraction, actual Rust
TypeFacts, heap/alias or Core/Oxc/printer/native JavaScript preservation. Those
bridges remain open. The loop checks make no performance claim.


The private integration port based on `0b4e7f1` has only source reconciliation
and lightweight textual/control tests at this point. Its acceptance still requires
all 24 actual source declarations, the complete 400-case native/Core/Oxc/legacy
cohort, kernel/source/byte/negative controls, TypeScript and the full current
browser/default gate. Historical `cf8211ef` results are not fresh evidence for
this reconciled tree. See [PRODUCTS-INTEGRATION.md](PRODUCTS-INTEGRATION.md).
