# Typed Core IR

The default LLBC compiler and the Aeneas frontend both use this Rust
crate to check typed operations and compilation units. JavaScript
construction belongs to the [Oxc backend](../backend-js/README.md).
See the [conformance inventory](../../emitter/SHARED-CONFORMANCE.md) for
the operations and boundary policies exercised by each frontend.

## Types and operations

[`Type`](src/lib.rs) includes Unit, Boolean, unsigned `u8`, `u32`,
`u64` and `usize`, signed `i32`, `f64`, records, arrays, slices, text,
vectors and tagged values. A boundary policy restricts which types can
cross a public interface. Every validated function has an explicit
`PointerWidth::Bits32` or `Bits64` profile. The source target determines
`usize` width. Signatures, block parameters and values carry types.

Instructions are ordered SSA definitions: literals, copies, Boolean not,
width-directed binary arithmetic, comparisons, and unsigned casts. Comparison
results are Boolean. Booleans and Unit admit only equality/inequality, not ordering. Unit is a typed
singleton value; it is neither a number nor a Boolean and cannot be cast to an
unsigned width.
Arithmetic explicitly selects checked or wrapping overflow behaviour:

| Operation | Checked | Wrapping |
| --- | --- | --- |
| add/multiply | Overflow traps | Reduce modulo `2^width` |
| subtract | Underflow traps | Reduce modulo `2^width` |
| divide/remainder | Zero-divisor traps | Same unsigned result and zero trap |
| cast | Always unsigned modular conversion to target width | Same |

No JS Number/BigInt representation appears here. The reference interpreter uses
u64 payloads and u128 intermediates. Every admitted operand is below `2^64`, so
addition and multiplication fit u128; subtraction uses explicit underflow handling.
Results are bounded before conversion to u64. This is an exact Rust reference,
not a JavaScript arithmetic implementation. Floating point, signed arithmetic,
heap/reference operations are not admitted. Cyclic intraprocedural edges are supported. Calls
require closed-unit validation; standalone function validation refuses them. Source adapters
live outside this crate.

`StaticByte` embeds an immutable byte table of at most `u32::MAX` bytes.
Both pointer profiles take a `u32` index and return a `u8`. A missing byte
traps with `IndexOutOfBounds`, including all reads from an empty table.
Only the scalar result is visible to callers.

## Control flow and validation

A function consists of a signature and indexed blocks. Block zero is entry.
Each block has typed parameters, ordered instructions and one explicit return,
jump, Boolean branch or trap terminator. Jumps carry argument ValueIds, not AST
expressions. They transfer all saved values into a fresh block environment.

`Function::validate(profile)` consumes raw IR and returns an immutable
`ValidatedFunction` with private fields. Only validated handles expose execution.
Validation checks **all blocks**, including unreachable blocks:

- Entry block parameters agree with the function signature.
- IDs bind once globally; within each block only parameters and preceding
  instructions are visible. Cross-block uses require explicit edge arguments.
- Arithmetic widths, Boolean operations, comparison domains, cast sources,
  branch conditions and return types agree.
- Literals satisfy their width/profile bounds.
- Edge targets exist and argument counts/types match target block parameters.
- Edges may target any validated block, including entry and the current block.
  The same argument arity/type checks apply to backward edges. There is no
  termination guarantee; cycles and closed-unit recursion may diverge.

The interpreter authenticates argument count, types and ranges before entering
any block, runs instructions in order, preserves the first trap, and executes
only the selected branch. Standalone `execute` is unbounded and can diverge;
`execute_with_fuel(arguments, fuel)` provides explicit bounded execution with
`StepLimit`, matching the closed-unit budget semantics. A `Value::UInt` may be constructed with an invalid raw
payload, but validation and runtime argument admission reject it before arithmetic.
Expected traps and invalid foreign arguments are distinct error variants.

```rust
use core_ir::*;
let u32_type = Type::UInt(UInt::U32);
let function = Function {
    parameters: vec![u32_type, u32_type],
    result: u32_type,
    blocks: vec![Block {
        parameters: vec![(ValueId(0), u32_type), (ValueId(1), u32_type)],
        instructions: vec![Instruction {
            result: ValueId(2),
            operation: Operation::Binary {
                ty: UInt::U32, op: Arithmetic::Add, overflow: Overflow::Checked,
                left: ValueId(0), right: ValueId(1),
            },
        }],
        terminator: Terminator::Return(ValueId(2)),
    }],
}.validate(PointerWidth::Bits32)?;
assert_eq!(function.execute(&[
    Value::UInt { ty: UInt::U32, value: 20 },
    Value::UInt { ty: UInt::U32, value: 22 },
])?, Value::UInt { ty: UInt::U32, value: 42 });
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Tests and commands

```sh
cargo test --locked --manifest-path crates/core-ir/Cargo.toml --target-dir target/lint
cargo clippy --locked --manifest-path crates/core-ir/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
lean -DwarningAsError=true --root=proof proof/CoreScalar.lean
```

Tests include all 65,536 byte operand pairs for five operations in both modes
(655,360 arithmetic comparisons), edge/seeded full-width native u32/u64 oracles
(including both usize profiles and values beyond Number exactness), casts,
Booleans, branch selection, saved block-argument permutation, first-trap ordering,
argument admission and invalid IR. A compile-fail doctest prevents construction
of a validated handle. These checks are integrated into the existing Rust lint,
`tools/verify.py`, and `tools/build.sh` entry points.

## Initial Lean proofs and their limits

`proof/CoreScalar.lean` models unsigned arithmetic over natural numbers with
explicit `Except` errors. General lemmas establish successful checked result
bounds; add/multiply overflow and subtract underflow; zero-divisor errors;
division/remainder result bounds; modular range preservation; widening identity;
checked/wrapping agreement on successful checked values; and first-error/lazy
branch identities. Unit-discard lemmas establish that checked errors survive a
Unit result and that discard commutes with lazy branch selection. It uses Std only, with warnings as errors and printed axiom
ledgers. No custom axioms, admissions or sorry statements are introduced.

These are model proofs, **not** proofs that this Rust crate implements them.
Still open: validator type preservation, block-local/dominance reasoning, saved
argument transfer, interpreter progress/preservation, u128/native arithmetic
refinement, and the connection from actual Rust definitions to the Lean model.
There is no frontend correctness, JS lowering or end-to-end Rust-to-JS/Wasm claim.
Physical resource failure behaviour is outside the scalar model.

## Compilation units

PR 6 adds a frontend-independent `CompilationUnit` of validated functions, checked
export references and an explicit scalar boundary policy. It exposes immutable
views and keeps target admission in the backend. Named roots and frontend decoding
are outside Core; heap values and intra-function loops remain unsupported.

## Closed typed calls

`Operation::Call { function: FunctionId, arguments: Vec<ValueId> }` names a member
of the same immutable unit. Its result type comes from that actual callee's
signature; a caller cannot supply a separate result assertion. Arguments must
already be visible, typed SSA values and match the callee's arity and parameter
order. Every member and every block is validated, even if unexported/unreachable.

Use `CompilationUnit::validate(raw_functions, exports, boundary, profile)` for a
call graph. It derives signatures from these exact functions and validates all
members under one pointer-width profile. The older `CompilationUnit::new` accepts
only call-free handles; contextual handles cannot be repackaged under another
function table. `ValidatedFunction::ir()` still returns immutable data, and a raw
clone must be validated again.

`unit.execute(function_id, arguments, fuel)` uses an explicit stack of caller
frames. Calls snapshot arguments into a new environment, retain the caller's
instruction cursor and values, and install only the result on return. A trap
unwinds the entire pending computation. The reference budget counts each
instruction and terminator and returns `ExecutionError::StepLimit`; it is not a
JavaScript limit or a Rust panic. Self/mutual recursion are admitted. Calling a
contextual member through standalone `function.execute` requires a unit context
when its call instruction executes; call-free execution keeps its previous API.

`proof/CoreCalls.lean` adds typed-signature lookup, bounded abstract u32 results,
saved-operand transfer, result-slot restoration and error-unwinding model facts.
They do not prove the Rust signature/validator implementation, explicit-stack
step simulation, recursive termination, source resolution or any native JS/Oxc
bridge. Tests include independent native Rust controls and invalid contexts.


## Typed host capabilities

`HostCapability { name, parameters, result }` declares a host operation, and
`Operation::HostCall { capability, arguments }` calls it.
`CompilationUnit::validate_with_hosts` validates the capability table with the
functions: names are non-empty and unique, borrowed storage (`ByteSlice`,
`RecordRef`) cannot cross the host boundary, and every argument must match the
declared arity and types. Standalone validation has no capability table and
refuses host calls; host-calling handles cannot be repackaged through
`CompilationUnit::new`. The backend lowers a capability only when the caller
authorizes a named export of an already checked module (`backend_js::HostImport`).

`unit.execute_with_host(function, arguments, fuel, storage, host)` runs against
a reference `Host`. Host calls happen in program order, a host failure stops
execution, and every returned value is checked against the declared result type
before the program observes it. Without a host, the first host call returns
`ExecutionError::HostContextRequired`. `tests/hosts.rs` runs a DOM-shaped
fixture through these checks.

## Immutable nominal records and validation facts

`CompilationUnit::validate_with_records` consumes raw functions and an ordered
record-layout table. Field types may refer to any table index; iterative graph
validation rejects missing IDs and by-value cycles without assuming declaration
order. Labels must be unique within a layout. IDs are nominal: equal field shapes
do not make two record types interchangeable.

`Operation::Record`, `RecordField` and `RecordUpdate` construct, project and
functionally replace one field. Arity, field bounds and field types are checked,
including unused operations and unreachable blocks. Record comparison and raw
aggregate literals refuse. `Copy`, calls and edge transfer retain immutable value
semantics; an update never writes through an earlier value or saved alias.
Mutable borrows/storage are not represented by these operations.

`Value` is Clone rather than Copy. Record payloads share opaque immutable storage;
public accessors expose only read-only fields and the nominal ID. The interpreter
validates argument shape, nested nominal types and all integer ranges iteratively,
using the function's explicit pointer profile. Scalar consumers can borrow input
slices; there is no host-width fallback or JavaScript representation in Core.

The validator retains block-local type maps behind `value_type(block,value)`.
Backends consume these facts rather than guessing a projection's record layout.
Facts belong to the immutable validated function and are recomputed when a raw
clone is validated. Standalone validation has no record table; contextual handles
cannot be repackaged through the call-free constructor under another layout.

`CoreRecords.lean` proves typed construct/project/update, untouched-field,
last-write and saved-copy laws in a small dependent-record model. Its extensionality
lemma and laws are kernel checked without custom axioms or sorry. Actual Rust
layout validation, type-fact soundness, SSA/alias preservation, reference storage,
source-to-Core and native target representation remain open proof obligations.

## Cyclic control model

`proof/CoreControl.lean` kernel-checks soundness and completeness of a bounded
block-transition evaluator relative to finite terminating traces, simultaneous
operand transfer, and a representation simulation conditional on commuting
transitions. This model counts blocks; the Rust interpreter counts instructions
and terminators. The actual Rust validator/type-fact preservation, interpreter
simulation, Oxc lowering and native JavaScript bridge remain open. No general
loop termination or complete source-to-JavaScript verification is claimed.


### Unit pointer profile

Both raw closed-unit validation and assembly from independently validated,
call-free functions require one pointer profile for the entire unit.
`CompilationUnit::profile()` exposes that checked target contract. Mixed
32/64-bit units refuse before reaching a backend, even when a particular member
currently uses only u32. This prevents usize signatures, literals, guards and
casts from acquiring different widths across members. Existing export-error
precedence remains unchanged. Tests enforce the constructor invariant; actual
Rust validator/type-fact preservation is still an open general proof obligation.


### Record storage and ordered Core effects

`CompilationUnit::record_storage()` creates a context-bound record heap with
opaque read-only/read-write handles. Handles retain identity across reborrows;
permissions assert no source uniqueness. Nested projections capture the current
child node. Explicit snapshots create immutable values; linking an existing
node and storing a by-value payload are distinct operations. Validation precedes
mutation, and foreign handles/profile-invalid payloads refuse.

`Type::RecordRef` and explicit allocate/project/read/write/link/share/snapshot
opcodes validate against nominal layouts and access capabilities. Reference
literals and reference-valued record fields refuse. Calls and simultaneous edge
transfers preserve handles; a caller-owned `execute_in_storage` context retains
prior writes after traps or budget exhaustion. Foreign unit/store/handle contexts
refuse. `execute` creates a fresh context for local allocation.

Oxc and both source frontends still refuse storage: this stage establishes
reference execution, not mutable Rust or JavaScript admission. The staged
contract and remaining bridges are documented in
[`STORAGE-CONTRACT.md`](../../emitter/STORAGE-CONTRACT.md). Tests and the small
`CoreRecordStorage.lean` alias/error-state and `CoreStorageEffects.lean` typed-heap/action models require their own verification;
they do not establish Rust borrow validity or native JavaScript heap semantics.

A checked host may return a nominal wire record token or an optional token. This
represents an identity owned by the host. It has no Core fields and cannot be a
constant, a Rust-owned record field, a comparison operand, or a public export.
Matching the optional token forwards the same identity only on the Some edge.
Subsequent reads use typed, ordered host calls, so Core cannot treat them as pure
record projection or reuse a previous read. The target binding owns the checked
layout and the concrete representation of the host identity.

A wire vector retains the identity of a captured host array and the nominal
type of its elements. Length and indexed reads are separate ordered host
observations. A prior length read cannot justify reusing a later bounds check.

## General `Option<T>` and text equality

`Type::Option(OptionPayload)` is a general owned `Option<T>` whose payload is
Unit, Boolean, an unsigned width, `Str`, `String`, a nominal enum or a nominal
record. Nested options and references are not payloads. `OptionNone(payload)`
and `OptionSome(value)` construct it; the Some payload type is the operand's
validated type. `MatchOptionalRecord` also matches it: the Some successor
receives the payload before its explicit operands. Options are not compared.
Records may hold owned options but not `Option<&str>`.

The Oxc backend uses the default emitter's layout: exact `null`, or a fresh
`{ value }` wrapper. Public results are re-wrapped so a caller never shares a
private wrapper, and record payloads convert to their public objects. Public
Option parameters and `Option<&str>` results stay refused. A checked host
capability may return `?bool`, `?u32` or `?text` in the same layout.

`Str` and `String` admit `==`/`!=` by content (JS `===` on well-formed
strings), not ordering. No Lean model covers these operations yet.

The LLBC frontend lowers `Option<u32>` and `Option<bool>` constructors, copies
and matches to this type; Some arms copy their scalar payload. Record payloads
keep `OptionalRecord`. `Option<String>` values need source move/drop analysis
and the Aeneas frontend does not emit options yet.

### Immutable unsigned arrays (Core reference execution only)

`Type::Array { element: UInt, length: u64 }` describes a flat homogeneous array
of existing Core U8/U32/Usize values. Its length must fit the compilation unit's
explicit target usize profile, including types in unused/unreachable blocks.
`ArrayValue` stores an opaque immutable payload behind `Arc`; `Value::array`
constructs raw values, while actual argument admission checks exact type/length,
element shape and every profile-specific scalar bound. Arrays cannot contain
records, references, other arrays, Booleans or Unit. Array-valued record layout
fields explicitly refuse, preserving the separate record-storage contract.

The four new operations are `Array`, `ArrayLength`, `ArrayGet`, and
`ArraySetCopy`. Construction checks homogeneous operand types; length returns
UInt::Usize. Both indexed operations require exactly UInt::Usize, even for a
32-bit profile where u32 has the same numeric width. Get/set bounds compare the
full u64 index against the host-backed length before any index-to-usize
conversion. A failed access traps with `IndexOutOfBounds`. SetCopy checks bounds
before cloning or updating the payload and returns an independent immutable
value; ordinary Copy/call/edge transfers may safely share immutable storage.
Empty arrays are valid, with every indexed access out of bounds.

Reference execution supports arrays both standalone and inside closed units.
An array bounds trap aborts later instructions/calls, while prior writes remain
visible in a caller-owned RecordStorage. Malformed arguments refuse before body
effects. Aggregate array Literal operations, array comparisons and array casts
refuse validation. The JavaScript backend, declaration printer and diagnostic
CLI explicitly refuse array admission; there is no public array ABI, source
frontend, mutable array storage or builder policy in this stage.

Nine new handbuilt-Core test groups cover both pointer profiles and all three
unsigned element widths; exact literals/lengths, indexing/copy updates, malformed
values and lengths, dead-block validation, full-width bounds, calls/cyclic edges,
copy isolation and trap ordering through record-storage effects. They do not
claim extracted Rust or JavaScript parity. The complete Core suite/doctests,
backend suite (including array refusal checks), emitter suite (including array
TypeScript refusal), and strict all-target clippy passed on Studio. The one
compiler adjustment during validation was a style-only collapsed conditional.

`proof/CoreArrays.lean` supplies ten initial List-based mathematical laws for
checked indexing/update, unchanged length, same/different-index reads, empty
arrays, full-width bounds before a separate conversion and failure continuation.
A fresh pinned Lean 4.36 check passed with warnings as errors, one worker and
bounded memory; final axiom ledgers contain only standard propext or none. There
are no custom axioms, sorry or native oracles in the selected model. Actual Rust
validator/TypeFacts, Arc/host conversion, interpreter/frame/effect correspondence,
source frontend and eventual JavaScript/printing preservation remain open. This
is reference behavior plus small model laws, not verified array compilation.
