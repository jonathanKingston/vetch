# Historical single-root LLBC experiment

This document describes the original PR 5 comparison. Its mixed counter
module now lives at `target/legacy-reference/dist/counter-core.mjs`.
The [current browser counter](SHARED-CONFORMANCE.md) uses a complete
two-root LLBC compilation unit. The browser build installs that same
module under both `counter.mjs` and `counter-core.mjs`.

In the reference experiment, `core-counter-bindings.json` selected
`scalar_core_root: "update_count"`. Only the selected pure function
passed through validated Core and Oxc. The reference printer supplied
the mutable wrapper, guards and declarations. Today the default
compiler validates a scalar-root request and emits **all** selected
roots through the shared backend.

Selection must resolve uniquely to a local, nonexternal normal declaration.
The adapter accepts u32/Boolean signatures and locals, typed constants, initialized
local copies/moves, Boolean not, equality/inequality, unsigned less/greater,
checked u32 addition/subtraction, Boolean branches, assignment, storage markers,
validated local fake reads and return. Generic/variadic signatures, projections/references, records, calls,
loops, other arithmetic and unsupported effects fail before writing an artifact.
Original statements are checked even behind early returns. An explicit 128-block
budget bounds continuation duplication; this is an initial admission policy.

Branch continuations become forward-only Core blocks with explicit parameters.
Generated private functions transfer saved values through argument evaluation,
so simultaneous updates do not overwrite earlier operands. The backend emits all
instructions in order, including unused checked operations. Only typed u32 Numbers and Booleans enter this private ABI. Existing public
guards reject foreign/coercible inputs, while accepting negative zero; this path
preserves the legacy counter's observable signed-zero behavior. The mathematical
Core interpreter does not distinguish the two zero representations. Checked add
and sub use exact Number arithmetic in their bounded range, testing overflow or
underflow before returning. Overflow throws native `Error("Rust panic")`, matching
the existing public panic policy. The new closed builder intrinsic constructs
this error from AST; it does not accept arbitrary globals, source or Oxc nodes.
PR 4's separate thrown-token addition API keeps its original contract.

## Validation

The standard `tools/verify.py` exercises a freshly extracted, renamed Rust scalar
fixture through native Rust, the Core reference interpreter and generated Node
execution; it checks unsupported effects and missing/non-scalar roots refuse.
Counter checks compare both exports with native Rust and the unchanged legacy
artifact over boundary cases and 4,000 seeded full-width values with both flags,
including hostile inputs and SameValue zero checks. A real Chromium document
checks the opt-in module. Backend tests separately cover branch arguments,
simultaneous transfer, overflow/underflow and panic representation.

The shared scalar corpus generates Rust functions that combine typed
comparisons, short-circuit branches, local updates and checked arithmetic whose
result is discarded. Native Rust and the Core interpreter provide reference
results and traps for the four legacy local-output configurations and the
opt-in Core/Oxc path. Every Oxc-built module must also reparse to the constructed
syntax tree before the builder returns it.

`proof/CoreScalarJs.lean` proves model-level lowering for arbitrary lists of
scalar blocks. It covers instruction order, the first panic, branch selection,
and evaluating block arguments before installing the callee's locals. The
theorem uses normalized identifiers and modeled Number operations. Connecting
those models to the Rust adapter and concrete JavaScript AST remains open.

The [JsCore symbolic executor](../docs/translation-validation.md#the-counter-builds)
checks the installed shared module under `counter-core.mjs`. The kernel parses
its exact bytes, runs both exports symbolically and checks that they compute
the tree Aeneas exported for the counter model. The model theorems and the
bound follow from the executor's soundness proof. The Core alias has 13 code
mutations and one stale-byte control. The historical mixed artifact remains a
differential input.

This is per-artifact translation validation, not a general LLBC-to-Core
preservation theorem. Native ECMAScript behaviour beyond the fuzzed JsCore
model, the concrete Oxc AST/printer, Charon/frontend correctness,
and correspondence between the Rust adapter and its source semantics remain
open. Lean uses only its existing standard axiom ledger, with no custom axioms
or sorry. Tests and these certificates do not complete Rust-to-JavaScript proof.

Next steps are general LLBC/Core simulation and value/environment correspondence,
concrete AST/JavaScript primitive semantics, then wider operations/control flow.
This experiment excluded records and references from the private scalar
kernel. See [shared units](SHARED-UNITS.md) for whole-module compilation.
