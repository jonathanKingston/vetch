# Retirement inventory

The reference is the production compiler at `3769bd9cf01e5d05ab036a0cef144ded7c1ea92b`,
tree `6f282140f402bd888eead287bcb3ac435e43e85f`. [Reconstruction](../archive_oracle.sh)
checks the Git tree and applies the [Charon 0.1.343 input adapter](../charon-343.patch)
before [building it separately](../reference.sh).
The candidate here is **llbc-emit-js-reviewed**, invoked with three positional paths
and no compiler on PATH. It is opt-in. The ordinary `--shared` command and the
standalone binary have different authority. Neither the default nor the old printer
is selected to complete a failed shared compilation.

## Reproduce the checkpoint

[verify.sh](../verify.sh) runs the original CLI comparison, the reviewed package
and [check.mjs](check.mjs). The latter accepts the pinned bundle directory,
CLI work directory, build directory, joined comparison, reviewed comparison
and a nonexistent output directory, in that order. It uses Node, pinned Charon
and rustc. It regenerates 222 Rust inputs in the first four sets and 46 in a separate feature check. For existing
fixtures `original` is the SHA-256 of the corresponding reference tools source.
The other rows contain the Rust. The output directory retains fresh LLBC, exact
config, paired outputs or refusal diagnostics and SHA-256s. Each cohort has an
independent fingerprint over its ordered IDs, binding hashes and **reference**
JS and declaration hashes or exact diagnostic. Charon location and target
metadata may change. The two compilers get the same input bytes per row.

[Exceptions](exceptions.json) stores the two exact diagnostics in reference,
candidate order. A null expects emission. Rows absent from this file require
two successes. The runner needs every entry to be consumed, checks repeat
candidate bytes, and requires exit 1, exact stderr, no process fault and no
outputs on a refusal. A new admission needs a reviewed change to its expected
outcome plus its own source, runtime and refusal tests. Keep the original
fingerprints and sets fixed when adding probes.

The Charon 0.1.336 audit fingerprint was
`5fdd645017d8692eee96a8395b4ecfd6cf60c76a1e915edda0e564a4bcbd6d11`.
Replaying all 512 commands with 0.1.343 changed 15 JavaScript files, all
for `generics`. Its function table grew from 63 to 67 slots. Private names
`$f56` and `$f57` moved up by two and `$f63` through `$f89` moved up by
four. Applying just these renames to the old outputs reproduces the new
fingerprint. All declarations and bindings stayed byte-identical. The
runner checks the new bytes directly.

| Frozen selection at candidate `89b82350` | Both emit | Only reference | Only candidate | Both refuse |
|---|---:|---:|---:|---:|
| [Production command list](cli.json) | 102 | 1 | 0 | 46 |
| [Tools and additional language fixtures](audit.jsonl) | 512 | 0 | 0 | 0 |
| [Isolated functions](isolated.jsonl) | 45 | 0 | 6 | 45 |
| [Further type and operation combinations](extra.jsonl) | 42 | 0 | 2 | 66 |
| [Module combinations](modules.jsonl) | 124 | 29 | 3 | 3 |

* Of the CLI emissions, 101 are valid pairs. The repaired keyword declaration
  and the reference's silently partial export (now rejected) are tracked as
  invalid separately. Seven valid invocations require reviewed host tables.
  The unhosted binary refuses them. See the [CLI scope](../README.md).
* The 512 commands retain 424 positive fixture invocations and 88 additional
  ones. They include variants of a program. They give no negative denominator.
* The six isolated differences are returns of a tuple, a payload enum input
  and output, and byte-slice length. Two more are signed tuple returns.
  Treat these as opt-in extensions and review before any default change.
* Of the 124 matching module emissions, 102 are one selected root (first or
  last) and 22 are entire modules. The other 29 reference modules fail in
  the candidate. A further three full files fail on both sides. Selecting
  their valid root still encounters the other function in the reference
  (vector length, checked shift or str length). The shared compiler admits
  the selected root alone. This difference in admission remains explicit.

## Feature checklist

| Area | What to check before retirement |
|---|---|
| Root selection and linkage | Exercise full exports as well as individual roots, renames, unused declarations, collisions and reachable private callees. At this checkpoint 14 mixed cases hit the vector checker, five text, two optional records, two Result, and six mixed product, mutable, Option or payload boundaries. One validator must never silently drop a sibling. |
| Numeric and scalar control flow | Signed and unsigned widths, casts, shifts, overflow and wrapping, IEEE values, branch and loop lowering, panic ordering and private calls have [dedicated tests](../../../emitter/SHARED-CONFORMANCE.md). Preserve negative and malformed input cases beyond reference positives. |
| Aggregates and public data | Distinguish owned returns from live input arrays, byte slices, text views, Options, Results and nominal records. Check original getter order, length changes, identity, reentry, writes before failure and host exceptions. A valid caller can observe extra reads. A late malformed value can be rejected more strictly. See the [focused boundary checks](../README.md). |
| Packaging and binding authority | Keep CLI errors, imports, check profiles, declaration compatibility, scanner sidecars and the 2,048-byte limit. Review narrower host policy separately. The reviewed executable has no general permission for arbitrary foreign symbols. |
| Workloads and proofs | Keep native histories, browser replay and ABI controls for scanner and both TodoMVC programs. Retain source, callee and byte certificates and their mutations. Model lemmas cover specified rules only. Record performance on the same workload and exact candidate bytes before switching defaults. |
| Aeneas | Run a separate extraction and public compilation inventory using these sources and the same production reference. Report unsupported extraction, source authority, lowering, runtime differences and assisted cases separately. The revised TodoMVC integration uses Charon for effects, storage, helpers and host authority. |

These counts are for emission. The runner does not establish JS equivalence,
TypeScript compatibility for arbitrary new programs, general source preservation
or complete language coverage. The existing behavioral and proof gates still run.

## Mixed unhosted modules

The [LLBC selection](../../../emitter/src/compilation/mixed.rs) groups
roots by required boundary before lowering. The same source, public
selection and pointer width apply to all groups. Each root gets a dense
local index paired with its original public name. The source checker for
each group still validates its complete body and its reachable calls.
The command stops on the first rejection. This path requires the
standalone or reviewed package, explicit owned collections and no host
authority. Ordinary single-family units keep their existing generators.

The [assembly](../../../crates/backend-js/src/assembly.rs) moves one
restricted symbol allocator through typed lowerings. No generated local
is handed to another section. The sections contribute declarations,
including the existing helpers and checked wrappers, and an export map.
Before the only Oxc print, the assembler consumes the selected names in
order and rejects a missing, duplicate or extra binding. Restricted AST
validation, reparse and scope validation cover the whole result. No raw
JavaScript, parser splice or environment import is accepted as input.
TypeScript reuses the declaration generators. In this first combination
only the optional-record section can introduce private type aliases and
the CLI reserves the dollar prefix.

The first extension raises the unchanged set from 22 to 45 of 51 whole
modules. [Runtime and declaration checks](../module_link/combinations.mjs)
exercise the 23 newly admitted pairs from the fresh comparison. A
[separate fixture](../module_link/values.rs) interleaves all five groups.
It checks both target widths, renamed exports, proxy reads, reentry,
failure after mutation and refusal of a whole module for a malformed
selected sibling. The [Lean model](../../../proof/ClosedSections.lean)
covers nonoverlapping symbol ranges and order independence for disjoint
name maps, including the state left by a failing handler. It assumes the
actual name mapping, handler semantics and Oxc implementation. Mutations
must fail at the intended theorem. Existing source and exact-byte checks
for certified workloads remain independent.

The second extension handles the six remaining whole modules. It groups
scalar Options, payload Results, live record products and writable
receivers under their existing checks. A live receiver takes priority
over a later text argument. Direct record constructors stay with the
external validator when live receivers share their table. The empty
import policy and effect checks still apply. Type aliases use distinct
reserved prefixes for products, external records, payloads and optional
records. Nothing on this path authorizes a foreign call.

All 51 reference-positive whole modules and 102 first/last selections
now emit. [The combined replay](../module_link/combinations.mjs) checks
all 51 declaration pairs and 355 calls, including mutations, aliases,
integer edges, IEEE values and panic behavior. It interrupts the combined
live sequence at each of 60 observations, checks reentry and the surviving
state, and exercises eight malformed whole-module selections. The model
also checks that a nested reader sees the updated state. That lemma
assumes the state actions agree with their implementations.

## Behavioral comparisons on the fixed sets

* [The fixture replay](runtime.mjs) derives small inputs from the reference
  declarations. It compares the 512 declaration pairs in both directions
  and checks 4,728 executions, including 288 matching Rust panics. The
  deliberate infinite loop `loop_fixture::endless` gets declaration and
  export checks only in its four appearances.
* [The isolated replay](scenarios.mjs) makes 130 comparisons for the 45
  isolated command pairs and 112 for the 42 extra pairs, with strict
  declaration checks. Vectors include NaN, signed zero, overflow, empty
  arrays, payload variants, Unicode and mutable arguments. Observations
  include state on failure and whether the result aliases a direct input.
* The reviewed package now emits 11 isolated commands, six extra commands
  and four module commands that the reference refuses. The [regression
  checks](admissions.mjs) exercise ten changes since the earlier inventory.
  These cover both byte-sum bindings, two mutable vector writes, five
  text functions and both exports of `bad_unknown`. The checks include
  bounds failures, mutation state, UTF-8 lengths and integer overflow.
  These ten commands have no reference output and stay outside the
  paired totals. The three selected-root differences remain.
  Outputs for the two invalid CLI references stay separate. See the
  [binding and late-read restrictions](../README.md) before evaluating a
  switch. Generated examples cannot decide arbitrary getter behavior,
  complete admission parity, proof coverage or production performance.

## Additional feature checks

[features.jsonl](features.jsonl) is a separate fixed set. Each file gets
a whole-module command with owned collections enabled. The oracle accepts
40 of the 46. At `913f8875`, the reviewed package matched nine of the 40.
The numeric-vector extension adds three matches for signed/floating reads
and signed push. Temporary arrays, fresh Boolean vectors, ordered
pushes, checked offset reads, push followed by removal and paired reads
add six more. Copying a trimmed string and testing a trimmed string for
emptiness bring this set to 20 of 40. A call to a private string predicate
and choosing between two borrowed inputs add two more, for 22 of 40. Live numeric
record reads and a mixed signed and floating expression bring the total to
24 of 40. Live signed and floating writes bring it to 26 of 40. Copying and
resetting a field with two mutable receivers adds one more, for 27 of 40. A write
through a nested product brings this to 28 of 40. Replacing a String field
from a borrowed string brings it to 29 of 40. A signed Result input brings
this to 30 of 40. A live match returning another Result brings it to 31 of 40. The checked scalar Option
to Result path brings it to 32 of 40. A conditional String move into an
Option brings it to 33 of 40. A returned record containing a scalar
Option brings it to 34 of 40. Removing a record from a mutable vector
brings it to 35 of 40. Reading a vector through a shared record borrow
brings it to 36 of 40. A match on an optional word vector with an indexed
present arm brings it to 37 of 40. A direct record projection in a Result
arm brings it to 38 of 40. A conditional String success or u32 error
brings it to 39 of 40. A fresh returned text vector brings it to 40 of 40. The
[current exceptions](exceptions.json) retain every other diagnostic. Both sides reject five. A byte cast emits only in the
shared package. The other cohorts and reference hashes stay unchanged.

All 40 positive rows in this fixed feature set now emit with the reviewed
opt-in package. This count does not measure all accepted source shapes,
host behavior, declarations outside the corpus, or standalone Aeneas.
It leaves the original refusals and the additional byte cast visible.

[The property replay](observations.mjs) adds proxy traces to the four
earlier sets and compares each failing prefix with the original caller's
state. It also checks matched feature declarations and calls on small
inputs. The fixture driver skips reference refusals when generating calls.
It keeps the exact refusal checks for both compilers in [check.mjs](check.mjs).

| Set | Proxy histories | Injected exceptions |
|---|---:|---:|
| Audit | 324 | 4,444 |
| Isolated | 114 | 1,138 |
| Extra | 129 | 1,021 |
| Modules | 576 | 4,749 |
| Features | 144 | 1,164 |

The examples are witnesses for individual gaps. Their count is not a
measure of all the programs the original compiler accepts.

## Temporary array constructors

The [new source fixture](../../llbc_temp_arrays.rs) and its
[replay](../../verify_llbc_local_arrays.mjs) cover indexing an inline array
built from u32 arguments, repeated values, constants and checked expressions.
The compiler keeps the constructor inputs, index calculation and read in
source order. It permits a temporary with a mutable Charon slot only when
the array is initialized once, has one checked shared read in the same
block, cannot escape and ends storage. Named bindings and literal-only
lookups retain their existing checks.

The [model](../../../proof/LlbcFixedArray.lean) assumes the scalar
outcomes, proves that the first element failure wins and checks successful
construction followed by the index. It does not prove the implementation
of storage accounting. Both widths compare native Rust, production, Core
and Oxc. The Core comparison distinguishes overflow, underflow and bounds
failures even when the public exceptions match.
