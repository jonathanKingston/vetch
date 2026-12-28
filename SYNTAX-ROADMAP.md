# Toward full Rust support in Vetch

**The shared emitter is the compiler.** Run the same LLBC → Core → Oxc
pipeline for ordinary builds, syntax tests and crate comparisons. For
translation validation use the exact emitted bytes of the supported
shared profile. The old emitter is a differential oracle only. A failed
compilation must fail visibly without producing a replacement module.

Two priorities run in parallel. Preserve correct results and public
interfaces as Rust coverage grows, and deliver a safe subset of
[async Rust](examples/async-proof-spike/README.md) with real browser
operations. See [Rust support](docs/rust-support.md) for what works and
[focused verification](docs/ci.md#fast-development-feedback-and-timings) for
local commands.

## What would 100% mean?

Rustc parses, expands macros, type-checks and checks borrows. Charon extracts
typed LLBC. Vetch has to select the right declarations, lower their operations,
preserve evaluation order and ownership, and expose a usable JS and TypeScript
interface. A valid spelling can work on one receiver, target or backend and fail
on another. Two different spellings can lower to the same LLBC.

Track each **source program × target × shared profile × binding policy** once. Keep
separate results for each stage below. A later stage can be unavailable even
when an earlier one succeeds.

| Stage | Evidence to retain | What counts as a failure |
| --- | --- | --- |
| Rust and Charon | Pinned toolchain, edition, features, overflow policy, requested roots, successful LLBC | Invalid test input, extraction errors, missing roots or a timeout. Classify separately from compiler refusals. |
| Admission and emission | All expected exports, valid ES module, matching strict TypeScript declarations | Ordinary unsupported-feature diagnostic, crash, invalid JS, extra export, lost rename or wrong signature |
| Behavior | Native results, panics, observable writes and boundary checks on identical inputs. Add Chromium for browser paths. | Wrong result or exception, mutation or evaluation-order difference, nontermination |
| Translation validation | Named source model, emitter, exact JS bytes, kernel result, bad translations refuted | Missing or stale evidence, wrong proof failure, unverified output or an accepted bad edit |

For any advertised profile, publish the full list of in-scope positive cases
before measuring it. The release target is every case passing the applicable
stages, including agreed compositions and boundaries, with no silent fallback.
Track required refusals separately and require the intended diagnostic with
no partial emitter output. A missing dependency or crashed checker is a failed
run. Keep newly discovered *valid* unsupported cases on the backlog. Do not
remove them to improve a percentage.

A claim about the whole Rust language would additionally need an edition and
target policy, a grammar and standard-library inventory, and a specified ABI
and execution model for every remaining category. We have no such denominator
today. The existing fixture, shared-interface and DOM counts answer different
questions.

## Order of work

| Priority | Work | Acceptance test |
| --- | --- | --- |
| **0. Preserve executable behavior** | Keep the shared default for crate builds, the CLI and browser workloads. Fix any wrong result, panic, ownership or exported-type regression before admitting more inputs. | Run the old positive inventory through shared emission, check public names and arities, strict TypeScript, native values and writes before panic. The [retirement checks](tools/retirement.json) add independent differential evidence. Keep malformed inputs and forbidden aliases as negative controls. |
| **1A. Safe async Rust** | Advance from ready values to real suspension and resumption, retained state, replacement wakers and cancellation. Exercise promises, timers and fetch. | Match the actual Rust `Future`, prove the lowered state transitions and result against exact shared JavaScript, and require cancellation to release the active operation. Compare against original optimized coroutines in the full verification suite. |
| **1B. Borrowed bytes, text and iterators** | Extend the checked byte `map().sum()`, `position` and `rposition` cases to more predicates and adapters. Extend `collect` beyond byte copies and widening. Add byte-indexed UTF-8 views. | Start with bytecount and nom. Include empty inputs, invalid boundaries, multi-byte text, changed captures, early exit and width-sensitive overflow. Replay the same LLBC in native comparisons and eligible proofs. |
| **2. Public paths and scalar widths** | Extend the checked `u64` conversions and constant tables to further widths. Resolve unambiguous re-exports and more module configurations. | Keep phf_shared, vsimd, both Unicode tables and the bytecount re-exports as regressions. Prioritize checked iterator state and borrowed slice regions for percent decoding. Model thread-local state and unwinding before attempting fastrand. Check declaration identity, masks, shift counts and precision at 32/53/64-bit boundaries on host and wasm32 LLBC. Reject private or renamed paths without evidence. |
| **3. Compositions and ownership** | Cover borrowed outputs with explicit lifetimes, nested records, vectors, recoverable errors, `?`, closure captures, reference writeback and generic helpers. | Compare matched branches, error propagation, output shape, state after failure and cleanup with Rust. Use the scanner, TodoMVC, typed DOM and [composition inventory](tools/feature-compositions.md) as independent consumers. |
| **4. Whole libraries** | Grow from selected definitions to complete Cargo libraries under named feature sets. Separate macro and extraction costs from unsupported LLBC. | Account for every public root, including re-exports. Record extraction time, peak memory, module size, declarations and native parity. A selected function cannot stand in for the entire crate. |
| **5. Remaining semantics** | Specify dynamic dispatch, escaping closures, general destructors, borrowing across arbitrary awaits, unwinding, threads, atomics and platform-specific APIs. Review unsafe code separately. | Require a workload, an ABI, an ownership and effects model, and explicit positive and negative criteria before enabling each family. |

### Async milestones and blockers

1. [Ready](examples/async-proof-spike/ready.rs) and no-await functions are
   lazy. The first poll completes without waking.
2. [Pending](examples/async-proof-spike/pending.rs), [self-wake](examples/async-proof-spike/wake_once.rs),
   indefinitely suspended and [externally signalled](examples/async-proof-spike/controlled.rs)
   tasks exercise real pending polls and explicit drop. The browser tests
   cover rejected promises, timer removal and in-flight HTTP cancellation.
   The [browser demo](examples/async-proof-spike/README.md#try-the-browser-example)
   shows wake and drop counts for both completed and cancelled tasks.
3. [Two consecutive awaits](examples/async-proof-spike/sequence.rs) keep a
   `u32` value across the second suspension. Verify receiver identity,
   replacement registrations and release of an unpolled receiver on cancel.
4. Before broadening the grammar, connect the original coroutine to the
   lowered model, including cleanup. Pinned Charon 0.1.343 extracts elaborated
   and optimized MIR. The full gate checks the original optimized polls and
   destructors against the model. Aeneas rejects a task-context conversion
   across all seven examples, including the function with no await. The
   checked source frontend lowers a closed subset to synchronous Rust first.
   Lean starts with that model. The native and browser checks exercise the
   unproved source transformation and real scheduler separately.
   A [conditional first-poll experiment](examples/async-proof-spike/README.md#conditional-first-polls)
   compares the projected instructions before and after the frame rewrites
   for `noawait` and `ready`. With `--shared`, it checks the exact emitted
   step, wake and value exports for every `u32`. This depends on the selected
   paths, disjoint captures and tags, the Pin interpretation and successful
   drop. The [two-poll check](examples/async-proof-spike/README.md#one-suspension-and-resumption)
   covers the pending child, its saved flag, a second poll and cancellation
   at either stop. It requires the pinned 0.1.343 extractor and a reviewed
   rewrite of an inactive slot. Proving the selection itself, raw pointer
   operations, arbitrary destructors and wake callbacks remains open.
5. The separate [raw coroutine replay](examples/async-proof-spike/raw-coroutine/README.md)
   takes the original 0.1.343 constructor, poll methods and destructor
   through a Python projection into Lean. The `ready`, `pending` and
   `wake_once` examples need no LLBC rewrites in this check. The proof
   covers stops before the first poll and after each valid poll, plus
   agreement on all `u32` results for the exact shared exports. It assumes
   the serializer, standard Pin and context behavior, and a callback that
   cannot inspect an intermediate state. Raw wake requests precede tag
   publication. Host callbacks observe the updated phase.
6. The [receiver checks](examples/async-proof-spike/raw-coroutine/README.md#owned-receivers)
   follow one or two owned receivers through the original suspension and
   drop paths. Run `--receiver-paths` for the native callback checks and
   parent proof. Run `--receiver-exports` to include the pinned model and
   exact shared exports. Both assume the external receiver implements its
   poll and destruction contract. The host implementation and the timing
   of browser callbacks remain outside the Lean model.
7. The [pinned MIR replay](examples/async-proof-spike/raw-coroutine/README.md#core-lean-replay-with-the-pinned-tools-alone)
   reads the constructor, poll, storage and destructor operations from
   rustc on the original `ready`, `pending` and `wake_once` examples.
   Core Lean executes the projected operations at each stop and checks
   the expected effects derived from the accepted plan and lowered LLBC.
   Run `python3 -B examples/async-proof-spike/raw-coroutine/check_pinned_mir.py "$AENEAS_DIR"`
   on Linux with the pinned `rustc-dev` component. The [receiver variant](examples/async-proof-spike/raw-coroutine/README.md#receiver-ownership-using-only-the-pinned-tools)
   accepts `controlled.rs` and `sequence.rs` in one batch. It checks the
   saved value, ownership of the second receiver across the first wait
   and cleanup on cancellation. It assumes normal receiver replies.
   The optional `check_mir.py` compares the three unary examples against
   0.1.343 over 34 structural paths.
   These checks leave the ordinary coroutine admission rule unchanged.

## Evidence behind the priorities

The initial audit used commit `01248866` and the pinned toolchains. These
deliberately difficult samples overlap and overrepresent boundaries. The
counts are snapshots of the named experiments, with no weighting by crate
popularity. Never add them together as a syntax score.

| Initial sample | Observations | Implication |
| --- | --- | --- |
| 524 isolated scalar programs | 187 admitted at baseline. All 57,680 baseline default observations agreed with Rust. Compact local naming exposed a mutable-borrow discrepancy. | Exercise reassignment and writeback in each naming mode. |
| 291 collection and text programs | 170 admitted at baseline. There were 2,295 wrong observations in 54,545 comparisons. | Compare post-call state even if the operation panics. |
| 271 language idioms | 111 agreed, 159 were refused and one emitted an incorrect record at baseline. | Probe JS property names, nested fields and interactions between features. |
| 26 selected functions across 10 packages | Seven of the original 24 emitted at baseline. Now 20 of those 24 and both Oxc branch hints emit and link, for 22 of 26 across 20 extraction groups. | Retain a reason for each remaining refusal and look through it to the next blocker. |
| 335 original public fixture functions | 199 distinct proof registrations at baseline. | Preserve registrations, record actual proof completion separately, and require semantic mutations. |

The original probes inform prioritization. The maintained tests include
reduced regressions for closure writeback, the original `evens` loop,
`__proto__` as an own property, mismatched declarations and invalid LLBC.
Replaying 37 original positive builds with the shared compiler matched all
264 reference export names and arities. This comparison alone says nothing
about method bodies. The [retirement audit](tools/verify_retirement.mjs)
imports all 18 reference modules, checks names against their declarations
and compares scanner results across 24 combinations of text, phase and count.
It also checks all 148 individually selected shared exports.

The [Rust/JS differential suite](tools/rust_js_differential.mjs) also
checks 40 generated mixed crates, a nested-closure regression and 12
smaller scalar crates with the default shared compiler. The separate
`--shared` policy agrees on nine of those 12 and must refuse the other
three at the scalar block budget, with no output. Adding
`--canonical-output` admits all 12 with unchanged limits by sharing
branch continuations. The [reviewed seed list](tools/rust_js_shared_profile.mjs) records the exact
call counts and diagnostics.

### Proof backlog

<!-- begin proof inventory -->

The local ledger registers **298 of 372** public fixture functions (80.1%).
It includes 178 shared LLBC entries and 130 shared Aeneas scalar-unit
entries. The count excludes 10 duplicate registrations.
The number of unregistered functions is **74**.

| Largest gaps by source | Unregistered |
| --- | ---: |
| [`signed_float.rs`](tools/signed_float.rs) | 18 |
| [`collections.rs`](tools/collections.rs) | 12 |
| [`iterators.rs`](tools/iterators.rs) | 9 |
| [`closures.rs`](tools/closures.rs) | 8 |
| [`ranges.rs`](tools/ranges.rs) | 6 |

<!-- end proof inventory -->

The historical labels `default` and `compact`
describe frontend groups. Both use the shared compact-control backend for
these certificates. All 19 functions in [bit_ops](tools/bit_ops.rs) have
registrations, including sign-extending shifts and invalid shift counts.
Both loops in [guard_order](tools/guard_order.rs) now have shared LLBC
certificates, including a mutable parameter and a read from a second
slice. The claim excludes out-of-bounds failures.
[CollectionText](tools/certify_collection_text.py) covers `copies`,
`different`, `same` and `shout`, with explicit models for opaque library
calls. [CollectionPop](tools/certify_collection_pop.py) checks the order
of both pops and both checked operations while modeling the vector contents.
Eight [signed and closure proofs](tools/certify_signed_arithmetic.py)
cover checked arithmetic, comparisons, a signed match and one `FnOnce`
with two integer captures. They bind the compact shared JS to the model.
The [generic closure](tools/signed_words/generic.lean.in) has a separate
all-input proof. It checks the captured addition, two applications of the
same doubling closure and the final addition. On success the value equals
`5*x + k`. On overflow the JavaScript throws. This proof leaves the final
heap unspecified.
Four [checked add and subtract proofs](tools/signed_words/CheckedOptions.lean.in)
cover the returned scalar and private `Option` storage, including the cases
where `Some(0)` and `None` produce the same public result.
[Signed division](tools/signed_words/Division.lean.in) checks the
exact integer quotient, division by zero and overflow at `i32::MIN / -1`.
[Signed](tools/signed_words/checked_div_i32.lean.in) and
[unsigned](tools/signed_words/checked_div_u32.lean.in) `checked_div`
return `None` on zero divisors and on signed division overflow. The proofs
check the private cell and the public fallback in both fixtures.
The [signed product proof](tools/signed_words/Product.lean.in) checks that
rounding to binary64 cannot bring an overflowing result into the `i32`
range. It covers ordinary multiplication and both consumers of `checked_mul`.
[Unwrapping a result](tools/signed_words/check_unwrap.lean.in) checks the
panic on a negative input and the original value on success.
The [unsigned product](tools/signed_words/checked_mul_u32.lean.in) and
[remainder](tools/signed_words/checked_rem_u32.lean.in) proofs cover
overflow and a zero divisor through the same `Option` convention.

The [constant expressions](tools/signed_words/masked.lean.in) use an
unsigned mask and a [checked offset](tools/signed_words/shifted.lean.in).
[Signed wrapping shifts](tools/signed_words/WrappingShifts.lean.in)
mask the count for every `u32` input. [Negation](tools/signed_words/bind_negation.mjs)
uses existing models for three opaque standard-library methods after
checking their LLBC identities. [Generic selection](tools/signed_words/pick_i32.lean.in)
checks both argument positions and rejects invalid inputs even on the
unselected side. [Generic pairs](tools/signed_words/make_pair.lean.in)
check that both signed values survive a field swap and the public record
conversion. Two `Option::map` [closure proofs](tools/fixtures/mapped.lean.in)
check a captured addition and a [strict comparison](tools/fixtures/flag.lean.in).

Prioritize silent precision loss and missed panics within each group.

There are [two signed remainder discrepancies](tools/signed_words/README.md)
at `i32::MIN` and `-1`. Native Rust and shared JavaScript panic for `%`,
while the pinned Aeneas model returns zero. For `checked_rem`, the model
produces `Some(0)`. Rust returns `None` and both executables produce the
fixture’s fallback `7`. Run
`python3 tools/check_signed_remainder.py --aeneas-dir "$AENEAS_DIR"`
to check the exact emitted bytes and both counterexamples. Neither
function receives proof credit.

Refresh the table with `python3 tools/proof_coverage.py --write` after
changing the proof registrations. This also updates the ledger.
Run `python3 tools/proof_coverage.py --json` for current registrations and
`python3 tools/composition_coverage.py` for supplemental runtime cases.
The registry fixtures, async kernels, 204 DOM names and composition checks
have separate inventories. Registration is a test plan. Each
proof result needs a fresh kernel run and its own expected refusal evidence.

### Cross-check with real crates

```sh
# Start after the pinned setup in docs/ci.md. The emitter build populates Cargo's cache.
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case examples --case crates
python3 tools/probe_crates.py --aeneas-dir "$AENEAS_DIR" > target/crate-probes.json
python3 tools/probe_crates.py --aeneas-dir "$AENEAS_DIR" --crate bytecount --crate minimal-lexical
```

`examples` checks 12,055 calls across three local Cargo libraries using
their actual editions, including 336 expected panics. `crates` builds the
[native oracle](tools/crate-parity) with locked, offline dependencies.
The 2,384,838 cases exercise 23 unmodified functions in eight packages.
They include 1,792 nom predicate calls, 512 vsimd calls, 512 percent-encoding
calls, 196 Oxc string pairs, four Oxc branch hints, 222 minimal-lexical
masks (28 panics), 14,096 phf_shared displacements, 249 ptrhash checks and
142,848 bytecount folds, 279 filtered counts and 2,224,128 Unicode
identifier results. The four branch-hint
cases run in both the three-export Oxc module and the two-export proof module,
giving 2,384,842 result comparisons. The optimized native routine supplies a
second oracle for both bytecount folds, including lengths just below, at and
above word, SIMD and accumulation boundaries. The models cover the short
path. The shared compiler still refuses the full dispatcher.

The [Unicode checks](tools/verify_char_predicates.py)
also extract four pure predicates directly from two checksummed Oxc sources
and compare each on every Unicode scalar, 4,448,256 comparisons in total.
They also check the same private `syn::lit::next_chr` body in two locked
releases. Empty input and every scalar followed by `X` on the host and
wasm32 add 2,224,130 comparisons. These isolated definitions are separate
from the Cargo-root count.

[ASCII tests](tools/verify_char_ascii.py) compare direct, negated and
short-circuit uses of `char::is_ascii` and four guarded `u128` mask tests on
both targets for every scalar (15,568,896 results). The
[Lean proof](tools/fixtures/AsciiScalar.lean) checks the actual emitted
helper after decoding and detects a change to the threshold. It also proves
the four-word mask calculation and bounds for every `u128` and `char`.
Execution tests cover the JS wrapper and dynamic array read.

Both `unicode-ident` functions now use the original `lib.rs` and `tables.rs`.
The paired host and wasm32 modules each match native Rust on both answers
for all 1,112,064 Unicode scalars. The separate Cargo comparison above
uses the same case set. Keep the isolated ASCII branches as controls.
The [shared lowering](emitter/src/compilation/string_arguments/char_predicates/lookup.rs)
uses a checked byte read for each immutable table access. It verifies the
eager fallback, the order of the offset arithmetic and the maximum
leaf index before admitting this particular use of `get_unchecked`.
Changing the table bytes, width and base together must change the results
as predicted even for an odd width. Each root also has 39 rejection tests.

[Lean](tools/fixtures/BoundedByteLookup.lean) proves that checked reads agree
with reads at proved indices under these bounds. The [replay](tools/check_trie_bounds.py)
checks the exact registry payloads and the host and wasm32 quotations.
The highest indices are 5,215 and 8,063 for an 8,064-byte leaf. Two
changed tables take the index to 8,095. The proof covers table arithmetic.
Native comparisons cover decoded characters, branch selection and emitted
JavaScript. General unchecked indexing remains outside the supported subset.

The [iterator cases](tools/verify_byte_predicates.py) make 257,472
comparisons per target and naming profile. They include 72,720 checks
of `copied().any()` and `copied().all()`, 78,624 position searches, 12,528
checked sums and 8,352 collections into fresh vectors. Eight two-needle
forms account for 20,640 of the position results, split equally between
`memchr2` and `memrchr2`. These compare byte offsets, including matches
inside multibyte UTF-8 characters. Equal needles must preserve read order.
A further 24 examples combine two searches and compare their results
with the complete and streaming decimal parsers in `nom`.
The [Lean model](proof/ScalarIterators.lean) proves the short-circuit result
and read order. Reverse search returns the last matching index in the
original slice. The model assumes stable loads and a pure predicate.
Connecting those assumptions to the emitted loop remains open.
[Sum](tools/fixtures/ByteSum.lean) and [collection](tools/fixtures/ByteCollect.lean)
checks cover byte updates and the wasm32 allocation boundary. The collection
proof models the append and assumes a private vector. The JS copy loop and
indexed write are exercised by native differential tests.

`python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" --fixture MinimalLexical`
runs the native checks again and sends the same three-export module and
its LLBC to the proof pipeline. Each mask has its own certificate and two
semantic edits. The native and proof checks include `lower_n_halfway`, which
calls `nth_bit`. This extra function is outside the survey.
`NomPredicates` checks all seven byte predicates from `nom` in one module.
Each has a guard proof and a changed boundary or callee that must fail.
`PhfDisplace` checks all four `u32` inputs of `phf_shared::displace`. The
model supplies the two external `Wrapping<u32>` operations explicitly.
The `PhfPtrhash` group checks `fast_reduct32` and `hash_pilot` in their
shared module. The compiler validates the Cargo feature evidence during
extraction. [The Lean claims](docs/translation-validation.md#registry-fixtures)
start from the resulting Aeneas models and the emitted JavaScript.
`VsimdHex` relates the computed lookup table to the exact shared module for
all 256 inputs. It checks that both targets produce identical model source,
JavaScript and declarations before reusing a single kernel proof.
`OxcHints` checks `likely` and `unlikely` for both boolean inputs. The
external model gives `core::hint::cold_path()` its observable unit result.
Changing either cold branch must invalidate its proof. The six registry
groups cover 16 exports with 30 semantic edits. Their results are separate
from the local fixture functions in the inventory above.

The separate [survey](tools/probe_crates.py) uses the versions and checksums in
`emitter/Cargo.lock`. It passes definition paths directly to Charon, including
paths behind re-exports. These probes measure selected call graphs and
emission. They do not assert that `compile_crate.sh --start-from` admits every
such path, that a whole package compiles or that an emitted function has a
proof. A normal compiler refusal is recorded in the JSON. A broken extraction,
invalid module or harness error fails the command.

| Package and version | Emitted / selected | What worked or first blocked emission |
| --- | ---: | --- |
| nom 7.1.3 | 7/7 | All seven `character` predicates on the entire byte domain |
| oxc_data_structures 0.162.0 | 3/3 | `str::const_str_eq` with UTF-8 byte views and `branch_hints::{likely, unlikely}` with the exact standard cold-path hint |
| bytecount 0.6.9 | 3/4 | `naive_count`, `naive_count_32` and `naive_num_chars` work. Optimized `count` stops at closure handling and also uses raw word loads. |
| minimal-lexical 0.2.1 | 2/2 | `lower_n_mask` and `nth_bit` with assertions and `u64` shifts |
| phf_shared 0.14.0 | 3/3 | `displace`, `ptrhash::fast_reduct32` and `ptrhash::hash_pilot`. The latter two require matching Cargo package and feature evidence. |
| percent-encoding 2.3.2 | 1/2 | `percent_encode_byte` uses a checked static UTF-8 table. Its native tests cover all bytes on both targets. `percent_decode_str` needs a borrowed slice region and iterator result. |
| vsimd 0.8.0 | 1/1 | `hex::unhex` reads a computed `&[u8; 256]` table. Both target widths cover every byte. |
| unicode-ident 1.0.27 | 2/2 | `is_xid_start` and `is_xid_continue` use a guarded ASCII mask and an authenticated pair of immutable tables. |
| fastrand 2.5.0 | 0/1 | The feature-gated wildcard re-export lacks visibility evidence. `get_seed` also swaps a thread-local generator out of a cell and relies on `RestoreOnDrop` to restore it during unwinding. |
| oxc_span 0.162.0 | 0/1 | `min_edit_distance` stops at vector index and allocator instantiation. |

The [percent-decoding helper](tools/percent-helper/README.md) has a
source proof for successful and failed cursor updates and a native
comparison on every pair of bytes. It relies on five library models.
The full decoder still needs a nested mutable closure and a proof about
the JavaScript output. Its survey result remains a refusal.

### Why start with bounded indices and iterators?

The two bytecount folds and `naive_num_chars` have public re-exports.
Use `--start-from crate::naive_count` with the Cargo build wrapper to
select by public name. The test requires the same LLBC, JavaScript and
declarations as the explicit path `crate::naive::naive_count`. A detached
LLBC selection still needs the definition path.

A bounded JS number
needs proof that *every intermediate* is safe. A result bound alone misses
programs such as `(len + 0xffff_ffffusize) - 0xffff_ffffusize`. At length
one, the addition overflows on wasm32 but succeeds on the 64-bit host.
Aeneas leaves these iterator calls opaque. A native comparison does not
prove that an arbitrary iterator satisfies this bound. The
[Lean iterator model](proof/ScalarIterators.lean) proves that the indexed
loop returns the count or stops at the first overflow. It also checks
byte shifts and the non-continuation-byte predicate in `naive_num_chars`.
The model assumes stable loads and a pure predicate. The link from
opaque Rust library operations to this model remains open.

An exploratory Syn scan of 1,890 Rust source files in 105 locked packages
found 345 `map`, 204 `collect`, 102 `any`, 54 `all`, 52 `filter`, 35 `position`
and 27 `fold` calls in contiguous chains from iterator-like producers.
These are syntax counts. The scan includes inactive feature branches,
does no type resolution and misses macro expansion and chains split across
variables. Use it to pick follow-up samples, then confirm on actual LLBC.

Unsliced extraction is a distinct cost. In one exploratory run nine of ten
libraries extracted before a 120-second per-package timeout, with nom timing
out. phf_shared produced about 1.09 GB of LLBC unsliced and 244–274 kB per
selected graph. A selected-root success should always retain its selection
and feature list.

## How to land the next feature

Keep the real caller and the smallest failing Rust example. Add native
boundary values, an invalid JS input, an adjacent unsupported case and a
malformed LLBC check. A wrong value, panic, write or drop in admitted code
blocks widening the grammar.

```sh
# Edit loop. Select as many related cases as needed. The compiler builds once.
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case iterators --case closures --case collections
python3 tools/validate.py async --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py lean-models --model ScalarIterators --model CoreByteBoundsReuse

# Batch and get a focused rerun command for each failing group.
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --jobs 2 --timings-json target/syntax.json
python3 tools/validate.py certificate-preflight --aeneas-dir "$AENEAS_DIR" --fixture ClosureCalls
python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" --fixture ClosureCalls.selected_bump --fixture MinimalLexical
python3 tools/verify_async.py "$AENEAS_DIR" --proof-case sequence --mutations
```

A preflight diagnoses extraction, generation and execution problems without
certifying an export. Reuse compiled checker libraries, then regenerate the
selected artifacts, proofs and negative controls. Keep two workers at most
for the heavy proofs and try one on a memory-constrained host. Fix failed
groups, repeat the batch, then run the [full gate](docs/ci.md#reproduce-on-linux-x86-64)
including browser, declaration, mutation and reproducibility checks. Record
time and memory alongside outcomes so a faster cycle cannot hide lost checks.
