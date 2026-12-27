# Shared CLI packages and historical comparison

The [default compiler](../../emitter/src/main.rs) is
`llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json`. It validates the
selected LLBC program and produces JavaScript through Core and Oxc.
The [crate wrapper](../compile_crate.sh) builds this compiler with
`backend-js/compact-control`. Neither compilation path falls back to
the historical printer.

This directory tests separate packages against the compiler at
`3769bd9cf01e5d05ab036a0cef144ded7c1ea92b`. The
[archive check](archive_oracle.sh) pins the Git tree before the
[reference build](reference.sh). The [adapter audit](../cli_parity/README.md)
also uses a reference built from the working tree with Cargo feature
`legacy-reference`. That feature enables a dedicated
`llbc-emit-js-legacy-reference` executable for differential checks.
The historical binary, the feature-gated reference and today's default
compiler are three distinct inputs to verification.

## Command policies

| Entry point | Host and selection rules |
| --- | --- |
| `llbc-emit-js` | The application compiler. Uses reviewed host policies, checks selected public roots and recognizes supported unhosted collections from signatures. |
| `llbc-emit-js --shared` | Compatibility adapter. Requires explicit authority for a hosted input. Its `--canonical-output` flag enables an extended profile. |
| `llbc-emit-js-shared` | Package with explicit host and payload switches. The 149-command comparison exercises this executable. |
| `llbc-emit-js-standalone` | Three paths only. Requires an unhosted program. |
| `llbc-emit-js-reviewed` | Three paths only. Uses the same closed host registry as the application compiler, with its own unhosted admission rules. |
| `scalar-unit-emit llbc` | Direct manifest and boundary policy. Supplies independent reference outputs for supported profiles. |

The packages share [selection and validation code](../../emitter/src/shared_cli.rs).
Their public surfaces differ. For example, the compiler admits supported
unhosted `u8` and `u64` parameters and results, and `usize` results.
It can infer a collection route from selected `Vec`, string, map or
non-byte slice signatures. The checked lowering still validates the
declaration, layout, ownership and operations. The package tests below
name the exact interface they exercise. Neither their successes nor
their refusals measure all syntax accepted by the application compiler.

For a quick check of current compiler behavior, use the [syntax driver](../verify_syntax.py).

```sh
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" \
  --case const_items --case iterators --case collections --case crates
```

## Build and use

Use the pinned native Rust toolchain, locked Cargo caches and Node. Run from
the repository root with an isolated Cargo target and a new build directory.

```sh
bash tools/cli_equivalence/build.sh "$TARGET" "$BUILD"
emit="$BUILD/package/llbc-emit-js-shared"
mkdir "$DIST"
"$emit" "$INPUTS/counter.llbc" "$DIST/counter.mjs" bindings.json
"$emit" "$INPUTS/counter.llbc" "$DIST/counter-core.mjs" core-counter-bindings.json
"$emit" "$INPUTS/host.llbc" "$DIST/host.mjs" bindings.json \
  --host-bindings counter-host-bindings.json
"$emit" "$INPUTS/scanner-host.llbc" "$DIST/scanner.mjs" scanner-bindings.json
printf '%s\n' '{"imports":{},"host_signatures":{}}' > "$BUILD/no-hosts.json"
"$emit" "$INPUTS/todo.llbc" "$DIST/todo.mjs" todo-bindings.json \
  --host-bindings "$BUILD/no-hosts.json" --wire-views --external-views
dom="$INPUTS/revised/dom-bindings.json"
"$emit" "$INPUTS/revised/todo-dom.llbc" "$DIST/todo-dom.mjs" "$dom" \
  --host-bindings "$dom" --wire-views --external-views
```

The input names above follow the comparison runner. The original DOM app
uses its own extracted LLBC and reviewed table in `$INPUTS/original`.
The CLI writes a new sibling `.d.mts` for each `.mjs`. A paired command can
still place `--with INPUT.llbc OUTPUT.mjs` before host options. All requested
modules are checked before opening outputs. Ordinary write failures roll back
new files. A crash can still interrupt multi-file publication.

The [build](build.sh) uses one Cargo job. The [linker](link.mjs) reads
Cargo artifact messages and records the library hashes and features in
`package/package.json`. It links three backend configurations into **each**
of the three package executables. Each executable reads the bindings once,
selects the corresponding configuration and propagates any error. It
requires no other compiler on `PATH`. The ordinary Cargo binary has the
single backend configuration chosen at build time.

| Binding request | Selected shared implementation |
| --- | --- |
| Neither local flag | Ordinary backend |
| `readable_locals` only | `compact-dispatch` with descriptive locals |
| `compact_locals` with either readable setting | `compact-control` including compact dispatch |
| `checked_add_only` | Check the closed operation subset before emitting with the selected backend |
| `scalar_core_root` | Independently validate the selected scalar root and emit all selected roots as one shared unit |

The two counter bindings produce identical modules with two real roots.
Arithmetic is embedded. The staged site retains the exact `scalar.mjs` and
`scalar-add.mjs` files for compatibility. The scanner budget includes
the add-only sidecar even though the compact scanner has no imports.
Host paths and aliases must still match.

The exact [project bindings](../../bindings.json) can span independent
single-module invocations. A name absent from one module may belong to
another. A present private symbol, unknown selection or unused custom
mapping still fails validation. The path of the file grants no authority.

In the explicit package, a host requires a separate policy. Static text
uses [counter-host-bindings.json](../../counter-host-bindings.json). The
DOM route requires a reviewed table and both `--wire-views` and
`--external-views`. In the default and reviewed commands the registry
supplies the matching policy. The declarations and signatures in LLBC
are checked in either case.

Use `--owned-payloads` for snapshot conversion or `--live-payloads` for
checked reads of the original argument in the explicit package. Both
require one unhosted module with the project table or a custom binding
that sets `owned_collections`. Live observations include reads between
validation and use. A failed check cannot switch to the snapshot codec.
The gate compares live bytes with an independent driver and exercises
cross-argument writes and exceptions.

## Plain value modules

A single `llbc-emit-js-shared` request without imports, host policy, project map,
owned collections, add-only or hybrid request can also select the checked
live path directly. Selection inspects the selected roots' local types
for a nonempty tuple, local enum with fields or standard Result. The
hint grants no authority. The same inputs must pass full value admission
including nominal types, control flow, cleanup, callees and the public
boundary. Scalar and tagged inputs only are allowed. An escaping identity
or malformed tuple fails the command without a second compilation attempt.

The plain-value gate checks 23 unflagged module and individual-root pairs
against the reference, strict declaration compatibility, separate fresh
builds, exact agreement with explicit live output, native cases, changing
getter and alias traces and 13 exact refusals. A late invalid payload still
fails closed even where the reference would coerce it. The earlier explicit
modes and the project-wide table keep their own admission rules.
These comparisons reuse the existing checked lowering. They do not
establish a general theorem about the selector or JavaScript observations.

## Indexed collection updates

A single owned module can explicitly request
`--host-bindings EMPTY.json --wire-views --external-views` where the empty
policy contains exactly `{"imports":{},"host_signatures":{}}`.
For a mutable record, a u32 key and a boolean result, require the original
checked wrapper, live reborrow, forwarded key, literal mode and unique private
worker. Reuse the original indexed loop, including checked cursor arithmetic,
separate captures for each operation and allocation-only cleanup. The Core
entry rule accepts only a literal and a private call returning its result.
Existing callers that require a particular mode still check that mode.

The reference replay uses both target widths, all three roots together and
each root separately. It checks the public declarations, repeat and direct
bytes, duplicate IDs, row aliases, getter changes and every recorded throw
position, including partial splice writes. A valid changed literal changes
the operation even when the export name remains fixed. Malformed calls,
private roots and missing authority are separate negative cases.

`IndexedForward.lean` checks the abstract forwarding protocol for a live
receiver, including the post-guard state and a worker exception. It does
not establish equivalence of the full source loop or Oxc output. Direct
mutations of the mode and forwarded state must fail at the named theorem.

### Closed scalar dispatch

The same empty-table external mode also admits a public mutable receiver
and two u32 inputs when a checked local constructor and TryFrom selector
lead to a single scalar field assignment in each successful arm. The
unknown code must return without writing. A successful arm can assign a
u32 literal or copy the original handle directly or via a private helper.
The source check covers the constructor, conversion, scoped reborrows,
copy evidence, callee body, receiver, field, lifetimes and unwind paths.
This path cannot authorize imports or a custom destructor.

`scalar_dispatch.mjs` runs the original fixture on both widths. It
compares the ordinary and selected exports against the independent
emitter, native execution and strict declarations, including dynamic
property reads, writes, a throw after the setter commits, invalid inputs
and a changed literal. The Core test checks the receiver and write trace.
`CoreDispatchPrefix.lean` relates a list of authenticated actions to the
comparison chain for an arbitrary store operation. The Rust recognizer,
Core instruction emission and JavaScript effects require separate checks.

## Optional text and ordered callbacks

The packaged primitive host path accepts one reviewed policy via
`--host-bindings emitter/src/optional-text-host.json --checked-options`.
The caller still supplies the original bindings, including both imports,
their signatures and `owned_collections`. The independently supplied policy
must match the checked-in bytes. LLBC resolution checks the actual foreign
symbols and their types before lowering. Wire, external, paired, callback
state and add-only modes cannot be combined with this flag. The default
compiler and the reviewed package can select this policy from matching
imports and signatures without a switch.

The `checked_rust_options` manifest selects LLBC's optional value rules.
A discriminant-only consumer of `Option<String>` checks the own text field
once. An outer `Some` can move an owned `Option<String>` into the result.
The JS wrapper is new and keeps the opaque host result, even when that inner
value is null. Text release requires the canonical opaque String declaration,
the instantiated Option destructor and the checked unwind continuation.

For an initially empty, locally owned `Vec<u32>`, the checker accepts a
straight-line sequence of two-phase pushes around scalar calls followed by
a single move into the result. It checks reservation identity and lifetime,
every unwind release and the vacated final drop. Calls remain in source
order. A throw leaves earlier host effects visible and stops the sequence.
The private vector is inaccessible to the host. The count of append sites
bounds its length.

`optional.mjs` checks both package profiles, identity, Unicode, getter
order, throwing and reentrant calls, 25 LLBC mutations and 11 host policy
refusals.

## Named callbacks

The packaged command accepts `--host-bindings emitter/NAMED-CALLBACK-HOSTS.json
--named-callbacks` with the original callback bindings. This authority is
separate from the option, DOM and static-text policies. It covers a fresh
state constructor, a handle projection and private named functions with
checked word increments and an optional event store. The resolver consumes
the original target, reification, forwarding and cleanup witnesses. Only the
checked arithmetic uses the scalar Core kernel. Typed Oxc builders implement
the surrounding callbacks, registration and state accesses.

The [callback audit](callbacks/README.md) runs beside the joined comparison.
It requires the same executable and the same two public JS and declaration
pairs, including the reference pairs. It exercises 32-bit and 64-bit inputs
and a different application with changed registration order. The model
proofs cover selected schedules. Late invalid word or length observations
can be refused more strictly than in the reference, and arbitrary callback
bodies remain outside this route.

## Reproduce the comparison

Use the [joined CLI audit prerequisites](../cli_parity/README.md), Python 3,
the pinned Rust wasm32 target and local commit
`3769bd9cf01e5d05ab036a0cef144ded7c1ea92b`. Supply absolute paths with
new run and proof directories. The Aeneas input below is the independent
`scanner-aeneas.mjs` from the existing compact scanner gate.

```sh
bash tools/cli_equivalence/run.sh "$AENEAS_DIR" "$TARGET" "$RUN"
node tools/cli_equivalence/proof.mjs "$RUN/audit" "$AENEAS_SCANNER" "$PROOF"
```

The runner verifies the original tree before extraction. For compiler builds
it applies [a standalone Charon 0.1.343 reader patch](charon-343.patch) to
the archive. The patch updates the input version, declaration slots, linked
names, outlives tag and readable-order test. It leaves the reference
lowering and printing code intact. The audit records the patch digest as
`referenceAdapter`. Partial archives for proof replay stay unchanged.

The runner builds the reference from the adapted archive and uses
`build.sh --audit` to include independent comparison binaries. It regenerates
the LLBC inputs, checked runtimes and native controls. The pinned reference
is run on the same bytes as each candidate. Both commands run with an empty
executable search path. The joined strict audit remains a separate gate.

* `strict-audit/report.json` records the adapter comparison, including
  required refusals and the isolated Rust replay.
* `audit/report.json` records arguments, hashes, exports, imports,
  diagnostics, invalid legacy successes, new shared successes and
  differences in generated code. For paired successes the script also
  compares the shared JS and declaration bytes with the corresponding
  direct unit build. Strict TypeScript checks export names and both
  assignment directions.
* `site` stages the counter and revised TodoMVC pages with 18 CLI and
  runtime files in `dist`. The five separately generated counter unit
  and Aeneas files have their own checks. `audit/original/site` contains
  the original TodoMVC page.
* [proof.mjs](proof.mjs) stages the packaged scanner and the supplied
  Aeneas bytes. It checks both fixed renderings, loop and bounded result
  claims, raw bytes, stale equalities and a forgery in Lean. It assumes
  modeled byte views and fuel bounds. Extraction, dynamic getters, CLI
  authority and general JavaScript semantics remain outside that proof.

The [integrated runner](verify.sh) reuses `cli/audit` from the adapter
audit and writes the package comparison to `cli/equivalence`. It adds
standalone and reviewed runs, the independent fixture inventory, scanner
checks and focused profile tests. [Full verification](../verify.py)
also exercises the packaged pages in Chromium. These callers use
different output directory names from the local `run.sh` above.

## Reading the command counts

[check.mjs](check.mjs) keeps all 149 historical requests, including
multiple widths and profiles. The archive compiler emits 103 times.
Of these, 101 valid successes require paired JS modules and compatible
declarations. The reference also emits invalid TypeScript for keyword
exports and silently drops a missing selection. The shared packages
repair the keyword aliases and reject the incomplete selection.

| Candidate on these 149 requests | Paired outputs including repaired keywords | Additional outputs | Refusals |
| --- | ---: | ---: | ---: |
| Explicit package | 102 | 1 | 46 |
| Standalone package | 95 | 0 | 54 |
| Reviewed package | 102 | 0 | 47 |

The `refusals` list in the explicit report tracks **46 archive
refusals**. Both commands reject 45 of them. The project bindings now
allow `Result::unwrap` on the frozen `result_unwrap` fixture through the
explicit package. `sharedOnly` records that new success separately. The
test checks the numeric declaration, values, panic, invalid arguments
and rejection of a missing `Debug` witness. The explicit package’s 46
refusals consist of the 45 common refusals plus the partial selection.
The standalone and reviewed payload policies still reject the frozen
fixture. The current [Rust fixture](../result_unwrap.rs) instead checks
the rejection of `unwrap_err`.

Seven valid hosted requests account for the difference between standalone
and reviewed results. The [standalone replay](standalone.mjs) checks
26 additional outputs and seven malformed or unauthorized requests.
The [reviewed replay](reviewed.mjs) repeats the seven hosted successes
after moving the inputs and exercises 23 negative controls.

### Separate language inventory

The [inventory runner](inventory/check.mjs) compiles fresh Charon inputs
from five cohorts. The checked-in [exceptions](inventory/exceptions.json)
give the following **expected** counts for the reviewed package and the
archive reference. Each request is a source and binding combination.
These rows are separate from the 149 historical commands.

| Cohort | Rust inputs | Both emit | Archive only | Reviewed only | Both refuse |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Tools and language fixtures](inventory/audit.jsonl) | 65 | 512 | 0 | 0 | 0 |
| [Isolated functions](inventory/isolated.jsonl) | 48 | 45 | 0 | 6 | 45 |
| [Other combinations](inventory/extra.jsonl) | 55 | 42 | 0 | 2 | 66 |
| [Modules](inventory/modules.jsonl) | 54 | 153 | 0 | 3 | 3 |
| [Features](inventory/features.jsonl) | 46 | 40 | 0 | 1 | 5 |
| Total | 268 | 792 | 0 | 12 | 119 |

The 923 requests check exact reference fingerprints, repeated output
bytes and refusal diagnostics. These are emission checks. Native results,
observable property access, failure order, JavaScript behavior and Lean
certificates require separate tests. The [inventory history](inventory/README.md)
also records earlier checkpoints.

## Public names in unhosted modules

The packaged CLI can select a function one module below the crate root. It
requires an unambiguous definition name, Charon's public and exported flags,
the separate item index, and the original Rust file, span and function text.
A public module or a same-name re-export in the retained crate source must
justify that name. The parser reads only the files inside LLBC.

One wildcard form can establish a same-name use. A private, unconditional
`mod helpers;` must resolve to a separate file of functions, and the root
must contain one unconditional `pub use helpers::*;`. The parser checks
for shadowing even in conditionally compiled siblings. It accepts only
nonconflicting root functions, external module declarations and simple
private imports alongside this re-export. A second wildcard, a rename,
a path override on the module, a macro item, a conditional re-export or
an inline module disqualifies this form. The selected function still needs
the same public, exported, source and index evidence. This check assumes
the retained files and compiler metadata describe the same crate.

For a selected Cargo build, `tools/compile_crate.sh` also accepts an
unambiguous `crate::name` re-export from one private module. If Charon
omits the declaration under that spelling, the compiler reads the
embedded root file to find the definition path and repeats extraction.
The Cargo receipt and root file must match on both runs. Every requested
definition must then pass the original checks. The three public
`bytecount` functions produce the same LLBC, JavaScript and declarations
as the explicit definition paths in `crate::naive`. Standalone LLBC selection
still requires the defining path.

An alias alone, other wildcard forms, a private parent without a re-export,
or missing or conflicting evidence fails closed. The older adapter, checked
hosted policies, scalar-root and add-only profiles keep their existing scope.

The five successful JSON profiles use the unchanged ten-root extraction.
Each runs the original JSON oracle on both emitters. The shared modules
also run the native Todo histories. Independent Rust visibility fixtures
and changed LLBC documents exercise rejection with no new files.
No Lean proof covers root selection.

## Owned return values

For unhosted owned collections the standalone package also accepts a
validated String, a vector of u32s or a vector of records as a result or
record field. The regular Core/Oxc return converters create fresh arrays
and nested records. This selection grants no access to a caller's array
or record, no new borrow or cleanup rule and no host capability.

The verification suite compares six existing Rust fixtures at both pointer
widths. It checks exact direct and repeated output, compatible declarations,
detached arrays, native behavior and refusal without files. The vector
fixtures cover empty vectors. The string comparison selects `make` from
the original module. The module's conditional drop in `into_record`
still fails closed and has its own negative check.

### Returned String fields under explicit ownership

For a standalone unhosted request with `owned_collections` and
`--owned-payloads`, a selected record result containing a String selects
a separate checked LLBC path. It accepts zero-input String producers
and products containing a single owned String returned through a local
and a temporary. Both transfers must be moves. The ordinary ownership
walk checks the conditional destructor identities and unwind order.
This preserves the original scalar and unflagged refusal checks. A
rejected program is never retried through the other payload compiler.

`owned_outputs` compares the original module and selected function on
host and wasm32, including a native field read, fresh object identity,
embedded NUL and Unicode, strict TypeScript, matching repeat bytes and
malformed source and user destructor refusals.

### Fresh vectors returned from scalar arguments

The additional unhosted tests in `returned_vectors.rs` and `fresh_numbers.rs`
cover straight-line pushes into a new vector. The checked path copies
arguments of one type drawn from u32, bool, i32 and f64. It can assemble a fresh scalar record
from moved u32 copies. It authenticates the
original Copy witness, the private receiver reservation, the push and
element types, the final move, the destructor, and the exact argument
retirements on normal and exceptional paths. The scalar-row case requires
the existing no-destructor witness. This scope excludes borrowed inputs,
user destructors, arbitrary helper calls, and loop-carried vectors.

The public package still requires owned collections for these results.
The host and wasm32 extractions check push order, field order, detached
arrays and rows, strict declaration compatibility, exact direct and repeat
bytes and rejection without outputs. `CoreVectorAppend.lean` proves the
order of a fitting sequence of completed pushes from the empty vector.
The theorem assumes validated items and the capacity bound. It leaves
source admission, allocation and JavaScript representation as separate
obligations.

For i32 and f64, only the return slot and its validated private owner
receive the new vector type. Host capabilities, input collections and
record fields keep their existing admission rules. The numeric replay
covers reordered and repeated copies, fresh arrays on every call and
invalid scalar arguments. The Core interpreter and both emitters agree
on negative zero and NaN classification. The Lean model checks that
encoding the copied arguments commutes with the bounded build.
NaN payload preservation across JavaScript is outside the contract.

### Private vectors returned inside a product

The unhosted LLBC route recognizes a private zero-argument producer only
at the fresh owner of a checked read-only traversal. Each activation
reserves the same local vector, builds a row from scalar literals and one
owned string from promoted text, and pushes the row once. The source check
binds the element and field identities, typed moves, retirement order,
conditional drops and unwind edges. The vector is moved through a local
into the result. No input record, host import or wire view participates.

`private_rows.mjs` checks the original private-vector observation fixture
on host and wasm32, both selections, strict declarations, direct and repeat
bytes, a changed last item and exact refusals. The existing pinned
observation test also executes the complete Core unit for both inputs.
`CoreVectorAppend.lean` proves ordered observation and short-circuit failure
for a bounded sequence in a list model. Source recognition, cleanup
metadata, heap behavior and target generation remain separate obligations.

## Scalar Option arguments and results

For an unhosted program with `owned_collections` and a public
`Option<u32>`, `Option<i32>`, `Option<bool>` or `Option<f64>`, the package uses the
checked Option boundary. Each public wrapper is `null` or an object with
an own `value` property. On typed inputs the boundary preserves the reference
validation reads (three for a u32, four for an i32, one for a bool or f64).
An ignored payload adds no reads. Each binding observes the live object
again, after the preceding argument checks and operations. A second match
or two aliases can therefore see a new value. Each successful owned Some
result uses a fresh wrapper.

The [floating-point comparison](scalar_options/float.mjs) treats both zeros,
subnormal numbers, infinities and NaNs as present numeric values. Absence
uses null. Core retains the original binary64 bits. JavaScript tests check
the sign of zero and NaN classification without requiring bitwise NaN
payload preservation. The checked Option path validates the primitive
Copy implementation and trait arguments on both the float payload
projection and later float copies. A getter returning text after
successful validation is rejected even if the reference returns that text.

Functions with live Option arguments can use scalar operations and return
a freshly constructed scalar Option. Each returning block must define its
own Some or None and return that exact value. This rules out forwarding an
input as a block argument and returning it, even on just one branch.
An input wrapper cannot be returned, stored or passed to another function.
There is no authority for host imports, aggregate layouts or byte-slice
arguments in this profile. The earlier direct scalar boundary still refuses
public Option inputs. The direct comparison uses `checked_rust_options`.

The test suite compares the original command, Core execution and the
packaged strict, dispatch and control modes on host and wasm32 extractions.
It also checks strict TypeScript, reproducible output and exact refusals.
The `ScalarOptionReads` model establishes schedule agreement when each
successful getter returns a typed value. The new checks reject a getter
returning an invalid value even on a later projection. The reference may
return an out-of-range word in this case. This stronger rejection is
recorded separately. The model leaves source lowering, JavaScript numeric
predicates and printed code outside its claims.

## Byte reads in packaged unhosted scalar modules

In the reference an ordinary byte index observes the length again, even
when the surrounding loop just tested it. For example, if lengths observed
at entry, the first guard and the first index are 2, 2 and 0, the index
panics before reading byte 0. The shipped scanner omits this third length
read and observes byte 0. The packaged compiler uses both local flags and
a restricted loop prefix to select guard reuse. The existing bounds proof
still has to establish the receiver and index. Other reads check the index
at full width against a fresh length. The direct LLBC unit switches
`--checked-byte-reads` and `--compact-byte-reads` exercise those two policies
on unhosted scalar units. The application compiler can additionally use
the backend’s bounded byte-read plan when both local flags are not set.
The installed scanner uses the compact-control LLBC unit, whose JS and
declarations are checked against a fresh compact replay.

Nine scanner profiles run 4,247 histories each, plus 307 differential
observations across them. Fourteen additional guard cases run 358
comparisons including aliases, changing getters and injected exceptions.
The original guarded bytes and their controls remain separately pinned.
The Core prefix check uses
instruction shape and proven aliases. Matching every source-level local
use and loop transformation in the reference remains an open question.

## Owned records consumed at return

The opt-in external mode can validate an owned nominal input, then
return unit or copy one u32 through a sequence of record fields. Supply
`--host-bindings empty.json --wire-views --external-views` with empty
`imports` and `host_signatures`. The source must retire the argument with
the original conditional, allocation-only release on the checked normal
and unwind paths. The source matcher checks the Copy proof, destination,
nominal field path and destructor identity. User-defined drops refuse.

The input remains live during validation. A subsequent projection starts
again at the argument and reads every field once, in order. The final
observation must itself be a u32. A getter that starts returning -1 on
that last read exposes a difference with the reference, which returns
the invalid value. The checked path raises RangeError.

`consumed_records.mjs` compares both extraction widths, both individual
exports and the complete module. It tests changing receivers, shrinking
arrays, read exceptions, TypeScript compatibility, negative source changes,
native retirement, and exact repeated and direct output. The Lean model
assumes authenticated paths and typed successful reads. It proves trace
order, stopping at a failed read and erasure of allocation-only cleanup.
It does not connect the implemented matcher or JavaScript to that model.

## Original arguments for unhosted modules

The same build also links `llbc-emit-js-standalone`. Selecting this binary
chooses a fixed policy that allows no host imports. It takes exactly the
three positional paths, including the original binding file.

```sh
"$BUILD/package/llbc-emit-js-standalone" "$INPUTS/todo.llbc" "$DIST/model.mjs" todo-bindings.json
```

The standalone entry shares all three code generators with the explicit
command. For a selected owned record receiver it can supply the fixed
empty host table to the existing external validator. The checked return
path handles zero-input text fields. Tagged and tuple values use live
observations. These choices are made before lowering. A failed check
terminates the command. Neither a path nor a source declaration can
supply host authority. Only the pinned project-wide map can contain
unused counter imports, and foreign declarations are refused even there.

`standalone.mjs` replays all 149 original invocations. It requires the
tested JS and declaration bytes for 95 pairs, including the fixed
keyword declaration and the independently replayed **live** payload pair.
It requires 47 ordinary refusals, including the partial export defect,
and seven refusals of valid hosted programs. Those inputs need either the
explicit host policy or the reviewed executable. The standalone replay
also checks 26 selected outputs and seven malformed or unauthorized
requests. Its observations apply to this package policy.

## Three-argument command with reviewed hosts

The same build links a separate `llbc-emit-js-reviewed` executable. Choosing
it opts into a closed set of host authorities. For example, the following
commands use the original binding files with no extra switches.

```sh
"$BUILD/package/llbc-emit-js-reviewed" "$INPUTS/host.llbc" "$DIST/host.mjs" bindings.json
"$BUILD/package/llbc-emit-js-reviewed" "$INPUTS/revised/todo-dom.llbc" "$DIST/todo-dom.mjs" "$INPUTS/revised/dom-bindings.json"
```

The [registry](../../emitter/src/shared_profiles.rs) compares imports,
signatures and callback state with the embedded optional-text and named
callback policies. For DOM it authenticates the entire input snapshot
against the two independent Lean-generated SHA-256 pins. For the exact
project map, foreign declarations require the separate embedded static
text policy. The chosen compiler still checks the source, host contracts
and target identities. Altering the path alone has no effect. Changed
policy content, a mismatched source or extra CLI options fail without a
second attempt. For unhosted scalar units without records, the reviewed
executable permits byte signatures even with the owned-collection setting.
No new collection layouts or host permissions follow from that setting.

The [replay](reviewed.mjs) runs the 149 commands with an empty PATH.
It requires 95 pairs from the standalone comparison and seven from the
explicit hosted comparison. This covers all 101 valid legacy outputs
and one repaired keyword declaration. The historical replay still checks
all 47 refusals. The reviewed package retains 45 of them. For the other
two, [a separate comparison](current_bytes.mjs) requires the current
default and reviewed executables to accept the same byte switch inputs.
Each profile checks 2,560 executions, strict declaration compatibility,
repeatable output and 28 refusals without output. The wasm32 profile
also checks the Wasm control. These are current-only acceptances.
The replay retains strict TypeScript, repeated hosted builds from
relocated inputs and 23 negative controls. Exact JavaScript and declaration equality to the
tested shared modules ties these results to the separate browser and
host replays. Host implementations remain a deployment obligation.
The application compiler shares this host registry. Its unhosted
signature checks and profile selection are tested separately.

## Live nominal product arguments

The three-argument standalone entry accepts named records containing u32,
bool and other admitted products under `owned_collections`. A single
shared record reference may supply a scalar result when its declaration
and body have the matching late-bound region. It can be followed by
u32 and bool parameters. All public argument guards run in source order
before a private field read. A failing scalar guard retains the effects
of checking the record and prevents the body from reading it again. Mutable operations and
allocation-only release remain under separate source checks.

The guard checks own fields in source order. It permits unrelated keys
and repeats the complete path to each nested field. The private Core
function receives the original identity. Each used scalar is checked
again at the point of access. A valid result can contain newly constructed
records. A borrowed input identity cannot be returned or stored in an
owned result. Tuple layouts and sum slots cannot be reinterpreted as
named products. Expansion of a structural guard is bounded.

A by-value record moved directly from the sole argument to the return
slot keeps its JavaScript identity. The source checker requires the exact
move and lifetime sequence. The backend checks that the ordinary owned
Core function has one block, no instructions and a return of the matching
parameter. The guard runs once and the return skips field reconstruction.
A new aggregate with the same type still passes through the result codec.
This preserves extra properties, prototype and getter effects at the JS
boundary. It does not extend the lifetime of any borrowed Core value.
The Lean model checks successful and failed guards and the continuation
on the original object. Reusing pre-guard state must fail two theorems.

The [fixture](live_products.rs) and [replay](live_products.mjs) exercise
both widths, aliasing, changing nested receivers, field order, exceptional
prefixes, fresh result identity, arithmetic overflow, forged projections,
lifetime evidence and strict declaration compatibility. A late invalid
number is rejected even when the original emitter returns it. The Lean
model relates a field path to repeated stateful reads and the point where
a throw stops execution. Source parsing, layout recovery and printing
remain separate obligations.

## Standalone string arguments

With `owned_collections`, the unhosted standalone package can accept
a shared string slice for `str::is_empty` or `String::from`, and a String
moved directly into the result. All selected roots must have one of these
bodies. Each loan uses the pinned Charon schedule for its receiver, pointer
metadata or Copy witness, call and unwind. The owned move must precede the
standard conditional drop of the vacated slot. Arbitrary destructors,
borrowed results and mixed modules remain outside this path.

The opt-in boundary checks a primitive string with `isWellFormed()` before
the call. It preserves the production TypeError and any exception from that
method. The [fixture](string_arguments.rs) and [comparison](string_arguments.mjs)
also check the borrowed-only extraction without an alloc::String declaration,
native Unicode and empty values, invalid UTF-16, strict TypeScript, repeated
module bytes and the original profile refusals. The CoreOwnedText model tracks
content and cleanup of the moved slot. It assumes a valid source witness and
does not establish correct lowering, allocation behavior or JavaScript output.

## Live scalar field updates

The unhosted standalone command accepts straight-line writes to a nominal
record with u32 and bool fields and at most one additional u32 or bool
parameter. It checks the receiver, Copy witnesses, local lifetimes, field
types and order. Supported expressions include boolean negation, checked
addition and the inherent u32 wrapping_add method. The method must satisfy
the shared integer method witness and its cleanup must discard only the
remaining input slots in reverse order before resuming unwind. Returning
a scalar requires a fresh field load after a write. The guarded load belongs
to exactly one instruction in a public update. It cannot recast a value
from the opaque observation interface.

The reference mutates the caller's object even for a record taken by value.
This is a JavaScript compatibility decision. The [comparison](word_fields.mjs)
checks the mutation separately from the [native Rust results](word_fields.rs).
Changing getters and setters, failure prefixes and a setter followed by
overflow are observable. An invalid late u32 observation receives a stricter
refusal. The LiveWordFields Lean model assumes the source schedule and
checks the order of state and errors. It does not certify the LLBC loader
or generated JavaScript.

The [mixed-field replay](scalar_fields.mjs) compares both packaged
commands with the same legacy and [native](scalar_fields.rs) inputs. A
setter may commit a different boolean, or commit and then throw. Both
effects are observable. A getter that changes from a valid boolean to a
number after the entry guard receives a stricter TypeError in the shared
package. The [state model](../../proof/LiveScalarFields.lean) covers
negation, wrapping at the upper bound and abrupt completion. The replay
checks that stale reads and incorrect arithmetic fail in the intended
theorems. Source witness validation and Oxc output are tested separately.

### Copying one field from a shared record

A second record parameter is permitted for a single scalar copy from
a shared reference into a mutable reference of the same nominal type.
The source checker requires distinct late-bound regions, exact body
scopes and a matching Copy witness. The Core validator permits one
checked load from the second argument, one store of that result to the
first and a unit return. Both arguments have the same public guard.

The [comparison](scalar_fields.mjs) runs alias cases only at the JavaScript
boundary. It checks both argument guards even for the same object, a fresh
source getter and the target setter, including exceptions before and
after the write. A malformed late getter stops before the write in the
shared implementation. The original emitter can copy the invalid value.
The Lean model quantifies over independent identities and includes their
equal case. It assumes both entry checks have succeeded.

## Behavioral and source differences

[Native tests](native.mjs) run the unmodified historical tests against
both sides. The historical scanner and generic helper spelling assertions
still fail on shared output. Private-name probes for three numeric enum
dispatchers, the TryFrom dispatcher and Todo’s `select_filters` also
differ. The report records these seven differences separately from
runtime behavior. In 87 paired requests, shared output embeds arithmetic
that previously used a runtime import.

The package checks all nine scanner profiles against reference getter
traces. The loop corpus compares 400 observations from identical LLBC
against native Rust. Keep the source checks, signed-zero and mutation
cases, browser tests and byte certificates alongside the emission counts.
The comparison stages its own artifacts and publishes nothing.

## Live word vector arguments

The standalone and reviewed commands with `owned_collections` support
checked operations on one public `Vec<u32>` receiver. An owned receiver
or `&Vec<u32>` can yield a word at a literal index below `u32::MAX` or a
`u32` argument cast to `usize`. The latter can range through `u32::MAX`.
A push returns the original owned vector or unit for a mutable loan.
A direct move returns the same array after validation. Both an owned
receiver and a mutable reborrow can remove one word at a literal index
below `u32::MAX`.
These indexed operations require the checked source shapes described
below. The [shared vector tests](../verify_shared_vectors.py) also cover
typed slice reads, lengths and checked accumulations. The compiler
validates the original receiver, index conversions, loop and iterator
evidence before constructing the corresponding Core operations.

The [source check](../../emitter/src/scalar_core/vectors/word_arguments.rs)
uses the pinned Index, SliceIndex, Vec::push, Copy, allocator and drop
witnesses. The temporary slots, borrow, return move and cleanup order
are checked independently. Only the generated release of this vector
with trivial elements can disappear from a failed path.

Each invocation binds its own receiver in the Oxc wrapper. A closed
[Core entry](../../crates/core-ir/src/word_vectors.rs) can ask for a fresh
length and then read an element only on the in-bounds edge, or invoke
the receiver's push method once. There is no length check between the
guard and push. An owned return keeps the array's identity. The borrowed
return discards the method result. If the method throws after storing,
the store persists. Invalid late words, coercive lengths and lengths
outside the checked pointer and JavaScript safe integer ranges can fail
more strictly than in the reference.

The [removal replay](word_removal.mjs) checks the original receiver,
a fresh length before removal and one call to `splice(index, 1)`. The
first element of the returned object is read after the call. A throwing
method or getter leaves previous stores visible. Both the direct move
and removal require the original release or reborrow sequence, including
the unwind path. Neither operation depends on a Copy witness for an
unrelated function. A custom method returning an invalid element can
fail more strictly than in the reference after its effects have occurred.

The [indexed replay](vector_index.mjs) independently checks the widening
cast and the exact source of the receiver, index and returned word. The
kernel observes one length for the actual read after validation. A proxy
can report zero during validation and then 2³² for that observation. On
a 64-bit target, index `u32::MAX` then selects property `4294967295`.
On wasm32 this length exceeds `usize` and the checked boundary rejects it
before reading any property. The reference JavaScript allows this
out-of-domain observation even for wasm32. The model checks preservation
of the full argument on both targets and the state at a failed read.

The [replay](word_vectors.mjs) runs both pointer widths, compares with
independent old and native results and injects failures throughout proxy
histories. It also checks reentrant push, strict declarations, unchanged
explicit refusals and malformed source inputs without output files.
[Lean](../../proof/LiveWordVectors.lean) models checked reads and state
after a push or an exception. Reusing pre-push state must fail both
success lemmas. These results leave source decoding, host behavior and
printing as separate verification obligations.

## Live scalar Result arguments

With `owned_collections`, the standalone command can match a single
`Result<T, E>` argument. Both payloads and the return must be `bool` or
`u32`. Each selected function must be a direct two-arm match with closed
scalar branches. [LLBC lowering](../../emitter/src/compilation/payloads/result_inputs.rs)
requires the standard Result definition and marks each source projection.
[Core](../../crates/core-ir/src/result_inputs.rs) validates the owned
match, replaces the tag and marked projections with ordered observations
and validates the resulting kernel again. Ordinary raw Result exports
remain forbidden.

The [Oxc wrapper](../../crates/backend-js/src/payloads/result_inputs.rs)
checks the original object, rechecks the tag when dispatching and reads
the selected field only for an actual projection. Ignoring a payload
skips the projection, including any exception it would have raised.
Getters can change between validation and dispatch. Invalid values
returned by late getters may fail more strictly than in the reference.

The [two-width replay](result_inputs.mjs) covers stable native results,
changes of tag, exceptions at individual reads, strict declarations,
repeat builds and malformed inputs with neither file written. The
[Lean model](../../proof/LiveResultInputs.lean) checks the observation
order, exception prefixes and agreement on stable inputs. The stale-state
mutation must be rejected at the ignored-error claim. These checks leave
the connection to source decoding and the generated JavaScript open.

### Returning text content

With `owned_collections`, the unhosted and reviewed CLI packages accept
unary shared text roots that return the input view, return its trim, or
return an owned literal replacement. The [LLBC check](../../emitter/src/compilation/string_arguments/returns.rs)
requires the same late binder on borrowed inputs and outputs, the exact
receiver and metadata projections, and the original releases. Move-only
replacement checks both promoted strings, their UTF-8 byte lengths, the
Pattern implementation and the instantiated call. It cannot authorize
a copied loan in the general pattern planner.

Two additional schedules feed the trimmed slice directly into
`String::from` or reborrow it for `str::is_empty`. The recognizer checks
each receiver, the reborrow metadata, independent unwind blocks and both
method identities. The [trim model](../../proof/CoreStrTrim.lean)
establishes the copy and emptiness observations for a supplied whitespace
predicate. The replay checks Unicode whitespace, U+FEFF, malformed UTF-16
and a false claim that tests the untrimmed input. The model assumes the
predicate and the link from the extracted calls to Core.

The public JavaScript result is immutable string content. No reference,
raw borrowed return, arbitrary string chain or general lifetime proof is
exposed. The [Lean model](../../proof/CoreOwnedText.lean) checks the
content, length and operand order given the text operations. The
[replay](returned_views.mjs) separately compares the actual two-width
extractions, native results, JavaScript and strict TypeScript surfaces,
and checks changed LLBC and a swapped-operand proof mutation.

### Forwarding a shared string

An exported function can reborrow its single string argument for a private
predicate in the same crate. The [resolver](../../emitter/src/compilation/string_arguments.rs)
checks the private declaration, signature, slice metadata, call and unwind
cleanup. Each distinct private function gets one slot after all public roots.
The predicate must reduce to a supported leaf. Recursive calls, another
forwarding layer and exporting a private slot are refused.

The [model](../../proof/CoreStrTrim.lean) proves the offset calculation
and outcome for a resolved slot. It assumes the predicate was correctly
identified. The [replay](returned_views.mjs) separately checks the public
surface, repeated use, distinct predicates, malformed calls and a false
slot claim on both extraction widths.

### Choosing between shared slices

[Conditional returns](../../emitter/src/compilation/string_arguments/choice.rs)
require one Boolean flag, two shared slices and a common return lifetime.
Both arguments are validated at the public boundary even when the result
only depends on one. The LLBC check validates each copy, the discriminator
and both exits. The Core branch passes one entire slice to a common block
which returns its string content.

The [Lean model](../../proof/CoreOwnedText.lean) checks the selected
content and length. A [two-width replay](string_choice.mjs) compares
native Rust, the frozen reference and packaged outputs for all three
flag positions, reversed inputs and repeated use of one input. It also
checks invalid values, malformed LLBC and an inverted branch in the model.
Lifetime checking and the link to the JavaScript output remain separate.

### Signed and floating fields of live products

In the live product route a read-only or by-value record may contain
i32 and f64 fields. The [LLBC checker](../../emitter/src/compilation/payloads/flow.rs)
checks each field, Copy witness, move and cast before using the existing
Core numeric operations. The [Oxc boundary](../../crates/backend-js/src/payloads/live.rs)
preserves the original four i32 guard reads and the separate use in the
body. It checks signed bounds and excludes negative zero for i32. A valid
f64 may be negative zero, infinite or NaN. A late getter that supplies
negative zero for i32 still fails the body check even when the original
emitter returns that invalid value.

The [replay](numeric_products.mjs) compares native Rust and the frozen
emitter, including changing values and a throw at each observable step.
The [Lean model](../../proof/LlbcLivePayloads.lean) checks fresh reads
and exception order given the guard predicates. It leaves extraction,
the predicates, JavaScript and IEEE arithmetic correspondence open.

[Record operators](product_operators.mjs) also exercise signed integer literals
on either side of a checked operation and Boolean negation after a live
read. The product path checks the signed width, range and canonical decimal
form. It admits logical negation only for a Boolean. Native checked
arithmetic distinguishes expected overflow from a failed test process.
Both converted outputs must panic on overflow and preserve the identity
of an exception thrown by the receiver. A late getter that changes from
a Boolean to numeric zero triggers a type error in the shared path. The
reference applies JavaScript negation to that invalid input.

[The operator model](../../proof/ProductOperators.lean) checks the signed
bounds for two literal factors and the result of negating a typed
observation, including propagation of a read error. It assumes exact
integer multiplication and the typed observation.

### Live numeric updates

The opt-in standalone `owned_collections` route accepts simple updates
on a live writable record with signed or floating fields. The
[LLBC decoder](../../emitter/src/llbc_unit/external/word_fields.rs)
binds each numeric load and store to its own instruction on the same
receiver. Assignments preserve the original object. Floating addition
uses a fresh load, and a returned field is read again after the setter.
A getter can therefore change the result or throw after a committed
write. Invalid late values such as null fail the use-site check even if
the reference returns them.

[Replay](numeric_fields.mjs) compares the native values, proxy history,
exceptions and surviving state. The [Lean model](../../proof/LiveScalarFields.lean)
takes the load, numeric transformation and store as parameters. It checks
the post-store read and both failure paths, including a setter that changes
the stored value. The model assumes the effect schedule and does not prove
the LLBC decoder, floating arithmetic or the JavaScript representation.

### Transfer between two writable records

The opt-in live field path supports a checked u32 copy into the first
argument followed by a literal replacement of the source field on the
second. Both arguments must have the same nominal type and the exact
mutable regions and body places. Core checks the two positions, the load
result, the literal and the order of the stores. Both JavaScript arguments
are validated and stay live even if the caller supplies one object twice.
A throwing second setter leaves the effects of the first setter intact.

[These tests](paired_fields.mjs) compare native Rust on distinct inputs,
then exercise both distinct and aliased JavaScript objects, changing
getters and every exception prefix. An invalid value at the body load
causes a range error before either store. The reference can propagate
such a value. The [model](../../proof/LiveScalarFields.lean) checks the
ordered observations assuming typed effects. Aliasing here concerns
JavaScript callers only.

### Nested word stores

A straight-line assignment can copy a u32 argument into a nested field
on a mutable product. The [source checker](../../emitter/src/llbc_unit/external/nested_store.rs)
checks the region, scalar copy, move, complete nominal field path and
storage lifetimes. Each existing Core record capture observes the live
child once, in order, after both argument checks. Only the last child
receives the write. The shape requires the incoming word and returns unit.

The [Lean model](../../proof/LiveScalarFields.lean) proves by induction
that a sequence of captures either stops at the first failed projection
or applies the store to the resolved target. This assumes typed field
effects. The [replay](nested_fields.mjs) tests one and two captures with
changing child identities, including a setter throwing after its own write.

### Replacing a String field

On the opt-in live boundary, a mutable product can receive a borrowed
string through a direct assignment of `String::from`. The
[checker](../../emitter/src/scalar_core/owned_text/projected_mut/edits/replacement.rs)
shares the existing indexed editor's standard destructor, repeated
assignment on unwind and cleanup validation. The source call, field,
Copy, scopes and argument identities must agree. The external Core
root performs one conversion and exactly one write after the record
and text checks. The prior string is never read again for cleanup.

[The replay](text_replacement.mjs) checks Unicode, invalid UTF-16,
storage and cleanup mutations and throwing setters. The
[model](../../proof/LiveScalarFields.lean) assumes content-only strings
and unobservable standard String destruction. It checks guard and store
failures under those assumptions.

### Signed Result arms

The opt-in scalar Result receiver supports i32 values on either arm,
as the return type, and in trailing scalar arguments. The LLBC checker
uses the same signed literal decoder and Copy evidence as the scalar
path. A guarded signed arm performs four observations before the
independent tag check. A used payload gets a fresh read. A wildcard arm
does not. In particular a final invalid signed negative zero is rejected
even if the original emitter returns it.

[Signed Result tests](signed_results.mjs) cover changed tags, thrown
accesses, ignored arms, minimum i32, output declarations, forged Copy
and noncanonical literals. The [Lean model](../../proof/LiveResultInputs.lean)
assumes typed observations and checks their ordering and termination on
failure. The ordinary raw Result export policy is unchanged.

### Live scalar vectors

The [element type](../../crates/core-ir/src/word_vectors.rs) determines
the public list guard, checked read or removal result, push argument
and host signature for a live vector. The index remains a u32 widened
to the target usize, including for Boolean vectors. The
[LLBC check](../../emitter/src/scalar_core/vectors/word_arguments.rs)
requires a distinct primitive Copy implementation for each role. Both
kinds can coexist within one [Oxc module](../../crates/backend-js/src/word_vectors.rs).
Each invocation captures its own receiver. A late invalid element can
be rejected more strictly than in the reference.

The [mixed replay](bool_vectors.mjs) checks changed reads, reentry,
exception prefixes and strict TypeScript alongside native Rust. The
[model](../../proof/LiveWordVectors.lean) generalizes the push lemmas
over the element type and checks that false is preserved, numbers are
rejected and failed observations retain effects. It assumes the host
operations and leaves source and JavaScript correspondence open.

### Historical scanner control

The retirement gate [replays the original scanner validator](historical_scanner.sh)
from the same pinned Git tree used to build the archive reference.
It builds the pinned scanner with the pinned emitter, compares a freshly
generated certificate with the frozen one, kernel-checks it, and repeats the
historical mutations and forgery with the current process-failure
classifier. This private replay checks the archived scanner against a fixed
preamble that names `scalar-add.mjs`. It does not read the imported helper
bytes. The current [JsCore scanner certificate](../../proof/generated/ScannerArtifact.lean)
checks the self-contained compact LLBC scanner in `dist/scanner.mjs`.
The compact package certificates independently check their exact bytes.

### Records with scalar Option fields

Only the standalone and reviewed unhosted owned profiles may return
a record with u32 or Boolean Option fields from closed roots. The [CLI
gate](../../emitter/src/shared_cli.rs) rechecks raw Copy witnesses, then
uses the existing record and Option converters. No new input codec or
host import is authorized. [Two target widths](option_fields.mjs) check
fresh records and wrappers, null, false and zero, invalid arguments,
strict declarations and malformed LLBC refusals. The [model](../../proof/OptionalRecordBoundary.lean)
assumes a fresh allocation counter and checks preservation and freshness
in that model.

### Conditional String transfer

The [text input adapter](../../emitter/src/compilation/string_arguments/optional.rs)
accepts a checked String and a Boolean in either order. The selected
branch can move the owner into a fresh standard Option. The empty branch
retains it until its conditional release. The raw LLBC check covers
both normal and unwind paths, the moved temporary, the destructor and
the cleanup termination target. The public result distinguishes an
empty string inside a fresh object from null.

[Two target-width tests](optional_text.mjs) compare native outputs,
strict TypeScript, validation order, repeated calls, malformed UTF-16
and forged sources. The [model](../../proof/LlbcClosedTextCall.lean)
counts remaining owners assuming ordinary String cleanup. It does not
establish the LLBC decoder or JavaScript implementation.

### Scalar Option to Result

For the opt-in owned package, [the adapter](../../emitter/src/compilation/payloads/option_results.rs)
requires a direct, closed scalar Option consumer returning a u32 or
Boolean Result. The same Option guards run before scalar arguments.
A binding reads the current value. A wildcard returning a literal
Result skips that read. Both paths use the private two-slot packer.
Explicit raw Result exports and unchecked host imports remain refused.

The [differential checks](option_results.mjs) cover both target widths,
reentry, late malformed values, exception prefixes, both optional
branches and altered source metadata. The [model](../../proof/LiveResultInputs.lean)
checks the fresh observation and exception when the binding is selected.
It assumes the typed read and supplies no frontend or Oxc theorem.

### A live Result match returning another Result

The [two-width fixture](returned_results.mjs) checks three ordinary
matches, including a wildcard with a trailing argument. The opt-in
package still observes the input tag separately after validation. A
selected field is read at the original projection. If it changes to an
invalid value the checked receiver rejects it, including a late negative
word that the original code passes through.

For Boolean and u32 return arms, the [Core packer](../../crates/core-ir/src/result_packing.rs)
matches the private result once and builds exactly one present slot.
Only its wrapper is exported. The existing object codec returns a fresh
one-key object. Ordinary raw Result export remains refused. The
[Lean model](../../proof/LiveResultInputs.lean) checks the state and
exception behavior of packing and the two reversed arms. It assumes a
checked match and does not prove LLBC translation or Oxc output.

### A live Result with a record payload

[This comparison](result_records.mjs) uses flat public records with
bool, u32 and i32 fields. The guard reads the original payload path for each
structural and field check. A selected record arm must start by binding
its payload and immediately reading one primitive field. These adjacent
operations become a single scoped host call. That call reads the payload
once and then reads its field. The scalar kernel is revalidated without
the record binding. A second use cannot refer to a stale object.

A signed field has four guard reads before dispatch. Each captured value
must be a signed 32-bit integer and cannot be negative zero. A getter
that supplies an invalid value for just one read can fail earlier than
the legacy partial range tests. The signed fixture records these stricter
refusals separately from valid histories and injected exceptions.

The [model](../../proof/LiveResultInputs.lean) relates the fused operation
to sequencing the binding and projection, including a failing binding.
It assumes the chosen projection and host implementation. The differential
tests cover live getters, exceptions, wrong arms and declaration parity.

### Floating-point Result inputs

[The numeric replay](float_results.mjs) checks a top-level f64 in either
Result arm with a fallback argument. Guard the selected input field once,
then check the fallback before dispatching on a fresh tag. A wildcard
does not reread the payload. A selected field is read again and must
still be a number. The legacy emitter can pass an invalid late value
through. The tests record that stricter refusal separately.

Core and the [model](../../proof/LiveResultInputs.lean) preserve the bits
of the chosen value. JavaScript comparisons use number identity, including
the sign of zero and NaN classification. They make no NaN payload promise.
The result packing and record layout checks still apply to this profile.

### Ignored text in an incoming Result

[This receiver](result_text_input.mjs) takes a standard Result with one
String and one u32 payload, in either order. The text arm must ignore
the allocation. Only u32 constants and copies may reach the result.
The original object is validated before reading the tag again. A selected
integer field is read from the live object. A malformed late integer is
rejected even if it previously passed the guard.

The extraction supplies the generic Result destructor, its type arguments
and closing conditional release. It need not supply separate String drop
glue. The checker joins the standard nominal types and destructor metadata,
then checks the receiver, storage end and unwind-to-resume path. The
[Lean model](../../proof/LiveResultInputs.lean) shows when the release
can be omitted under an explicit silence assumption. Moving the String,
a different cleanup, or a user-defined destructor is outside this rule.

### Unit results and trailing scalar arguments

The [live Result boundary](../../crates/core-ir/src/result_inputs.rs)
accepts a receiver followed by Boolean or u32 arguments. The checked
match must forward the original arguments on both edges in order.
[Oxc](../../crates/backend-js/src/payloads/result_inputs.rs) checks
the receiver and then the other arguments before rechecking the tag.
An ignored unit pattern has no body read.

A selected unit arm has one own property whose value is `undefined`.
The diagnostic JSON observer uses `null` under that same key because
JSON has no undefined value. The plain output ABI can encode a unit
error. The owned scalar policy admits a unit success and rejects a
unit error. The [two-width comparison](unit_results.mjs) extracts these
policies separately. The reference can reject a module because of
an unselected sibling, so agreement for selected roots does not establish
agreement on every mixed module.

The [Lean model](../../proof/LiveResultInputs.lean) checks slot presence,
guard order and argument forwarding. A changed success slot must break
the presence theorem. Interpreter and JavaScript controls separately
check same-typed argument swaps, field observations, exceptions, native
results and declarations.

### Optional records in the standalone and reviewed commands

An explicit unhosted `owned_collections` request can expose a flat nominal
record with u32 and bool fields as `null | { value: Record }`. LLBC checks
the original Option and source identities and the primitive Copy evidence.
The [Core checker](../../crates/core-ir/src/record_options.rs) admits two
schedules. A consuming match returns one projected field or a constant.
A constructor takes only scalar inputs and builds private records before
the wrapper allocates a new public object. This route requires the
owned collection profile and the separate optional-record checks.

The [comparison](record_options/check.mjs) checks the full validation
order including own-property probes. A getter can change the row before
the final binding. Only the requested field is read from that binding.
A late value of the wrong type is rejected even if the reference returns
it. The [Lean model](../../proof/OptionalRecordBoundary.lean) covers the
state after validation, projection failures, a typed final check and
freshness of the two allocations. The exact LLBC extraction, schema
predicate and emitted Oxc bytes remain outside this model.

### Vector rows in the standalone and reviewed commands

For flat, public, destructor-free records of u32 and bool fields the
[vector boundary](../../crates/core-ir/src/word_vectors.rs) admits two
additional operations. An owned vector may be indexed by a literal
followed by one field projection. A borrowed mutable vector can append
a new record initialized from one scalar argument and typed literals.
These require the explicit unhosted owned collection policy. LLBC
checks the exact receiver, nominal layout, Copy, Index or push evidence,
live ranges and cleanup paths. The checked scalar kernel orders the
full-width bounds check and the scoped host operations. The JavaScript
host reads the selected row once or passes a new object to the caller's
push method. A late malformed field can be rejected more strictly than
in the reference.

The [comparison](record_vectors/check.mjs) checks proxy histories,
including failure after an append takes effect. The [Lean model](../../proof/LiveRecordVectors.lean)
covers read order, failure state and construction from typed fields.
The LLBC matcher, Oxc printing and JavaScript host bridge are tested
separately and remain outside the model.

A mutable vector of records can also return a row by literal-index
removal. The [checks](row_removal.mjs) cover the exact mutable reborrow,
instantiation, index, unwind path and public field layout. The scalar
kernel checks the current length before a unit-valued host effect. The
host captures the result of `splice(index, 1)[0]` in an invocation-local
slot and returns that same object without reading any fields again.
The caller can observe both the mutation and a later exception.
The model assumes the host splice action and checks the resulting
identity and state on success, a bounds failure or a host exception.

For [one borrowed vector field](vector_field.mjs) the enclosing public
record must have one named field of type `Vec<u32>` or `Vec<bool>`.
The checker requires the exact shared field borrow, a constant index,
the corresponding Index and Copy witnesses and the unwind sequence.
The body observes the field after the input guard. Only that second
array is used for the bounds check and read. The model assumes the
post-guard state, with the read order and getter failures also tested
against the original JavaScript. This grants no mutable record access.

A [match on an optional primitive vector](optional_vector.mjs) can return
a literal u32 or Boolean for None and one copied element for Some. The
closed Core boundary requires the literal type to match the element and
admits only constant reads. Validation
of the present wrapper and the move of its vector each observe the payload
once. The resulting array supplies both length and data. LLBC must witness
the two discriminants, the move and the exact normal and unwind releases.
The null arm cannot issue a vector operation. The model covers this
choice and delegates the present path to the checked indexing rule.
The [Boolean fixture](optional_bool_vector.rs) checks both defaults,
including a present false that must survive a true default. Its Lean
mutation substitutes the default for that observed false.

### Nested vector indexing

For a two-level owned vector of u32 or bool, the standalone and reviewed
commands accept two consecutive literal indices under the same opt-in
collection policy. Charon must supply both standard Index witnesses,
the exact shared reborrow, a primitive Copy, and matching outer cleanup
on success and both unwind paths. The scalar Core kernel reads the
outer length after validation. Only a successful bounds check authorizes
capturing one inner receiver and reading its length. The second check
then guards the scalar read on that same receiver. The capture is local
to each invocation, so a getter can call back into the same function.

The [model](../../proof/NestedVectorRead.lean) relates this effect order
to two checked indices. The [comparison](nested_vectors/check.mjs) covers
shrinking lengths, reentry, throwing getters, malformed witnesses and
the stricter check on untyped late elements. General nested vector
storage, mutation and dynamic indices are outside this rule.

## Signed and floating-point vector elements

The [numeric replay](numeric_vectors.mjs) exercises six operations on
each of `Vec<i32>` and `Vec<f64>` at both pointer widths. It covers
constant and argument indexing, borrowed push, removal at zero, owned
push and transfer. The element determines the payload check. Indices
are still u32 widened to usize before comparison. Source checks require
the corresponding standard method, Copy implementation, receiver loan
and cleanup. This extension applies to stand-alone scalar vectors in the
opt-in owned collections profile. Row and nested types keep their
previous restrictions.

Signed inputs use canonical in-range integers and reject negative zero.
Floating inputs allow signed zero, NaN and infinities. The [Lean
model](../../proof/LiveWordVectors.lean) assumes classification of the
JavaScript number and preservation of a modeled bit pattern. It proves
properties of that model and retention of effects after a failed read.
This does not prove that JavaScript preserves arbitrary NaN payloads.
If a proxy supplies an invalid value after initial validation, the
shared removal can throw where the original returns that invalid value.
Both keep the splice. The comparison retains this difference explicitly.

## Ordered pushes through one borrowed vector

The [source programs](ordered_pushes.rs) exercise a straight-line sequence
of two or more pushes onto a single mutable scalar vector parameter. Every
other parameter must be a scalar of the element type and be used at least
once. Each push may select any of those values, including one already
pushed. The source checker authenticates the per-call receiver, Copy
implementation, concrete method and regions, Unit result and release
sequence on return and unwind. Calls through a row adapter, owned returns
and later removals remain outside this rule.

The Core function validates scalar arguments before entering its effect
sequence. Each invocation looks up the push method again on the original
receiver. A throw leaves any completed writes visible, including writes
from the throwing method. The [comparison](ordered_pushes.mjs) interrupts
each observation of both a direct and a reentrant call. It also checks
malformed source evidence, strict TypeScript and both target widths.

The [model](../../proof/LiveWordVectors.lean) assumes the checked slot
map and the semantics of one effect. It proves ordered composition and
failure with the state returned by the interrupted operation. The LLBC
recognizer and native JavaScript effects remain outside the proof.

## Checked vector index offsets

The unhosted owned-collections package accepts a shared scalar vector
and a u32 argument with a checked constant addition or subtraction
before the cast to usize. It checks the receiver and argument first.
Arithmetic failure precedes the live Index length read. Successful
results widen before the length comparison. Index failure releases the
arithmetic temporary before both arguments.

The [offset replay](vector_offsets.mjs) checks the host and wasm32
extractions against the original emitter, including typed declarations,
changing lengths, injected getter failures, and the largest u32 index.
A proxy reporting a length of 2^32 exceeds the wasm32 usize contract.
The shared wasm32 path rejects it even when the reference reads the
element. The [model](../../proof/LiveWordVectors.lean) establishes the
failure point and success ordering given the index operands and host
operations. It assumes their extraction and native implementation.

## Removal after a sequence of pushes

The reviewed package accepts one mutable scalar vector, a sequence of
pushes from copied arguments and a final removal at a literal index.
Each call must release its own borrow. The final call must use the
correct element type and standard allocator, and the removed element
must flow to the return slot. The index is below u32::MAX, as in the
single-removal path.

The [replay](push_remove.mjs) checks the element and caller-visible
array after pushes, re-entry, a shorter reported length, throwing
lookups and a throw after the splice. The bounds check observes the
length after the last successful push. It cannot assume a minimum
length from the number of pushes because a host method can re-enter.
The [model](../../proof/LiveWordVectors.lean) proves the composition
from the individual operations. It assumes the LLBC reconstruction,
JavaScript host behavior and scalar representations.

## Checked arithmetic over two reads

For a shared vector of u32 values, each of two indexed reads gets
its own length and element observations. The left scalar survives the
second call. Only success on both paths reaches the checked addition,
subtraction or multiplication. Even two equal literal indices can observe different
elements. The checked arithmetic temporary is live on both unwind edges.

The [paired read replay](paired_reads.mjs) checks native values, exact
observation order, throwing getters and malformed inputs. It shares
the [package and type checks](indexed_checks.mjs) with offset reads.
The [Lean model](../../proof/LiveWordVectors.lean) composes the two
read results with a supplied arithmetic operation. The product lemmas
check the state after both reads and the 32-bit limit, including the
last valid product and the first overflow. They assume source recognition,
implementation of each operation and printing.

[Signed and floating-point reads](numeric_pairs.mjs) use the same
live observation order with typed arithmetic. For i32, overflow traps
after both reads. For f64, the extracted body moves both captured values
directly into the operation that writes the result. No integer
temporary is live on these two unwind paths. Dynamic indices remain
u32 on both paths. The native replay includes negative zero, infinities,
NaNs and the signed limits. A getter that changes a validated element
to null is rejected more strictly than by the original emitter.

The polymorphic pair model preserves both failure prefixes and the
order of operands. Its signed theorem places the range check after
the reads. Its floating operation is a parameter over bit patterns and
does not establish IEEE arithmetic in the JavaScript engine.

[Argument-indexed reads](paired_arguments.mjs) cover a literal on either
side of a dynamic index, the same argument twice and two arguments in
reverse order. Every dynamic use copies a declared u32 argument and
widens it to usize. The checked layout requires every argument to be
used. The second argument value, when needed, crosses the first bounds
check. The body then reads the first element before checking the second
length. Both paths share the same unwind obligations for the arithmetic
temporary and incoming arguments.

The tests compare getter order, exact exception identity, underflow and
overflow, changed lengths and the maximum dynamic index. A proxy exposing
a length of 2^32 after validation fits the host profile. The wasm32
profile refuses that out-of-range length even when the reference accepts
it. The Lean model checks argument lookup and composition after both reads.
It assumes correct source recognition and width conversion.

### Conditional text results

[The text Result comparison](string_results.mjs) checks the exact shared
borrow, Boolean copy and branch, standard conversion, unsigned error
literal, transfer into the success variant and both unwind tails.
The private Result feeds the checked two-slot packer. Only the ordinary
one-key object crosses the public boundary. This producer requires the
opt-in extended collection policy. It accepts one `&str`, one `bool` and
an optional `u32` in source order. The error arm must use the supplied
`u32` when present, or an unsigned literal otherwise. Either branch may
succeed. Both arms, the copy witnesses and the cleanup order are checked
before lowering. Other payloads, conversions and drop patterns need
separate validation.

[Parameter and branch checks](text_result_flow.mjs) exercise all six
three-argument orders and both two-argument orders. All arguments are
guarded in declaration order, even on the error path. The tests compare
the first failure for simultaneous invalid inputs and observe a supplied
`-0` with `Object.is`. The Lean model checks the first failing guard,
selection after branch inversion and retention of the error code. Its
negative control changes the code in the inverted case.

Fresh host and wasm32 extractions cover both error endpoints, mixed
scalar exports, ordered selections, repeated bytes, native Unicode and
NUL values, throwing input guards, malformed LLBC and strict TypeScript.
The scoped Lean model checks guard failure, selected conversion and
error packing. Its mutation charges an extra copy to the error path.
It assumes the input and conversion steps and does not certify the
JavaScript printer or the translation from LLBC.

### Text constructors and ownership

[The cross-product fixture](text_packing.rs) adds the owned String
success of a Result with literal u32 error, and conversion of a borrowed
str into the present arm of an Option. These share the exact moves and
conditional cleanup of the owned Option path, or the Copy witness and
conversion of the borrowed Result path. Each nominal has its own tags.
Only the selected conversion runs, even when the text is empty.
The public Result still requires a checked packer.

[The checks](text_packing.mjs) cover both branch and parameter orders,
both widths, mixed exports, native Rust, fresh object identity, Unicode,
guard exceptions and malformed transfers. The Lean model checks the
branch-specific copy and release counts and rejects a copy in the absent
arm. It assumes the semantics of move, conversion and cleanup.

### Fresh returned string vectors

[The fixture](fresh_vector.rs) accepts a borrowed string, constructs an empty
vector, reserves a two-phase mutable loan, converts the string, pushes once
and moves the receiver to its caller. The LLBC matcher checks the standard
declarations, allocator, types, Copy witness, loans, moves and nested
cleanup. [Two more producers](owned_text_vector.rs) return a fresh empty
vector or move an owned string into a single push. The first requires
a direct Vec::new into the return place. The second checks conditional
releases of the argument, temporary and receiver on their distinct
success and unwind paths. For [borrowed string sequences](text_sequence.rs) the matcher also accepts
straight-line repetitions of the same conversion and push. Each copy must
come directly from a checked shared str formal. Reuse and reordering follow
the original LLBC places. Statement and local counts alone never authorize
a call. The same receiver must reach the result and its cleanup must match
on every failure path. Branches, intermediate vector reads and internal
callers remain outside this fast path.

[A direct tail return](text_forward.rs) can substitute a private producer
directly or through one private wrapper. Each call must pass the nominal
identity, shared reborrow (data and length), argument transfer and cleanup
checks. Each wrapper can only return the value or resume the same error. Substitution leaves a
single public input guard and no internal Core call. Recursion, opaque
targets, public targets and further forwarding are refused. The Lean
identity assumes a checked, effect-free reborrow and immediate return.

Core uses its ordinary value operations for an empty vector, owned text
and append. The Oxc lowering recognizes just that straight-line data flow
on an unhosted checked text export with no internal caller. It guards the
argument before looking up the receiver's ordinary push method and returns
that same array. A second output conversion would lose observable identity.
[Sequence checks](text_sequence.mjs) replace the method after the first
push and inject a throw at each lookup and call. The backend re-reads the
method each time, preserving writes and exception identity. The Lean
model checks ordinary append order and failure after any prefix.
An empty result allocates a distinct array on every call and never reads
the push property.
[The comparison](fresh_vector.mjs) covers native values, mixed selections,
two target widths, strict types, invalid inputs, fresh returns, replaced
methods, reentry and writes before exceptions. [The step model](../../proof/FreshTextVector.lean)
covers distinct allocations, a direct move, the checked guard, lookup,
ignored method result and retained state. The negative checks discard a
receiver mutation or reuse a modeled allocation identity.
It assumes the host steps and does not prove the LLBC matcher or printer.

### Moved text vector results

[This separate producer](text_vector_move.rs) moves the only owned
Vec<String> formal directly into its return slot. The LLBC admission
checks both slots, the exact move and the conditional drop and unwind of
the moved-out argument. At a checked text export with no internal caller
the backend and declarations accept only the corresponding one-block
identity. The public function validates the original array in order and
returns that same array, including when a getter changes its length.

[The comparison](text_vector_move.mjs) checks live length and item reads,
aliases, frozen arrays, getter throws, malformed exports and repeated
declarations. The candidate rejects negative, fractional and out-of-width
proxy lengths at the read. The reference may accept these, including a
2^32 length reported on wasm32. These cases are recorded as differences.
The [Lean model](../../proof/TextVectorTransfer.lean) checks erasure of
validation history, preservation of receiver identity and a failure
prefix. It assumes the reader and does not certify the JS array guard.
