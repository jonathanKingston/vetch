# JavaScript translation validation

The build checks certificates connecting the exact generated JavaScript to the
Aeneas model of the Rust source from the same build. The Rust emitter is not
trusted by these checks. They validate each shipped artifact; they are not a
proof of the emitter in general or of an ECMAScript engine.

All four certified counter builds and the scanner are checked by one general
symbolic executor whose soundness is proved once (see [A symbolic executor for
emitted exports](#a-symbolic-executor-for-emitted-exports) below).

## Assumptions shared by every certificate

The target semantics is `proof/JsCore.lean`, an abstract semantics for the
accepted JavaScript subset that is fuzzed against Node (below). It does not
formalize IEEE-754 or prove that a browser implements ECMAScript. Reading a
result as a claim about browser execution assumes:

- Standard JavaScript behaviour for function calls, lexical locals, branches,
  returns, fresh objects, ordinary data properties, and the unmodified built-ins
  the input guards use (`Number.isInteger`, `typeof`, `instanceof Uint8Array`,
  `Array.isArray`, `Object.hasOwn`, the error constructors).
- Rust, Charon and Aeneas faithfully produce the checked source model. The
  validators compare against the model generated in the current build, not a
  handwritten replacement for it. Nothing proves this; it is tested instead:
  `tools/rust_js_differential.mjs` (below) runs random crates natively and as
  emitted JavaScript and compares the results.
- Lean's kernel and the standard axioms reported by `#print axioms` are sound.

The certificates do not cover `host.mjs`, TypeScript declarations, the event
handler, DOM rendering, npm formatting, resource exhaustion in a real browser,
or hostile modification of the page environment. The page-level induction over
click events remains future work.

## Running and testing

Use the pinned toolchain setup in `README.md`, then run:

```sh
bash tools/build.sh /path/to/aeneas-bundle
```

The build compiles the models and validators, generates and kernel-checks every
artifact certificate, and runs the mutation tests below.
`python3 tools/verify.py --aeneas-dir ... --chrome ...` runs this build plus the
existing scalar, native differential, TypeScript, rejection and browser checks.

### Random crates against native Rust

A proof shows that code matches its specification, not that the specification
says what Rust does. Here the specifications are the Lean model of JavaScript
(fuzzed against Node by `tools/js_core_fuzz.mjs`) and the Charon/Aeneas reading
of Rust, which every certificate trusts. `tools/rust_js_differential.mjs` tests
the second end to end. It generates random crates in the subset that
[RUST-SUPPORT.md](rust-support.md) lists (`u8`, `u32`, `i32`, `u64`, `f64` and
`bool`, checked and wrapping arithmetic, `checked_*` with `Option` combinators
and closures, casts, integer `match`, payload enums, records with `&mut self`
methods, `Result` with `?`, `for`/`while` loops with `break`/`continue`, arrays,
generics and closures), compiles each one natively with `rustc` (overflow checks
on) and with Charon and `llbc-emit-js`, calls every export on edge and random
inputs in both, and requires the same value, JavaScript type and panics.

```sh
node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js \
    --scalar dist/scalar.mjs --seed 1 --programs 40
node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js \
    --scalar dist/scalar.mjs --shared-ci
node tools/rust_js_differential.mjs ... --crate my_crate.rs   # one hand-written crate on random inputs
```

A disagreement is shrunk automatically (statements, items and subexpressions
are replaced while the failure persists) and printed as a small crate. A crate
the default emitter refuses also fails the run, because the generator only uses
listed constructs. `--mutants` injects plausible emitter bugs into the emitted
modules and reports how many runs catch each.

Random programs rarely reach an off-by-one guard, so each crate also gets
`--probes` (default 6) exports that apply one operation (arithmetic, a shift,
a `checked_*` or `wrapping_*` method, or a cast) straight to their parameters,
called on every combination of boundary values such as 0, 31, 32, `u32::MAX`,
`i32::MIN`, -1, -0, NaN and the float-to-int saturation edges. With them, all
19 mutants are caught on the 40 default crates; without them, three never were
(negative zero, `i32::MIN / -1` and the checked `i32` add bound).

`verify.py` runs the regression crates in `tools/fixtures/differential/`, 40
default crates and the fixed `--shared-ci` profile. All 12 small `u32`/`bool`
crates must match Rust with the default emitter. For the explicit shared
emitter, [the profile](../tools/rust_js_shared_profile.mjs) pins the required
call counts by seed and the exact refusal for each unsupported seed. A newly
supported seed needs review before moving it into the comparison set.
For exploratory runs, `--shared` reports refusals and requires at least one
successful shared comparison.

Known differences are not generated: `usize` is 32-bit in JavaScript, so
`usize` values stay small.

## Complete scalar units from Aeneas

PR 6 adds a frontend-independent compilation unit and complete Oxc module
construction. The Aeneas extractor emits a typed, indexed functional tree with a
kernel-checked source-equivalence and exact-JSON certificate. The counter unit
is checked, like the other counter builds, by the symbolic executor below. The
compiler interfaces do not assume counter names or parameter positions. See
[shared units and remaining proof obligations](../emitter/SHARED-UNITS.md) for the
precise scope.

## Scanner JavaScript translation validation

The shipped scanner (`dist/scanner.mjs` and the `scalar-add.mjs` it imports) is
checked by the same symbolic executor as the counters; see [The scanner
build](#the-scanner-build) below. The executor reads the labelled `while`
loop, the `switch` with fall-through, `continue` and `break`, the `Uint8Array`
length and indexing and the returned record straight from the parsed bytes.

`proof/JsLoops.lean` and `proof/ScannerJs.lean` (an earlier line-oriented parser
and interpreter with a reference AST for the scanner) no longer check the
shipped scanner. They remain for the opt-in shared scanner check
([shared-scanner-proof.md](shared-scanner-proof.md)), and `ScannerJs.scanBytes`,
the byte-at-a-time state machine, is still the specification both use.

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

`ScannerCheck.Stream` describes a caller driving the module: it calls `scan`
once per chunk and passes the returned `{ phase, headings }` to the next call.
The scanner certificate states `stream_implements_spec` and
`stream_counts_markers` for it (below).

## One JavaScript specification: JsCore

The four counter certificates and the scanner certificate use the same
JavaScript semantics, checked against Node.

It covers the syntax the emitter, the Lean scalar runtime and the input guards
print: imports and exports, function declarations, block-scoped `let` and
`const`, assignment and `+=`/`-=` to locals and object fields, `if`, labelled
`while`, labelled blocks (`l: { ... break l; }`), `switch` with fall-through, `break`, `continue`, `return`, `throw`,
calls, object literals, fixed dense literals, `void 0`,
`Uint8Array` length and indexing, `+`, `-`, `%` (only a non-negative
dividend and a positive divisor; anything else is stuck, since it may be
`-0` or `NaN`),
`&`, `|`, `^` and `>>>` on integers (through ToInt32 / ToUint32, with the
shift count masked to five bits; `>>`, `<<`, `~` and compound assignments
are rejected),
comparisons, strict equality, `!`, `&&`, `||`, `typeof`, `Number.isInteger`,
`Array.isArray`, `Object.hasOwn` with a literal key, `instanceof Uint8Array`
and `new Error(...)`. Unlike the existing validators,
the guards (`$u32`, `$bool`, `$bytes`) and `scalar.mjs` are ordinary code here,
not a byte-checked preamble and modeled helper contracts.

The model is exact where it answers and **stuck** where it does not model
JavaScript. Numbers are integers and `+`/`-` are exact up to `2^53` in
magnitude. Operators never coerce. A missing own property is stuck, except that
reading from `undefined` or `null` and writing to a primitive throw a
`TypeError`, as strict-mode JavaScript does. Locals cannot shadow each other.
`undefined`, `Number`, `Uint8Array` and the error constructors are assumed to be
the unmodified built-ins. `proof/JsCoreParse.lean` is fail-closed: it needs
explicit semicolons, rejects a line break after `return`, `throw`, `break` and
`continue`, accepts only canonical integer numerals of at most `2^53` and
escape-free strings, and enforces JavaScript's load-time errors (duplicate
declarations and parameters, jump targets, exports and imports).

`tools/js_core_fuzz.mjs` checks the specification against Node in the build:

- 51 programs outside the subset must be rejected, including automatic
  semicolon insertion, loose equality, fractions, legacy octal, duplicate
  declarations, invalid `break`/`continue` and `__proto__` keys.
- Seven dense-object cases must agree with Node, including aliasing and updates.
- 200 calls each of the production counter, shared LLBC counter and scanner on valid and
  invalid inputs must agree, value for value and throw for throw.
- 3,000 random, type-directed programs (three functions with loops, labelled
  jumps, switches, records, byte slices, guards and the real `scalar.mjs`) must
  agree whenever the specification gives an answer. The generator stays inside
  the model, so at most 2% may be stuck. Each exported function returns a trace
  of the statements it ran.

`tools/js_core_mutants.mjs` first checks the unchanged specification, then
plants 22 semantic bugs one at a time. Run the complete set after changing
the specification or generator.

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

`proof/JsCoreSym.lean` is the validator built on JsCore. `symExport` takes a
program parsed by `JsCore.Parse` and an export, runs the export symbolically and
returns the tree it computes: checked `u32` addition and subtraction,
comparisons, strict equality, `!`, Boolean branches, `u32` let-bindings, loops
over a state of `u32` and Boolean values, byte reads and returned records of
scalars (`proof/JsCoreScalar.lean`). It follows what the emitters print:

- `let` and `const` locals, including locals declared without a value and
  assigned later, with JavaScript's block scoping;
- `if` with or without `else`, where a branch may fall through to the
  statements after it;
- calls to any function of the program, local or imported (such as
  `./scalar.mjs`), which are inlined; the checked `u32` helpers and the `u32`
  and `bool` entry guards are recognised by shape instead, in each of the
  spellings the emitters print;
- object literals, field reads and field writes, tracked in a symbolic heap, so
  a record passed to a function and mutated there is followed exactly.
- dense literal arrays with existing literal-index slots. Each allocation
  retains its kind and address, so a write through one alias is visible through
  another. Holes, length writes, growth and dynamic dense indexing remain
  outside the supported fragment. Literal computed property names are checked
  for duplicates and reserved prototype keys.
- labelled and unlabelled `while` loops. At the loop head every mutable scalar
  local becomes a fresh loop variable, and the body must end each iteration
  (by falling through, `continue` or `break`) with the same heap and every
  other local unchanged, so the loop tree only carries the scalar state.
  Locals that the body only ever sets to copies of each other (`pinned`, often
  copies through a join block) are first tried as unchanged locals instead of
  loop variables; if that run fails, the loop is read again with none pinned.
  Either way each iteration's end is checked, so the choice needs no proof;
- labelled blocks: `break l` leaves the block labelled `l` (`endLabel`), any
  other `break`, `continue` or `return` passes through;
- `switch` on a `u32` with literal cases, a default and fall-through, and
  `break`/`continue` out of blocks, switches and loops;
- `Uint8Array` arguments (with the `$bytes` entry guard): `length`, and reads at
  a `u32` index, which yield a byte or leave the tree stuck when out of range.
- `while (true)` loops whose body returns: the return becomes the loop's exit,
  provided every return in the body gives the same value built only from
  values that existed before the loop. Only the locals the body assigns become
  loop variables; the others keep their value.
- the index guard the compact-control emitter prints before a byte read,
  `if (!(typeof i === "bigint" || Number.isInteger(i)) || i < 0 || i >= B) throw`
  on a `u32` index, read as a panic when `i >= B`, and the conversion
  `if (typeof i === "bigint") { i = Number(i); }` after it, which does nothing
  to a number. Entry guards may also be written inline before the first call.
- call arguments that are themselves calls, such as `$d($h(x))`, run in order.

Anything else makes it return `none`. Nothing in it is specific to one program.

`symExport_sound` (`proof/JsCoreSymSound.lean`) is proved once, for every
program. If `symExport` computes a tree, then for every argument list a caller
can pass, calling the export under the JsCore semantics either:

- throws, when some argument is missing or not of its parameter type
  (including out-of-range numbers, strings, `null` and objects), or
- returns exactly the tree's value (a number, a Boolean, or a fresh record
  holding the tree's fields), or throws exactly where the tree panics.

A loop tree runs for at most a fuel bound taken from the caller's context; the
theorem holds for every bound, and a bound that runs out claims nothing.

JsCore's interpreter takes a fuel bound. `proof/JsCoreMono.lean` proves that any
answer other than running out of fuel is final, so the theorem says *some* fuel
gives the answer and every larger fuel gives the same one. The proofs use no
`sorry`, no `native_decide` and no axioms beyond Lean's standard three.

`Tree.canon` puts trees in a normal form (comparisons face one way, a checked
operation returned at once is a leaf) and preserves their meaning, so a
certificate can compare the computed tree with the one Aeneas exported by
`decide`. `proof/AeneasJsCoreScalar.lean` reads an `AeneasScalar.Tree` as a
scalar tree.

`proof/AeneasJsCoreSound.lean` proves, once and for every tree, that this
reading keeps the tree's meaning (`tree_sound`). For every list of `u32` and
Boolean arguments, a tree that returns a value gives the same JavaScript value.
A tree that panics, whether at an explicit panic or a checked `u32` overflow,
gives a panic. Composed with the executor's soundness theorem this is
`export_sound`. If the executor computes the reading of a tree from an export,
calling the export returns what the tree returns and throws where the tree
panics. `export_agrees_u32` and `export_spec_u32` add a build's `source_eq`
(the tree computes the Aeneas model of the Rust function). The result is a
statement about the Rust model that needs no proof specific to the program:
the export returns the model's result, throws where the model panics, and
satisfies any property proved of the model.

`toTree` checks syntax. It can accept a tree that reads a missing parameter
or adds two Booleans. Both examples evaluate to `.fail .undef`.
`tree_sound` relates returned values and failures other than `.undef` for
`u32` and Boolean arguments and locals. `export_sound` also requires the
argument types to match the export signature. For the counter, `source_eq`
and `update_count_total` establish that evaluation succeeds on every valid input.

The reading covers trees built from returns, checked `u32` addition and
subtraction (alone or bound to a local), branches on Boolean or `u32`
comparisons, and explicit panics. Trees with records, vectors, enums, options,
loops or calls are not read yet, so the other Aeneas units are not yet checked
this way.

### The counter builds

`proof/CounterSpec.lean` derives what each build needs from a single fact
`Computes program path name`: the executor computes the reading of the tree
Aeneas exported for `CounterModel.update_count`. It uses `export_spec_u32`
with the build's `source_eq`. It contains no proof about the tree or the
JavaScript. Its one counter-specific lemma, `update_count_total`, is a fact
about the Rust function: it never panics. `proof/ValidateCounterJsMain.lean` writes one
certificate per build, checked entirely by Lean's kernel:

| Build | Certificate | Modules |
| --- | --- | --- |
| LLBC emitter | `CounterArtifact.lean` | `counter.mjs` and the `scalar.mjs` it imports |
| Core/Oxc backend | `CoreCounterArtifact.lean` | `counter-core.mjs` |
| Aeneas scalar unit | `AeneasCounterArtifact.lean` | `counter-aeneas.mjs` |
| Shared LLBC unit | `SharedLlbcCounterArtifact.lean` | `counter-shared-llbc.mjs` |

The [two-root manifest](../shared-llbc-counter.json) selects `update_count` and
`update_mut` independently. The build emits the module twice. The full gate
compares both JavaScript and declarations with the native differential replay.
The earlier one-root alias fixture stays separate.

All four counter certificates use [JsCoreDecide](../proof/JsCoreDecide.lean)
for the two closed `Computes` claims. It submits the same proof term as
`decide +kernel` and reports the original kernel error directly. This keeps
Lean from evaluating a rejected claim again while formatting the error.
The parser, byte equalities and proof budgets are unchanged. The LLBC and
Core mutation suites check one case at a time. A timeout, process failure
or resource error invalidates the run.

Each proves:

- `bytes_match` and `parses`: the shared parser reads the exact shipped bytes
  of every module. The parser runs in the kernel on the modules' characters, so
  compiled code is not trusted.
- `update_computes` and `update_mut_computes`: the executor computes the
  Aeneas tree from both exports.
- `update_implements_model` and `update_mut_implements_model`: for every `u32`
  and Boolean, calling the export returns the Aeneas model's result.
- `update_rejects` and `update_mut_rejects`: any other arguments throw.
- `update_mut_bounded`: composed with the Aeneas bounds proof, a count of at
  most 10 gives a result of at most 10.

These replace the reference ASTs and artifact-specific interpreters of
`CounterValidation.lean`, `CoreCounterValidation.lean` and
`ScalarCounterSyntax.lean`. `scalar.mjs` is now checked code rather than an
assumed contract, and the guards are run, not byte-matched.

`tools/test_counter_validation.py` mutates each build (14, 11, 12 and 10 edits plus
trailing code and a duplicated module per build). The shared LLBC suite also
changes the file after generation and requires the exact-byte theorem to fail.
The other mutations exercise arithmetic, comparisons, bounds,
branches, argument order, record writes and aliases, callees, guards, imports,
the helpers in `scalar.mjs`, newline-sensitive returns and extra statements.
Each must be refused, either by the parser or by the kernel refuting the
certificate's claim about the mutated bytes. Exporting `update` under the name
`update_mut` is accepted, correctly: both compute the same function.

### The wider reading

`proof/AeneasJsCoreRead.lean` reads more of an Aeneas tree. `readT` keeps an
environment from each Aeneas local to a JsCore expression. A pure `let` (a
cast, a slice length, a copied value) is substituted where it is used, so the
reading matches emitted code that inlines such steps. Effectful steps (checked
`u32` arithmetic, a byte read) become JavaScript locals. The reading also
covers the following:

- `u8` and `usize` values;
- casts that keep the value (to `u32` or `usize`);
- byte literals;
- `<=` and `>=`;
- byte-slice lengths and byte reads of a byte-slice argument.

`readT_sound` is proved once for every tree. `Enc` relates values: a number is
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
above plus the following:

- records, record fields and record results (returned as a fresh object with
  the record's field names, given by the unit), including records of records;
- Aeneas loops (`continue` and `done`) against JsCore loops (`next` and
  `exit`), including a loop in a called function, which the emitter inlines;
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
is not stuck (`JsCoreScalarFuel.evalT_fuel`). `export_agrees` gives, for any
export the checker accepts: when the Rust function returns `r`, the export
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

The synthetic `guard-body-use` case inserts a temporary before a loop test
and consumes it in the body. Its two added assignments have only a
`kind` field. The readable emitter still consumes that original input.
The [Aeneas test](../tools/aeneas_guard_body.mjs) supplies two fresh IDs,
the enclosing loop span and empty comment lists in a separate copy.
It erases those additions and checks equality with the original document
before using the copy. The extraction and compact byte certificates bind
the annotated input. This test compares the readable emitter and compact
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

### Any Aeneas unit: the generic driver

`proof/ValidateAeneasJsMain.lean` takes a unit compiled from Aeneas trees: its
source artifact (with `source_eq`), its unit JSON and manifest, and the emitted
modules. It selects every export whose Rust function takes `u32`, Boolean or
byte-slice arguments, returns a `u32`, a Boolean or a record, and has a tree
the checker covers. The certificate states a table `tab`: the record field
names, the functions a call may inline, and `lax`. For a multi-function unit,
`fns_ok` proves from each function's `source_eq` that the table's functions
compute as the artifact's trees. For each export the certificate has these
theorems, checked by Lean's kernel:

- `_computes`: the executor reads a tree from the export's exact bytes.
- `_checks`: `chkT` relates that tree to the artifact's tree.
- `_agrees`: the export returns what the Rust function returns, and throws
  where it panics, as `Claim tab.lax` allows.
- `_rejects`: other arguments throw.

`_agrees` is `export_agrees` applied to the artifact's `source_eq`, so the
certificate has no proof specific to the program. Exports outside the subset
are listed in the certificate and are not certified.

The build runs the driver on `counter-aeneas.mjs`, giving
`GenericAeneasCounter.lean`, and on the shipped `scanner.mjs` (with
`scalar-add.mjs`) against the unit Aeneas exports for `src/scanner.rs`, giving
`GenericAeneasScanner.lean` in the staging folder (its artifact is too large to
commit). The emitted offset step `offset += 1` is plain `+`, accepted because
the loop guard `offset < chunk.length` bounds it. So the scanner certificate
has `lax` off and claims that heading-count overflow throws.
`tools/test_scanner_overflow_claim.py` replaces the checked heading add with
`headings += 1` and requires the kernel to refute `_checks`; the driver's
`--lax` flag accepts it, with no overflow claim.
`tools/test_aeneas_generic.py` applies the counter suite's 12 edits, plus
trailing and duplicated code. Every one is refused, by the parser or by the
kernel refuting `_computes` or `_checks`.

The build also certifies the compact-control Aeneas route: it builds the
opt-in `backend-js/compact-control` emitter, emits the same scanner unit with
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

`tools/certify_aeneas_units.py` does the same for Aeneas fixture units:
it compiles `tools/aeneas_loop_fixture.rs` with Charon and Aeneas, emits
`rotate`, `flip`, `classify`, `record` and `calls` with the compact-control
emitter, and requires each certificate to pass the kernel. Then it applies
edits to each module and requires the kernel to refute each certificate. The
edits are a negation flipped, a loop bound, constant or assigned state
changed, two state updates swapped, and swapped record fields. These exports
need four more checker rules, each proved:

- a function whose body is a call checks as `let x = call; return x`;
- a value chosen by a branch (`let x = if c { a } else { b }; rest`) checks
  against JavaScript that runs the rest in each arm;
- `x === false` reads as `!x`; both are stuck unless `x` is a Boolean.
- a call to a helper whose tree is one return or one checked `+` or `-`,
  which the emitter inlines, checks as that step with the call's arguments
  in place of the helper's parameters (`chkLeafB`). The certificate's
  `fns_ok` ties the helper's name to its tree.

It also compiles `tools/llbc_optional_scalar_fixture.rs` and certifies
`read`, `wrap` and `either`, which pass Rust `Option<u32>` and `Option<bool>`
values. The emitters print `None` as `null` and `Some(x)` as a fresh
`{ ["value"]: x }`, and the export returns that object or `null`. The checks
for these exports are:

- the JsCore parser reads `o["key"]` as `o.key` when `key` is a plain name,
  as JavaScript does;
- the executor tracks `null`, and decides `x === null` and `x !== null`
  where `x` is known to be `null` or an object on the current path. It then
  runs only the arm that is taken, so a read of `x["value"]` on the dead arm
  is never looked at;
- an inlined helper may branch (`if present { Some(v) } else { None }`): the
  caller's rest is checked in each arm;
- the checker knows on each path whether an Aeneas local is `None` or
  `Some(s)`, and checks `match` on it as the arm that is taken;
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
returning `value % 256`. JsCore parses `%` (binding tighter than `+` and `-`;
`%=` is rejected), the executor reads `x % m` for a positive literal `m` as
`SExpr.rem`, and the checker reads Aeneas `cast u8` as `% 256`
(`cast_u8_u32_val`, `cast_u8_u8_val`). The edit for these modules casts with
`% 255` instead.

`tools/llbc_fieldless_enum_fixture.rs` gives `empty_filter`, `owned_zero` and
`refuse_drop`, which return a field-less enum (and `zero`, which returns its
discriminant as a `u32`). The emitters print a field-less enum as its
discriminant, so `Enc` relates `enumeration id x` to the number `x`, the
checker reads `enum_literal` as that literal, and `Returns` says the call
returns it. The other functions there take enum parameters or match on enums,
which `RunAeneasScalar` does not export yet (`accepts_filter`, `borrowed_owned`,
`code`, `owned_free`, `owned_method`; they stay in `tools/proof_coverage.json`).

`tools/aeneas_nested_record_fixture.rs` gives `pair` and `choose`, which
return a record whose fields are records. The emitter builds nested arrays and
converts them with one `recordObject` helper per record type. The executor
follows a call in an object field (`symRhs`), and when a returned object has
object fields it returns `Tree.obj`, a tree of `RExpr` fields
(`objFields`); `symExport_sound` says the call returns objects in the final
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
(`--scalar-enum-match`; the private TodoMVC route still needs its product
envelope), and only the compact-control build of the emitter admits it there
(`backend_js::COMPACT_CONTROL`). The emitter prints the match as a chain of
`===` tests on the discriminant whose last arm has no test. `chkArms` checks
the arms in order against that chain (`chkArms_sound`): Aeneas takes the first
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

A refuted check made the elaborator re-run the whole checker to word its error,
which could exhaust memory before the kernel's refusal was printed.
Certificates now claim `kernelOnly (chkT ..) = true`: `kernelOnly` is the
identity, irreducible to the elaborator but unfolded by the kernel, so a false
claim fails at once with "failed to reduce".

`tools/aeneas_unsigned_fixture.rs` needs nothing new: its `u8` identity,
constants, widening and narrowing casts, comparisons, a call and a record
with a `u8` field certify with the `u8` and `%` support above. Its
`unsupported_*` functions (a `u8` addition, `usize` and `i32`) are refused by
`RunAeneasScalar`.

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
the labelled block as `Stmt.labeled` (JavaScript's rules: `break` may name it,
`continue` may not, its label must be fresh; the fuzzer compares it with Node
and rejects the invalid forms). The join's slot copies are pinned, so the
JavaScript loop carries the same state as the Aeneas one. The checker relates
a failed `assert!` (`assertFail`) to a JavaScript throw, in `chkT`, `chkS` and
`chkB`, and a bound `panic` to a throw in `chkB`. The edit for these modules
drops the first `break` out of a join, so the code falls into the next check.

`tools/aeneas_result_fixture.rs` gives `or_zero`, `code` and `either`, which
match on a Rust `Result<u32, u8>` or `Result<bool, bool>` built by a helper.
The Aeneas model has `Scalar.result`, `Value.resOk`/`resErr`, `resultOk` and
`resultErr` expressions and a `matchResult` tree whose arms bind the payload
as the next local; the exporter reads `Ok`, `Err` and two-armed `match`es on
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
and `from_residual` with the identity `From`; the exporter reads that as a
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
`r.unwrap_or(d)` as a match returning the payload or `d`; the checker needs no
change.

`recover` in `tools/result_try.rs` (fixture `ResultTry`) matches a
`Result` and then a literal inside the `Ok` arm. The printer writes 1000 as
`1e3`, so the JsCore parser accepts an unsigned decimal exponent of at most
two digits, still bounded by `2^53`; signed and fractional exponents stay
rejected (`tools/js_core_fuzz.mjs`). An extra edit bumps the exponent.

`checked_sub` and `chain` return a `Result` across the export boundary. The
emitter exports such a function through Core's canonical packer, as the LLBC
payload path does: the caller sees `{ ok: { value: x }, err: null }` or
`{ ok: null, err: { value: e } }`. The executor reads a `null` field of a
returned record (`objFields`), the checker accepts that shape for `Ok(s)` and
`Err(s)` (`okPacked`, `errPacked`), and `Returns` states it for `resOk` and
`resErr`. An extra edit renames the `ok` key.

`tools/try_from_enum.rs` gives `classify`, which matches the
`Result<Mode, ()>` from `Mode::try_from` and then the field-less enum inside
it. Result arms may also carry a field-less enum or unit: the exporter admits
those payloads, the emitter lowers them as Core `Enum` and `Unit` result
payloads (the enum is its discriminant, unit is `void 0`), and the checker
needs nothing new. A function whose whole body is an `assert!` now exports as
a branch to `assertFail`.

`remapped` in the same fixture has a `try_from` that calls a second helper
(`check_rejection`, an `assert!`) before it returns. An inlined callee may
call another inlined callee (`chkLeafB`'s call checker `sub`, below). Inlined callees may also end in `panic` or a failed `assert!`. The
edit for this module changes the rejected code.

Payload enums (`enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }`)
are read with `--scalar-enum-match` inside a unit, as a record: field `tag`
holds the variant index and each variant field gets its own slot
(`Circle_0`, `Rect_0`, `Rect_1`); unused slots hold 0 or `false`. A
constructor is a record literal and a `match` is a chain of `tag ===` tests
whose arms read the variant's slots. The certificate encodes the enum by
constructor, decodes it exactly (`decodePayloadN_sound`), and splits source
values by constructor (`scalar_payload_finish`). Payload enum fields may be
u32, u8 or bool. A payload enum parameter at the export boundary, a record
holding one at the boundary, a payload enum in a loop, or one inside an
option, vector or result is refused for now. Parameters may now hold
records: `penv` is a list of `Ent`, `readNode` reads a field of a record
parameter or local (also a field of a field), and call arguments are read
with `readR`, so a helper can take a record (`size(&t.shape)` in
`tagged_size`). The edits for this module read another slot and change a tag.

A root may return a payload enum. It is shown as the default emitter's
`{ $tag: "Variant", field: value }` (`{ $tag: "Circle", _0: r }`,
`{ $tag: "Rect", w, h }`, `{ $tag: "Empty" }`). The unit JSON has no Rust
field names, so the manifest carries `payload_views`: for the returned record,
its variants in declaration order with their field names. Variant `V`'s field
`i` reads the record slot named `V_i`. `certify_aeneas_units.py` makes the
views from the LLBC's enum declaration; the emitter (`with_payload_views`)
and the driver read the same views, and the certificate's `tab.views` holds
them. The emitter prints a chain of `record[0] === k` tests, each returning
the object for variant `k`, the last with no test. The symbolic executor
decides `r[0] === k` when the tag is a literal on that path, and the checker
then takes the matching Aeneas arm (`litC`, in `chkT` and `chkLeafB`).
`retOk` accepts the object when its `$tag` names the variant the literal tag
selects and its fields read that variant's slots; `Returns` says so with
`PayAt`. The names are the claim's spec, as export names are: a wrong view is
proved, not caught. The edits for `shape` rename the variant or a field, move
a field's slot and change the tag tested.

A root may take a plain record of `u32` and `bool` fields (`tools/record_params.rs`).
JavaScript passes it as an object of its named fields (`{ w: 3, h: 4 }`, the
default emitter's record shape). The compact emitter guards each field in
order (`checkU32(argument["w"])`, `checkBool(argument["open"])`) and passes
`[argument["w"], argument["h"]]` as the private record. In JsCore the
parameter has type `Ty.obj` of its fields. The executor accepts the guards
(`fieldGuards`) and reads a property of the argument as `SExpr.pfield i k`,
which evaluates to that property of the argument object. The checker's entry
for the parameter is a record of those properties (`paramEntsK`), so Aeneas
`field id k (param i)` and the JavaScript read meet in the same `SExpr`.
`export_agrees_k` states the claim for arguments passed through `inputK`:
a record is an object keyed by the record's field names from `tab.names`. A record
argument of the wrong shape is not yet claimed to throw (the certificate has
no `_rejects` theorem for such exports), and objects with getters are outside
the JsCore model: the emitter reads each property twice. The edits for this
module swap the copied fields, drop a field guard and rename a guarded key.

A root may also take a payload enum of `u32` and `bool` fields (`perimeter`
and `reshape` in `tools/payload_enum.rs`), passed as the default emitter's
`{ $tag: "Rect", w: 3, h: 4 }`. The compact emitter tests the tag against each
variant in turn (`argument["$tag"] === "Rect"`), guards that variant's fields
and passes the private record `[1, 0, argument["w"], argument["h"]]`, whose
unused slots hold their defaults; an unknown tag throws. In JsCore the
parameter has type `Ty.pay` of its variants. The executor reads each tag
test as a branch on `SExpr.tagIs i name` and, in each arm, refines the
argument to the variant's object (`refineS`, `tag_sim`). The checker peels
those branches (`chkDisp`): in the arm for variant `n` the parameter's entry
is `payEnt`, the record whose tag is `n`'s index, whose used slots are the
argument's properties and whose other slots are `tab.defaults`. Arms for no
remaining variant are unreachable. `GoodP` states what the exporter's
`encodeRecord` gives (the tag in slot 0, fields of their slot's type,
defaults elsewhere), and the certificate proves it per constructor. The edits
rename a tested variant, pass another variant's tag and swap two copied
fields. Wrong payload arguments are not yet claimed to throw, so dropping a
field guard is not caught. A root with two payload enum arguments (`pair`)
nests the dispatch and the certificate exhausts the kernel's memory for now;
records holding payload enums and payload enums in loops are still refused.

`certify_aeneas_units.py --only Results` checks one fixture on its own.

For a flat record with two `u32` fields, `--only Fields` checks the
[arithmetic fixture](../tools/aeneas_field_arithmetic.rs) one export at a time.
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

Use `--only Paths` for the [four single exports](../tools/aeneas_field_paths.rs).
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

The same script certifies the output of the default emitter, `llbc-emit-js`,
which is what `tools/compile_crate.sh` gives a user. For each fixture named in
`DEFAULT_EMITTER` it compiles one module per listed export: Charon starts from
that function (`--start-from`), so the module holds it and what it calls, and
imports the Lean-generated `scalar.mjs`. (The default emitter refuses a crate
when any of its functions is outside its subset, and a small module keeps the
certificate's parse proof cheap.) Every listed export must get a
kernel-checked certificate against the tree Aeneas exports for the same Rust
function. The fixtures are `tools/default_emitter_fixture.rs` (branches and
checked arithmetic, and the loop shapes of `aeneas_loop_fixture.rs`: rotated
state, a negated flag, a `switch`, calls in a loop, a dead checked add and
nested loops) and the existing compiler fixtures `branching.rs`,
`guard_order.rs` (`comparison_order`, `false_only`), `checked_add.rs` and
`compare_not.rs` (its `u32` and `bool` exports), as far as the checker reads
them.

The default emitter writes a loop as `$loopN: while (true)` whose body ends in
`continue $loopN` or `break $loopN`, with the locals the loop body never
assigns left as mutable `let` slots. The executor used to mark those slots
constant for the loop; after an inner loop, the outer loop could then no
longer assign them. It now pins them instead (every iteration must leave them
unchanged), which is the same claim, so nested loops read. `symLoop` takes the
names to generalise as an argument, and its soundness proof was already
stated for any choice.

Before `throw new Error("Rust panic")` the default emitter stores the panic
message in locals (`v5 = "right operand"; v4 = v5;`). The executor reads a
string literal as an unknown value (`havoc`, which stands for any value), and
a local holding one may be copied; neither may be used as a scalar. Its
soundness case is immediate, since a string literal and a read of a bound
local always evaluate. With it the executor reads `branching`'s `both`, `either` and `classify`,
whose panics carry messages. The fixtures below certify `both` and `either`.

`const_items.rs` gives `capped`, `enabled` and `tier`, which read Rust
`const` items (`LIMIT`, `ENABLED`, `Tier::TOP`). Aeneas makes each a closed
irreducible definition whose body is a literal; the exporter reads such a
constant as its literal, and the source proof unfolds it by its equation. The
default emitter prints the literal in place. Aeneas refuses the crate's `f64`
constants, so this fixture is translated one export at a time
(`PER_EXPORT_AENEAS`). `doubled` and `masked` compute their constants with
`*` and bit operators, which the checker does not read yet.

The Aeneas exporter reads `Ord::min`, `max` and `clamp` on `u32`.
For `min` and `max`, the functional document compares the operands with
`<=` or `>=` and chooses the first operand on equality. Aeneas defines
`max` with a strict comparison and chooses the other operand on a tie.
The `scalar_order_finish` tactic proves the operands equal in that case.
The source proof for `clamp` retains the `low <= high` assertion and
the two comparisons in the order of Aeneas's `UScalar.clamp`.

The default command still refuses these three foreign calls at this
revision. The mutation rules for swapped choices, a changed lower bound
and a missing guard are for JavaScript with those shapes. They do not
establish JavaScript coverage for a refused export.

The other default-emitter edits are a loop bound or step changed, a checked add dropped, a negation
dropped, a literal changed, a condition negated, a constant returned in
place of the result, a checked subtraction changed to addition, a comparison
reversed, a division changed to remainder, or a divisor changed.
The nested-loop fixture requires the loop bound, step, checked addition
and condition mutations. A missing target for any of those edits fails
the suite. All additional applicable edits must also be rejected.

The unit suite asks the driver for `--direct-kernel` on both original and
edited modules. For the closed execution and translation claims,
[JsCoreDecide](../proof/JsCoreDecide.lean) builds the same decidable proof as
`decide +kernel` and submits it to Lean’s kernel. It reports a failed check
directly. This avoids evaluating the rejected claim again in the elaborator
to format the error. The proof statements, source bindings, byte checks and
resource limits are unchanged. The harness requires a kernel mismatch at
the intended claim. A process or resource failure invalidates the run even
when the output also contains a mismatch.

`tools/aeneas_closure_fixture.rs` holds closures called directly: one that
captures nothing, one that captures a `u32`, two chained, and one that
branches on its capture. Aeneas gives each closure a type (a reducible alias of
`Unit` when it captures nothing, of the captured value's type when it captures
one) and a `call` function taking the closure and the argument. The exporter
reads the alias of `Unit` as `()`; the call is an ordinary call of a function
of the unit, which the checker inlines. The default emitter passes the
closure as `{ _0: k }` and the argument as `[x]`, which the executor reads as a
record and a dense array. A tail call whose callee returns a checked add
(`return $add(a, b)` once inlined) is read as `let x = a + b; return x`
(`tailBind`, with `evalT_tailBind` proving the two evaluate alike), so it
checks as any other call. Closures with several captures (a tuple), closures
passed to a generic `F: Fn*` parameter and the `Option` combinators are not
read yet.

`u32` division and remainder are certified. JsCore parses `*` (see below; an
operand beyond `2^53` or a negative zero product is stuck) and
`Math.floor(a / b)` (a quotient of two safe non-negative integers with a
positive divisor; anything else is stuck), and `/` only inside it. The
executor reads the default emitter's `$u32_div` and `$u32_rem` (a throw when
the divisor is `0`, then the quotient or `%`) as checked operations that panic
on a zero divisor, as Aeneas's `/` and `%` on `U32` fail. The exporter reads
`HDiv` and `HMod` on `U32` as `Tree.div` and `Tree.rem`, whose `source_eq`
cases use `UScalar.div_spec` and `rem_spec`.

`u32` multiplication is certified too. JsCore's `*` now follows IEEE-754:
products of safe integers are rounded to the nearest double (ties to even, as
`roundDouble`), and the fuzz compares products past `2^53` exactly against
Node's (as `BigInt` digits). The executor reads `$u32_mul` (`const product =
left * right`, a throw when it is above `0xffffffff`, then the product) as a
checked multiplication: a rounded product above `2^53` is still above the
bound, so the throw matches Aeneas's overflow. The exporter reads `HMul` on
`U32` as `Tree.mul` (`UScalar.mul_equiv`). This certifies `tools/bit_ops.rs`'s
`mul_u32`, `div_u32`, `rem_u32` and `even`, and `tools/closures.rs`'s
`direct` (`|v| v * v`) and `captured` (`|v| v * k`). Their edits make a
multiplication an addition and a remainder a division.

An inlined callee may now take several steps (`let r = x % 2;` then a branch
returning `Some(x / 2)` or `None`): each bound value is one checked step, and
the caller's rest runs after the callee's last local. A callee arm that
returns a checked operation directly (`return $u32_div(x, 2)` once inlined)
reads as `let y = x / 2; return y`, as a tail call does. This certifies
`tools/iterators.rs`'s `classify`, `halves` and `parity_code`, which call
`half` and `parity`. Aeneas cannot translate that file whole (other functions
use iterator adapters it lacks), so each of these exports is translated with
only what it calls (`PER_EXPORT_AENEAS`). Their edits add a division made a
remainder and a changed divisor.

A bound value may also be a branch of such steps, a panic or a failed
`assert!`, and Aeneas's `if !e { A } else { B }` checks against JavaScript's
`if (e) B else A`. This certifies `branching`'s `both` and `either`, whose
right operand calls a function that asserts.

### The scanner build

`proof/ScannerCheck.lean` fixes the loop tree the executor computes for the
scanner's `scan` export and proves, once, that for a byte array of at most
`u32::MAX` bytes and `u32` state it gives the record `scanBytes` gives, or
panics exactly where `scanBytes` overflows. With `ScannerValidation.loop_rel`
it derives model and stream theorems from one fact, `Computes program path`.
`proof/ValidateScannerJsMain.lean` writes `proof/generated/ScannerArtifact.lean`,
checked entirely by Lean's kernel:

- `bytes_match` and `parses`: the shared parser reads the exact bytes of
  `scanner.mjs` and `scalar-add.mjs`.
- `scan_computes`: the executor computes the scanner tree from `scan`.
- `scan_implements_spec`: for every byte list and `u32` state, calling `scan`
  returns the `{ phase, headings }` record `scanBytes` gives, or throws on
  heading-count overflow.
- `scan_implements_model`: the same against `MarkdownModel.scan`, the Aeneas
  model of `src/scanner.rs`.
- `scan_rejects`: arguments that are not a byte array and two `u32`s throw.
- `scan_bounded`: a valid phase and room for one heading per byte give a
  normal return with a phase in `0..=2`.
- `stream_implements_spec` and `stream_counts_markers`: a caller feeding each
  returned state into the next call gets `scanBytes` of the whole stream, and
  from the initial state the line-start `# ` markers of the whole stream, or a
  throw exactly when that count exceeds `u32::MAX`.

`tools/test_counter_validation.py scanner` checks that 21 edits plus trailing
code and a duplicated module are refused: the loop bound, label, start and step,
the indexed local, a case label, a `continue` or a `break` (changing
fall-through), loose equality, an unchecked add, the phase reset, the byte and
`u32` guards, the import, the export, the returned fields, `return` followed by
a newline, a malformed numeral, an undeclared local, an extra statement and the
overflow bound in `scalar-add.mjs`.

The byte theorems assume, as JavaScript guarantees for a `Uint8Array`, that
every element is at most 255; the chunk's length and contents are stable
during the call.

### Bitwise operators on `u32`

Rust `x & y`, `x | y` and `x ^ y` on `u32` are pure in Aeneas
(`ok (x &&& y)`) and export as `ScalarExpr.word`. The compact-control emitter
prints them as `(x & y) >>> 0`: JavaScript's operators give a signed 32-bit
result, and `>>> 0` reads it back as a `u32`. The symbolic executor types
`x & y` on 32-bit operands as `Ty.i32` (`SExpr.bit`) and `v >>> 0` as `u32`
(`SExpr.toU32`); `pureE_sound` proves both against JsCore. The checker reads
`word op a b` as `toU32 (bit op a b)`, and `word_js` proves that this equals
Aeneas's `UScalar` operator for every pair of `u32` values. The fuzzer
compares every pair of 19 boundary operands (signs, 2^31, 2^32, 2^53) under
each operator with Node, and wraps random numeric expressions in a bitwise
operator chosen by a hash of their text. `tools/aeneas_bit_ops_fixture.rs`
certifies six exports; the edits for this fixture swap one operator for
another, drop the `>>> 0`, and change a hexadecimal constant.


### Wrapping arithmetic and `!` on `u32`

`x.wrapping_add(y)` and `x.wrapping_sub(y)` export as `ScalarExpr.wrap`, and
the compact-control emitter prints them as `x + y >>> 0` and `x - y >>> 0`.
The symbolic executor reads `+` and `-` on 32-bit operands as the exact
`SExpr.sum`, typed `Ty.wide` (magnitude below `2^34`, well inside the exact
range), and `>>> 0` of a wide value as `u32`. The checker reads `wrap op a b`
as `toU32 (sum op a b)`; `wrap_add_js` and `wrap_sub_js` prove that equal to
Aeneas's `wrapping_add` and `wrapping_sub`. `!x` exports as
`ScalarExpr.complement`, is emitted as `(x ^ 0xffffffff) >>> 0`, and the
checker reads it that way (`complement_js`). Certified from the existing
fixtures: `not_u32` and `low_byte` in `tools/bit_ops.rs`, and
`wrapping_add_u32` and `wrapping_sub_u32` in `tools/wrapping_checked.rs`. The
edits swap `+` for `-`, swap the operands of `-`, and drop the `>>> 0`.

### Wrapping shifts on `u32`

`x.wrapping_shl(n)` and `x.wrapping_shr(n)` shift by `n % 32` and never fail,
so they export as `ScalarExpr.wrap` like `wrapping_add`. The compact-control
emitter masks the count as the default emitter does, `m = (n & 31) >>> 0`, and
then prints the ordinary shift, including its `if (m >= 32) throw` guard. The
symbolic executor decides that guard: `litBool` reads `(x & k) >>> 0 >= b` with
`k < b` as `false` (`masked_eval` proves it never holds), so the guard leaves
no branch. The checker reads `wrap shl a b` as `toU32 (shl a m)` and
`wrap shr a b` as `shr a m`; `wrap_shl_js` and `wrap_shr_js` prove these equal
to Aeneas's `wrapping_shl` and `wrapping_shr`. Certified: `wrapping_shl_u32`
and `wrapping_shr_u32` in `tools/wrapping_checked.rs`. The edits widen the mask
to 63 (the guard then stays and is refused), swap the shift direction and drop
the shift; widening the dead guard to `>= 33` changes nothing and is skipped.

### Shifts on `u32`

`x << y` and `x >> y` on `u32` by a `u32` count fail in Aeneas when the count
is 32 or more (`x <<< y` is `Result`-valued), so they export as a tree,
`Tree.shift`, not an expression. The compact-control emitter tests the count
first, because JavaScript masks it to five bits:
`if (y >= 32) { throw ... }`, then `x << y >>> 0` or `x >>> y`. JsCore gains
`<<` (`BinOp.shl`: ToInt32 of the left operand, shifted by the masked count),
and the symbolic executor types `x << y` on a 32-bit word by a `u32` as
`Ty.i32` (`SExpr.shl`) and `x >>> y` for a non-zero count as `u32`
(`SExpr.shr`). The checker reads `shift op a b` against the JavaScript guard
`32 <= y` with a panic arm, and binds the shifted value as an expression for
the rest of the tree (`chkB_shift_sound`): a count of 32 or more is an
`integerOverflow` failure in Aeneas and a panic in JavaScript, and below 32
`shift_js` proves the JavaScript value equal to Aeneas's. The fuzzer adds `<<`
to the boundary grid and its precedence cases; `<<=` and `>>` stay rejected.
Certified: `shl_u32`, `shr_u32` and `pack` in `tools/bit_ops.rs`. The edits
move the guard to 33, turn `<<` into `>>>` and back, and drop the `>>> 0`. A
literal count is typed `i32` by Aeneas (`x << 16` is `x <<< 16#i32`); the
exporter reads a literal below 32 as a `u32` literal, and the certificate's
`source_eq` proves the two shifts equal. The ordinary profile refuses other `i32` counts. The [word profile](../emitter/SHARED-CONFORMANCE.md#checked-and-bitwise-word-operations-from-aeneas) checks signed counts separately.
