# Compact control experiment

The opt-in Cargo feature `backend-js/compact-control` includes
[compact dispatch](COMPACT-DISPATCH.md). Both older profiles remain
independently reproducible. Production, the scanner gates, the validators,
the Rust sources and the public declarations are unchanged.

## Matched results

Measurements use the revised inputs from `3769bd9c`, Node 24.22.1 and
esbuild 0.25.12. Raw is the unmodified module. For TodoMVC it is
`todo-dom.mjs`, while the minified bundle starts at `todo-entry.mjs` with
identical entry, DOM and scalar modules across builds. For each control the
entry is the measured module. Bundling uses ESM, ES2024, minification and
in-memory output. Gzip level 9 and Brotli quality 11 compress those minified
bytes. These are size measurements only.

| Input | Profile | Raw | Minified | Gzip | Brotli |
| --- | --- | ---: | ---: | ---: | ---: |
| TodoMVC | Production | 74,908 | 42,117 | 12,540 | 10,846 |
| TodoMVC | Shared default | 349,170 | 99,083 | 18,885 | 15,468 |
| TodoMVC | Compact dispatch | 259,334 | 86,475 | 18,691 | 15,339 |
| TodoMVC | Compact control | 196,140 | 71,026 | 16,505 | 13,960 |
| Scanner | Production | 1,085 | 547 | 355 | 309 |
| Scanner LLBC | Shared default | 17,580 | 3,395 | 758 | 674 |
| Scanner LLBC | Compact dispatch | 6,896 | 1,828 | 664 | 601 |
| Scanner LLBC | Compact control | 1,503 | 901 | 437 | 384 |
| Scanner Aeneas | Shared default | 20,507 | 3,832 | 743 | 642 |
| Scanner Aeneas | Compact dispatch | 6,297 | 1,739 | 626 | 559 |
| Scanner Aeneas | Compact control | 1,718 | 973 | 468 | 419 |
| Counter | Production | 1,183 | 747 | 388 | 342 |
| Counter LLBC | Shared default and compact dispatch | 3,045 | 869 | 331 | 279 |
| Counter LLBC | Compact control | 2,065 | 601 | 273 | 221 |
| Counter Aeneas | Shared default and compact dispatch | 2,367 | 781 | 303 | 247 |
| Counter Aeneas | Compact control | 1,763 | 601 | 272 | 219 |

The TodoMVC compact control row was re-measured after the structured
lowering below, from the same inputs (the previous module's SHA-256 is
reproduced exactly) with Node 22.23.5. Before it, the row was 245,706 raw,
83,483 minified, 18,142 gzip and 14,953 Brotli.

The [standalone size assertion](../../tools/scanner.mjs) charges the
readable module plus `scalar-add.mjs`. Production totals 1,267 bytes.
The two candidates have their own checked add and no imports. Even charging
the same 182 bytes again gives **1,685** for LLBC and **1,900** for Aeneas,
363 and 148 bytes below 2,048. The separate legacy syntax assertions
require spellings such as `while (offset < chunk.length)` that these
candidates do not emit. The size result does not establish those assertions
or certify either scanner.

## Lowering

[Forward continuations](src/forward.rs) are eligible in forward-only
functions of at most 64 blocks. Each target with exactly one incoming edge
and no implicit payload inherits already evaluated caller symbols in
parameter order. Two arms from the same parent count twice. Joins and
payload projections retain their calls, including ignored getter results.
In the revised app this removed 115 of 320 block functions. Structured
control (below) now takes the functions where block functions remained, so
forward continuations only keep the graphs they already write as one
function and graphs with unreachable blocks.

For [the counter](../../src/update.rs), the true arm of
`if count < 10 { count + 1 } else { count }` previously called a block.

```js
return $s12_block($s30_argument, $s31_argument, $s32_argument, $s35_value, $s33_value);
```

The LLBC candidate keeps the checked addition in the selected branch.

```js
const $s27_value = $s12_argument;
const $s28_value = 1;
const $s29_value = $s4_checkedAddU32($s27_value, $s28_value);
const $s30_value = $s29_value;
return $s30_value;
```

[Structured loops](src/structured.rs) require a straight-line preheader
and one header that cuts all cycles. The cut graph must fit the explicit
limits of 64 blocks, 32 parameters per block, four visits per block and
512 total block, parameter and instruction visits. This handles forward
paths whose numeric IDs go backwards. Unsupported operations, secondary
cycles and excessive expansion fall back to the dispatch implementation.
The supported subset excludes calls, host operations and payload matches.
It retains full-width index checks and reuses the same bounds search on the
original block and instruction numbers. Only representation-preserving casts,
literals and copies can bypass a new binding. Other
instructions execute once on the chosen path, including unused checks.
An immediately consumed return value or single-use predicate can stay
in its terminator. Every branch ends in a return, throw or back edge.

[Structured control](src/reloop.rs) covers every other reachable,
reducible function with more than one block, with any operation and
terminator the dispatch loop accepts: nested loops, and forward-only graphs
that compact forwarding still split into block functions at joins and
payload matches or beyond its 64-block limit. Forward-only graphs that
forwarding already writes as one function keep its exact bytes; the
certified Aeneas compact scanner wrapper is one. They
follow Ramsey's "Beyond Relooper" (ICFP 2022) over the dominator tree. Each
loop header becomes `label: while (true)`, and back edges `continue label`.
Each block with two or more forward predecessors is entered by `break` from
a labelled block nested in its immediate dominator. A block with one forward
predecessor is written in place at that edge. Every block is lowered once,
in reverse postorder, with the same instruction code as dispatch, so no
instruction is duplicated or reordered on any path. Header and join
parameters become `let` slots. A transfer captures any old slot value that a
later destination reads, writes the slots left to right, omits identity
moves, and jumps. Leading payload projections are evaluated before any write,
as in dispatch. Checked wire operands are copied to a `const` first, because
the builder only admits immutable bindings there. Irreducible graphs, graphs
with unreachable blocks and graphs over 1,024 blocks keep the dispatch loop.
The builder validates that every `break` and `continue` names an enclosing
labelled statement of the same function, and that `continue` names a loop.

With this, the revised TodoMVC has no state dispatch and no block
functions left. The previous compact module had 619 references to state
variables and 205 block functions; the new one has 23 labelled loops and
188 functions in all, against 393. `json::encode_number` becomes two nested
`while (true)` loops with `let` locals. The single-header planner still
takes the scanner loops, so both certified compact scanners keep their
bytes. The planner is not covered
by the Lean proofs below, like the single-header planner.

The [scanner](../../src/scanner.rs) reads a byte and advances the offset
before matching it. For a newline it sets the phase to zero and continues.
Previously the LLBC newline arm entered state 8, which assigned the phase
and dispatched again to state 2. Here is the corresponding candidate code
following the checked index binding.

```rust
let byte = chunk[offset as usize];
offset += 1;
```

The newline case is `phase = 0; continue;` in the Rust source.

```js
const $u = $n[$t];
const $v = $f($q, 1);
if ($u === 10) {
    $o = 0;
    $q = $v;
    continue;
}
```

Only the loop header needs mutable carried values. Before any assignment,
old slots needed by a later destination are captured. Identity moves are
omitted. The checked increment above stays before the branch. Its local
result can be installed on the back edge without an intervening write to
the old offset. Modules with a structured loop use short hygienic names
and omit the unused Boolean checker when no export takes a Boolean.
The opaque index builder first admits a primitive integer Number or
BigInt, compares against exact u32 bounds, and only then converts a BigInt.
It never rereads a view length when reusing a proven guard.

## Reproduction and verification boundary

```sh
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1
export CARGO_TARGET_DIR="$(mktemp -d)/target"
cargo build --locked --manifest-path emitter/Cargo.toml --bin scalar-unit-emit --features backend-js/compact-control
cargo test --locked --manifest-path crates/backend-js/Cargo.toml --features compact-control --test lowering --test byte_bounds --test byte_slice
cargo test --locked --manifest-path crates/js-tooling/Cargo.toml --test checked_index
```

Use the existing CLI with the same inputs as the compact dispatch replay.
The private Aeneas proof driver accepts `--compact-control` as its first
argument to match this emitter. Use separate stages for each profile.
The switch keeps the original proof and refusal requirements in place.

* [CoreControl](../../proof/CoreControl.lean) establishes immutable
  argument substitution, saved-environment parallel copies and an
  equivalence of terminating results and traps after grouping steps into
  bounded regions. Source and region fuel can differ.
* [CoreArrays](../../proof/CoreArrays.lean) establishes the combined
  integer guard and the accepted exact range. The primitive test and exact
  comparison semantics are assumptions. These proofs do not verify the
  Rust planner, source extraction, JavaScript engine or Oxc printer.
* Both scanners passed unchanged native histories (4,247), Core
  transitions (6,526), changing-length controls (8), strict TypeScript
  and Chromium per route. The two counter controls passed native and
  16,000 seeded observations each, TypeScript and Chromium. The existing
  counter driver and Lean kernel accepted fresh exact-byte certificates
  for both compact scalar-unit controls. Each rejected appended source
  during parsing and a 10-to-11 bound mutation during kernel checking.
* TodoMVC used the unchanged LLBC and previously checked Aeneas roles and
  schedule with Charon for live state and host authority. Both re-emitted
  identical modules and declarations twice and passed strict TypeScript.
  The minified bundles matched byte for byte. The unminified bundles
  differed only in four esbuild comments containing stage paths.
  The scoped Aeneas test also rejected its mutations. The LLBC fixture
  with these shared bytes passed Chromium callback, renderer and failure
  checks. The full Aeneas extraction, its independent browser receipt,
  all mutation suites and pinned CI need a fresh run before integration.

## Candidate SHA-256 values

| Module | SHA-256 |
| --- | --- |
| Scanner LLBC | `cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5` |
| Scanner Aeneas | `76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032` |
| Add-only runtime | `6b8e36bbff2cbf49a803625f525524e504e21fc57e386efe5b7302fd82d61fec` |
| TodoMVC both routes | `8bb850f0e3f4bc6fad71525d603772a237bac5651aaf6ad36dcfadb045cb6f7d` |
| Scalar counter LLBC | `9186ba34f54b65d212443a9d10acd5445f3961a6f839b913cc25c9938c7fc248` |
| Scalar counter Aeneas | `4074a7f2c2eb5f112db5805ecb0d59658e0309b9e65972238414fb6013ef28fb` |

Both scanner candidates use short dollar-prefixed locals, `while (true)`,
an early return of a two-element array and `continue` after local writes.
LLBC retains some predicate constants. Aeneas has a private pair converter
and a wrapper that calls a four-argument loop kernel. Both use a combined
`typeof` and `Number.isInteger` check, ordered range checks, conditional
`Number` conversion, an indexed read and a checked-add helper.

## Retirement stack

A scratch replay on `7354248f` retained the stack's word operations. Those
operations fall back to the existing implementation. The scanner and
scalar-unit counter modules from both routes and the LLBC app reproduced
the measured bytes under default and compact control. The stack also has
a distinct two-root LLBC counter with a real mutable record path.

| Two-root counter | Raw | Minified | Gzip | Brotli |
| --- | ---: | ---: | ---: | ---: |
| Stack default | 3,909 | 1,016 | 397 | 348 |
| Compact control | 2,929 | 748 | 339 | 296 |

Both passed native parity. Default matched the stack's checked-in exact
source. The compact two-root output needs a fresh stack-specific certificate
and matching mutation cases. Generated-name anchors in the existing tests
remain specific to their original profiles. Keep the feature isolated from
production and certificate builds until candidate-specific checks pass.
The next size opportunity is to avoid carrying loop-invariant parameters
and share identical suffixes without changing the first throwing operation.
