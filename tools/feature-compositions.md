# Rust feature composition checks

The syntax suite and the full `tools/verify.py` gate compare twelve small Rust
programs with JavaScript from the default emitter in Node. The sample covers
counted `while` loops, `if`, integer `match`, direct calls and combinations of
these features. Each program supplies five native results. Both default
and compact local names are checked against the same LLBC and native run,
for 120 comparisons per runtime. Each mode also refuses one unsupported signature.
These comparisons do not generate Lean certificates.

Run just this group with the pinned Charon bundle. Add more `--case` options
to share one emitter build across groups.

```sh
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case compositions
```

For detailed logs, run the standalone driver with the shared emitter
built by the command above.

```sh
python3 tools/check_feature_compositions.py \
  --charon "$AENEAS_DIR/charon" \
  --emitter target/emitter/debug/llbc-emit-js \
  --out /tmp/vetch-composition-new
```

The full verification gate also runs these cases in Chromium. To include
the same browser check in a standalone run, add `--chrome /path/to/chrome-headless-shell`. Choose a new output directory for the logs and
`result.json`. On a platform with a sandboxed command runner,
the Chromium check needs access to a localhost listener and a browser process.

- Four separate control programs exercise the constituent features, plus a
  control for a signed helper result feeding a branch without a loop.
- Five programs combine control flow and calls. Three use a counted loop with a branch, a
  match, or a helper call. One uses a signed helper result to choose a branch
  inside a loop. Another calls a helper in a match arm. Bounded inputs exercise zero
  iterations, the negative/positive sign transition, and each match arm.
- Two more programs read a value before a mutable borrow in the other
  operand. The first detects rereading the local after the call. The second
  detects a spurious overflow on a sum that should equal `u32::MAX`.
- Native Rust must match handwritten expectations first. Then the exact
  emitted modules must agree with those native observations.
- The unsupported `usize` input must reach the emitter, exit with status 1
  and produce only the exact expected diagnostic on stderr. Both the module
  and the declaration file must be absent.
- A deliberately incorrect result in Node must trigger the expected
  wrong-output diagnostic for the specific input.

## Differential byte iterator checks

Run both byte groups with the shared emitter and the locked Rust oracle.

```sh
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case byte_empty --case crates
```

The [composition generator](verify_byte_predicates.py) combines `any` and
`all` with 16 predicates over borrowed bytes and again after `.copied()`.
The 32 copied forms pass a byte by value and reuse the corresponding native
expectations. A captured scalar remains shared. The compiler checks both
inherited iterator methods, the byte’s `Copy` implementation and the
`FnMut(u8) -> bool` callback before lowering either short-circuit loop.
Six more expressions exercise `filter(...).count()`
with `|&&b| b` or `|b| **b` and a byte literal. Four of those expressions
shift first, using `i32`, `u8`, `u32` and `usize` constants in the range 0–7.
The 32 `position` and `rposition` expressions search byte slices and UTF-8
text for literal and captured bytes or the first byte outside an inclusive
interval. Eight expressions use `|&b| b == n1 || b == n2`, the reference
search in `memchr`’s two-needle tests. Both parameter orders are supported.
The two shared captures may have equal values. A miss on the first needle
tests the second against the same byte, with no new read.
`nom 7.1.3` uses `*c != b'0'` and `!(*c >= b'0' && *c <= b'9')` in both
versions of `recognize_float_parts`. The generator specializes those
searches to `&str` via `as_bytes()`. A match can point inside a multibyte
character. The upper comparison uses the byte already read at this cursor.
Six `map(...).sum()` expressions read borrowed bytes with `|&e| e` or
`|e| *e`, either directly or widened to `u32` or `usize`. The compiler
requires explicit overflow checks on the extraction and preserves the
accumulator width through each checked addition.
The width boundary test adds one byte of value 1 after 16,843,009 bytes of
value 255. The first part sums to exactly `u32::MAX`. The last addition
traps for `u32` and wasm32 `usize` and returns 4,294,967,296 on 64-bit `usize`.
Four `map(...).collect()` expressions return a fresh `Vec<u8>` or `Vec<u32>`
after copying or widening each byte. The dereference expression also
appears in `smallvec 1.16.6`’s `test_insert_many` on a `SmallVec<[u8; 8]>`. All
8,352 native results use `nom::InputIter::iter_elements`, with `u32::from`
for the wider form. Wasm32 refuses a requested
allocation above `isize::MAX` bytes before reading the first element.
These checks exercise ownership of returned arrays and the size guard.
Physical allocation failure remains outside the model.
Each target gets a single 112-export extraction. The same independent
[native oracle](crate-parity/src/bin/byte-predicates.rs) supplies expected
results for host and wasm32 LLBC. Node executes the JavaScript from both.

| Receiver | Predicate families | Expressions | Comparisons per target |
| --- | --- | ---: | ---: |
| `&[u8]` | Six comparisons with a captured `u8`, byte literals, narrowing `u32` and `char` captures, ASCII membership, uppercase and lowercase | 52 | 108,576 |
| `&[u8]` | Filtered counts with direct, left-shifted and right-shifted comparisons | 6 | 12,528 |
| `&[u8]` | First matching index with literal, captured byte, two-needle and interval tests | 10 | 20,880 |
| `&[u8]` | Last matching index with literal, captured byte, two-needle and interval tests | 10 | 20,880 |
| `&[u8]` | Checked sums of copied or widened bytes | 6 | 12,528 |
| `&[u8]` | Fresh vectors of copied or widened bytes | 4 | 8,352 |
| `&str` via `as_bytes()` | Byte equality with a literal or captured `u8`, ASCII digit | 12 | 36,864 |
| `&str` via `as_bytes()` | First and last matching byte offsets with literal, captured byte, two-needle and digit interval tests | 12 | 36,864 |

Of these 257,472 comparisons per target, 14,496 use 7,248 calls to the locked
`nom 7.1.3` implementations of `FindToken`. For index results, 9,336 call
`memchr` and 9,336 call `memrchr` from `memchr 2.8.4`. The two-needle
comparisons use 10,320 calls each to `memchr2` and `memrchr2`.
Another 39,312 call
`nom`’s `InputIter::position` on the original or reversed input.
Another 24 cases combine the two emitted searches on decimal integers with
a non-digit suffix. They check the integer and unconsumed text against
both the complete and streaming `nom::number` parsers, including leading
zeros, all-zero runs and multibyte suffixes.
The expected JavaScript result is `null` or `{ value: index }`. Either
direction stops on the first hit and reports the index from the original
start. Forward traversal increments only after a miss with `index < length`.
Reverse traversal starts at the length and decrements before the read
only while the index is positive. Both fit a 32-bit `usize` even for the
largest admitted slice.
The sums use an independent weighted histogram from native
`bytecount 0.6.9` and include 48 expected `u8` overflows. The `usize`
expression matches the safe reduction after the vector spill in that
crate's `sum_x32` and `sum_x64`. The compiled expressions take slices
directly. SIMD and unchecked word loads remain outside this coverage.
The shared emitter receives composed Rust expressions. These comparisons
do not add package exports to the fixed survey. The checks also cover
TypeScript signatures, early exit with observable reads, subarrays, empty
inputs, malformed JavaScript inputs and 76 corrupted LLBC witnesses. The copied
iterator check changes just the outlives tag and requires the compiler to
reject the spelling from the other Charon revision.
The reduced extraction also compiles four needle-first searches, a sum,
a collection, both copied consumers and two other text searches in isolation.
This catches routing errors that the full module’s other exports can mask.

Separately, [crate parity](crate_parity.py) compiles the original
`bytecount 0.6.9` functions `naive_count`, `naive_count_32` and
`naive_num_chars`. The two folds are compared with native Rust’s optimized
`bytecount::count` on 279 slices and all 256 needles (142,848 comparisons).
Lengths include one below, at and one above 4, 8, 16, 32, 1020 and 2040
bytes to exercise boundaries used by the package’s dispatch and loops.
Only native Rust runs the optimized function. Another 279 comparisons
check the count of bytes outside the UTF-8 continuation range, even on
malformed input. [Adversarial controls](verify_byte_folds.py) exercise overflow,
change the shift and comparison, and corrupt dispatch, closure and
borrow evidence.

The [Lean model](../proof/ScalarIterators.lean) proves that both shared
predicate loops return the result of `List.any` or `List.all` with reads
through the first decisive byte, or the full slice on a miss. For text searches,
`ByteScan` proves that the two comparisons implement the negated interval
test and that forward and reverse scans visit the expected UTF-8 byte
prefix or suffix and return the corresponding byte offset.
For two needles, it proves that a conditional second comparison implements
Boolean disjunction, equal needles reduce to one comparison, and both
directions preserve the original byte positions and read trace.
The model also proves the order of reads,
count through the first overflow, checked byte shifts and the specialized
`naive_num_chars` predicate for a loop with stable reads. In particular,
the predicate counts non-continuation bytes. Treating the count as the
number of Unicode scalars requires valid UTF-8. The model also identifies
the safe fallback of the default `count` dispatch for lengths below 4 on
wasm32 and below 8 on x86_64. It leaves SIMD and word loads unmodeled.

The emitted iterator checks remain **differential only**. The pinned Aeneas
extraction declares slice-iterator `any`, `all` and `fold` as axioms.
It also leaves `Filter`, `Iterator::filter` and `Filter::count` opaque.
The text view and the four ASCII methods are also opaque. The `char` to
`u8` conversions currently stop extraction with `Unreachable`.
The separate `byte_empty` certificate covers the slice emptiness query
alone. None of these compositions contributes to the Lean coverage count.

## Differential character checks

[The character fixture](char_loops.rs) has 21 public functions. The
`collections` group compares each full module against native Rust on host
and wasm32 LLBC. The two targets account for 3,658 comparisons, including
panics and long strings. A fresh `chars()` iterator supports selected
`next()` and `next_back()` observations, literal and range patterns,
`if let`, and Option tests and defaults. A returned `char` is one Unicode
scalar in a JavaScript string. A returned `Option<char>` is `null` or
`{ value: string }`. The current reverse traversal scans forward to the
last scalar. The [tests](verify_char_predicates.py) also reject stale
method identities, invalid projections and changed cleanup edges.

The `crates` group compares four Oxc predicates on all 1,112,064 Unicode
scalars. It also checks the private `next_chr` helper from `syn` 2.0.119
and 3.0.10. Both locked archives must contain the same function body.
The oracle compiles the original helper. Only the isolated extraction adds
`pub`. Empty text and every scalar followed by `X` give 2,224,130 native
comparisons across both targets. This exercises one function from the two
releases. The fixed crate survey and proof counts are unchanged.

## Historical timings for the ten-program sample

On `897244af` on Apple Silicon, the expanded suite ran 50 native comparisons
per runtime. All ten emitted files matched byte-for-byte across four fresh
output directories. No composition was refused or produced a mismatch.

With prebuilt tools, two Node-only runs took 5.6 and 6.4 seconds total, and two
Node+Chromium runs took 6.7 and 6.8 seconds. One warm rerun of the smaller
suite on the same machine took 4.1 seconds (Node) and 5.5 seconds (both),
roughly 1–2 seconds less. These timings exclude installing tools or building
the emitter.

## Supplemental inventory

List the checks for six Rust sources and the generated byte predicates.
The JSON report includes each function name and any local LLBC or scalar-unit
proof registration. These read-only commands run no Rust, JavaScript or Lean
checks. Use the syntax command for execution evidence.

```sh
python3 -B tools/composition_coverage.py
python3 -B tools/composition_coverage.py --json
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" \
  --case byte_empty --case collections --case shared_closures --case shared_vectors
```

| Syntax case | Exercise | LLBC targets |
| --- | --- | --- |
| `byte_empty` | Live `any`, `all`, `position`, `rposition`, `filter(...).count()` and `map(...).sum()` compositions from [the generator](verify_byte_predicates.py) | Host and wasm32 |
| `collections` | [Character iteration and single observations](char_loops.rs) against native Rust | Host and wasm32 |
| `shared_closures` | [Closure copies](closure_copies.rs) selected by [the harness](verify_closures_shared.py) | Host |
| `shared_vectors` | [Mutable vector](cli_equivalence/mutable_vector.rs) includes [slot](cli_equivalence/mutable_slot.rs) and [field](cli_equivalence/mutable_fields.rs) cases. [Fresh loops](cli_equivalence/vector_loops.rs) share the native comparison path. | Host and wasm32 |

Node executes the emitted JS for each target against a host Rust oracle.
A separate [native driver](verify_shared_vectors.py) checks the renamed
`vector_loops.rs::plain` export on both targets, including overflow.
The inventory counts public functions once in the file
where they are declared. It does not expand `include!` or count an
additional declaration when `collections` also exercises slots and fields.

The [local proof ledger](proof_coverage.py) has its own scope. A registration
requires a successful certificate run before it can support a proof claim.
Separate commands exercise dependency comparisons, the three mask certificates
and async protocols. The last two require a prepared Lean backend. Async
proofs cover the generated synchronous task model and its emitted JavaScript.

```sh
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case crates
python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" --fixture MinimalLexical
python3 tools/verify_async.py "$AENEAS_DIR" --both-profiles --proofs --mutations
```
