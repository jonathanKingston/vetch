# Observations at the two opt-in boundaries

The full gate runs the observation replay on each fresh explicit unit comparison. For a focused repeat from the repository
root, use the same comparison directory as `verify_explicit_units` in
`tools/verify.py`. Run the trace check after both standalone and payload pairs
have been compared to their independent re-emissions.

```sh
node tools/verify_observable_views.mjs "$retirement/comparison" "$retirement/observations-repeat.json"
```

The Node driver imports `todo`, `todo_json_fixture` and `payload_enum` from the
`.old.mjs` and `.explicit.mjs` pairs. It checks export sets and records hashes
of each pair, the declarations and the reference runtime in a new receipt.
It never chooses a fallback. Retain the separate pinned source, byte, native,
Core, strict TypeScript, refusal, scanner and browser gates. The standalone
JSON fixture exercises Rust storage code without a DOM or browser callbacks.

## Saved replay against the round-2 inputs

The live driver matched 78 model and 84 JSON schedules. The two replays
also injected a sentinel at 4,237 and 4,548 individual observation points.
Each module passed 23 cleanup and failed-write cases. The twelve owned
schedules below and in `tools/observable_views/payload.mjs` check each
emitter's result independently where the contracts differ.

The exact saved byte pins live in `tools/llbc_standalone.mjs` and
`tools/shared_payload_bytes.json`. The standalone `--saved` replay and the
[payload receipt](shared-payloads.md) check them separately from the
trace driver. All five full declaration files and all successful single
declarations matched the round-2 sample. Both ordinary `new_model`
outputs stayed identical and the live-only request for each constructor
still refused without output.

| Explicit module | JS bytes before → after | Single-root JS changes |
| --- | ---: | --- |
| Todo | 77,002 → 81,045 | All seven live roots |
| Todo JSON | 247,808 → 251,923 | The same seven plus encode |
| Payload enums | 49,348 → 49,366 | event, score |
| Result | 35,154 → 35,172 | span, guarded, describe |
| TryFrom | 5,982 → 5,982 | None |

The generic payload codec emits decoders even for records used only in
outputs. This accounts for the Result byte change. The affected functions
retain their primitive argument checks. The observation driver does not
measure bundle size, browser behavior or runtime performance.

## Live records

The standalone route uses explicit external and wire views with no imports.
This check applies to the existing non-unit entry shapes. Imported wire hosts,
unit-returning handlers and private vectors retain their existing targets.
No host capability, public type, default or new source pattern is added.

* Compare ordered traps and writes, the returned value or panic, and the
  state of the original backing records. Every instrumented access is also
  a separate replay with an injected exception. Each replay checks the
  prefix, exact thrown object and surviving writes. Caller code can reenter
  the module. Changing valid values need no stability assumption.
* Preserve the three integer guard observations in order. Each observation
  must itself be a u32. A changed getter can no longer make 4294967296 pass
  the lower bound or -1 pass the upper bound. A conversion hook returned
  on the second read of a bulk update used to run before the write.
  Each invalid observation now fails with `TypeError("Invalid Rust value")`.
* Check a freshly captured array with `Array.isArray`. A plain object with
  `0`, `length` and `push` after an initially empty array could previously
  receive an edit or append. Each compiler-generated loop or index test
  observes length once and requires a nonnegative safe integer within
  target usize. A proxy can report 2³² on the saved 64-bit inputs. Invalid
  lengths raise the same structural TypeError before numeric comparison.
  A throwing length getter still propagates its exception. Revoked proxies
  are outside the array contract. The second capture then throws the
  engine's TypeError for `IsArray` where legacy attempted `get`. The test
  compares each message with that operation on the same engine.
* Fields with a checked addition on a writable standalone receiver have
  live u32 checks on their reads. For append, observations four through six
  of `next_id` supply the limit test, row identifier and increment operand.
  The fifth could previously publish an object. The sixth could invoke
  its conversion method. A bad read now raises
  `RangeError("Expected a Rust u32")`. A sixth-read failure retains the
  append and skips counter writeback. A valid maximum on that read still
  gives the source overflow panic.
* Detached output validation retains the existing staging order. If
  `tasks` returns an empty array at admission and later a row with an
  object title, legacy `view` and `snapshot` expose it. The shared
  projection rejects it. A late object identifier in `restore` or
  `encode` can trigger legacy conversion. The wire route checks that
  observation before arithmetic. A later row's throwing getter preempts a
  staged projection error. A wire read must check its text
  before calling any string operation. Legacy can invoke a malformed
  title's own `replace` or `split` method. Retain the wire refusal here.
* The existing opaque external comparisons remain separate. A late
  string `"1"` is unequal to numeric identifier 1. A late non-boolean
  can participate in the existing raw truthiness or strict-equality
  effect. These operations confer no typed fact or authority to coerce a
  value into owned data. Changing these semantics would require review
  of the external effect contract and the existing live tests.
* A call to an observed `push` or `splice` is still an ordinary method
  call with the original receiver. Its implementation can run arbitrary
  code, including its own length conversions. Do not pre-read a length or
  substitute an intrinsic. A throwing accessor on a removal result can
  follow a committed splice. The caller's nonthrowing finally, subsequent
  retry and prior detached snapshots are checked. The tests assume normal
  realm intrinsics and compare engine-generated diagnostics on one VM.

## Owned values and a decision for integration

The [owned payload contract](shared-payloads.md) captures each field once per
argument occurrence in schema order. Passing a frozen object twice is valid.
Each occurrence is validated independently. Structural errors, including a
bad boolean inside `Draw`, use `Invalid Rust value`. The top-level boolean
argument keeps `Expected a Rust bool`. Neither guard converts the value.

The tests pin these **differences** for review. The example is
`perimeter({ $tag: "Circle", _0: 7 })` with
the indicated observation replaced. First-read exceptions still propagate
by identity and prevent the next argument from being touched.

| Observation | Legacy | Owned |
| --- | --- | --- |
| Stable logging proxy | Four radius reads, result 14 | One radius read, result 14 |
| Successive radii 1, 2, 3, 4 | 8 | 2 |
| Throw on second radius read | Original token | 14 |
| Return an object on the second read | Conversion hook can throw | No second read |
| Second tag reads Empty | 0 | 14 |
| `pair(s,s)` with increasing radius | 15 from reads seven and eight | 3 from reads one and two |
| Reading argument two changes the first radius to 10 and returns 2 | 12 | 9 |

A shape-valid input can still expose the difference through a proxy, even
when its values never change. Default integration needs a decision whether
public callers may rely on those repeated reads. Keeping the owned adapter
requires accepting the single-capture contract. The separate
[live payload entry](llbc-live-payloads.md) now preserves the repeated
observations on valid values and checks each read before using it.
It leaves this owned comparison and the standalone views in place.

## Evidence boundary

A hand-written Lean model of these stateful reads (`proof/LlbcObservableViews.lean`)
was removed in the December 2026 proof cleanup because it was not tied to the Rust source, LLBC or emitted JavaScript; it is in git history. The finite trace checks are the evidence here.
