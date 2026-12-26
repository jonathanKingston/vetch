# Default emitter vs shared backend: size and speed

The repository has two compilers from Charon LLBC to JavaScript: the default
emitter (`llbc-emit-js`), which builds the shipped demos, and the shared
Core IR → Oxc backend (`scalar-unit-emit llbc`). This page compares what each
produces for the same Rust sources: TodoMVC, the counter and the Markdown
scanner.

**Summary.** Both backends' TodoMVC and counter builds pass the same browser tests,
and you can ship the shared build today with `JS_BACKEND=shared`. Its default
profile is still clearly behind. TodoMVC is 1.5× larger after minifying and gzip,
and 1.3–1.9× slower on interactive steps. The scanner is about 27× slower.
The opt-in `compact-control` profile closes the speed gap: it writes loops
and joins as structured `while` and labelled blocks, so the scanner matches
the default emitter and TodoMVC's add and toggle steps are as fast or faster.
Startup and route changes stay about 10–15% slower. TodoMVC is still 1.32×
larger after minifying and gzip. The no-flag build selects the shared
counter only. Production TodoMVC and the scanner still use the legacy
emitter. The legacy benchmark row reads retained legacy bytes, not the
installed counter. See
[roadmap.md](roadmap.md).

## Results

Measured on 14 December 2026 with the structured compact-control lowering
(`crates/backend-js/src/reloop.rs`), with the pinned Chrome for Testing
131.0.6778.85, headless, on a 4-core 2.3 GHz Xeon VM. Each value is the median of
25 rounds, after one warm-up round. The variants alternate, and each round
runs in a fresh tab. Compare the ratios, not the absolute times, which change
with the machine.

- **default**: the default emitter's `dist/` modules.
- **shared**: the shared backend's default profile. It is what CI builds,
  checks and replays in the browser: the revised two-root TodoMVC from
  `tools/verify_revised_app.mjs`, `dist/counter-shared-llbc.mjs` and the
  checked scanner `scanner-unit-llbc.mjs`.
- **compact**: the same sources and roots, built by `scalar-unit-emit` with
  `--features backend-js/compact-control` ([COMPACT-CONTROL.md](../crates/backend-js/COMPACT-CONTROL.md)).
  Its TodoMVC passed `browser/todo/test.html`, the ABI differential
  `abi/test.html` and the isolated renderer comparison locally. CI does not
  run those checks for this profile yet.

### Bytes

Each module is bundled with its runtime imports (esbuild, ESM, ES2024).
"min" adds `--minify`. Gzip is level 9. `todo-app.mjs` includes the
`js-dom` runtime and Web IDL dispatch, which are identical in all three builds.

| Module | Measure | default | shared | compact |
|---|---|---:|---:|---:|
| TodoMVC `todo-app.mjs` | raw | 103,153 | 419,246 | 255,350 |
| | gzip | 19,747 | 54,659 | 39,636 |
| | minified | 42,117 | 99,082 | 71,026 |
| | minified + gzip | **12,544** | **18,884** (1.51×) | **16,510** (1.32×) |
| Counter `counter.mjs` | raw | 1,437 | 3,966 | 2,939 |
| | minified + gzip | 388 | 397 | 341 |
| Scanner `scanner.mjs` | raw | 1,176 | 19,852 | 1,709 |
| | minified + gzip | 355 | 758 | 437 |

Before the structured lowering, compact TodoMVC was 307,037 raw and 18,147
minified + gzip (1.45×).

### Chromium timings

The TodoMVC steps drive the unchanged `browser/todo/index.html` through
the DOM, as a user would. Each timed step includes the style and layout it
causes. The page starts with 100 todos and empty storage.

| Step (ms, median of 25) | default | shared | compact | compact, before |
|---|---:|---:|---:|---:|
| Load and mount, empty storage | 18.1 | 22.1 (1.22×) | 20.9 (1.15×) | 21.2 (1.17×) |
| Add 100 todos (form submit) | 59.0 | 119.7 (2.03×) | 56.7 (0.96×) | 72.2 (1.22×) |
| Toggle each of 100 | 78.2 | 113.1 (1.45×) | 62.4 (0.80×) | 70.9 (0.91×) |
| 30 filter route changes (hashchange) | 76.6 | 85.4 (1.11×) | 83.5 (1.09×) | 82.6 (1.08×) |
| Toggle all, twice | 2.9 | 3.7 | 2.4 | 2.7 |
| Load and render 100 saved todos | 22.3 | 32.8 (1.47×) | 24.4 (1.09×) | 28.0 (1.26×) |
| Clear 100 completed | 1.3 | 1.3 | 1.4 | 1.2 |
| **Scanner throughput** (MiB/s, 1 MiB in 64 KiB chunks) | **416** | **13** (0.03×) | **396** (0.95×) | **399** (0.96×) |

"compact, before" is the same profile before the structured lowering, which
kept nested loops as state machines and split joins into block functions.

## Why the shared output is bigger and slower

These figures come from the same local build. They use per-function esbuild
minification of `todo-dom.mjs` and Chromium CPU profiles of the TodoMVC
benchmark (5 runs of 200 todos after a warm-up, sampled every 50 µs).

### 1. Loops become state machines with packed live values (speed)

The default profile lowers every loop through cyclic Core dispatch:
`while (true)`, then a chain of `if (state === k)` tests (277 in TodoMVC,
in descending order, with no `switch`). Each transition copies every live
value into a new array and unpacks it in the next state (1,729 `x =
incoming[i]` lines):

```js
$s2440_incoming = [$s2442_argument, $s2443_argument, /* … 9 values */];
$s2439_state = 17;
continue;
```

The scanner takes several transitions per input byte, so it allocates several
arrays per byte. That accounts for nearly all of the 27× slowdown:
compact-control turns the loop back into `while`, and the scanner then
runs at the default emitter's speed. In the
TodoMVC profile, garbage collection takes 382 ms in the shared build against
150 ms in the default and 163 ms in the earlier compact build.

Compact-control now structures every reducible function. Loop headers become
labelled `while (true)` loops, joins become labelled blocks left by `break`,
and carried values live in `let` slots (see
[COMPACT-CONTROL.md](../crates/backend-js/COMPACT-CONTROL.md)). Before this,
nested loops such as `json::encode_number` stayed state machines with
forwarding-only states, and joins and payload matches called separate
block functions. In the earlier profile, the shared build spent 2.7 s of
7.9 s in generated kernels and blocks, the default emitter 0.7 s plus 1.3 s in
its `split`/`join` replace helper, and compact 1.2 s. Flattening the nested
loops alone gave about 3–9% on the TodoMVC steps (40 alternating rounds).
Removing the block function calls gave the rest.

### 2. Helpers are copied, not shared (size)

Each compiled root and host call site gets its own copy of the helpers it
uses. Before minifying, identical function bodies make up 28.7 KB of the
shared module's 96.8 KB (per-function minified):

| Helper | Copies | Distinct |
|---|---:|---:|
| `onEvent` (callback trampoline) | 7 | 1 |
| `checkedResult` (host `Result` decoder) | 13 | 4 |
| `checkedAddU32` | 15 | 1 |
| `recordCopy` / `recordObject` | 16 / 16 | 5 / 10 |
| identical `block` / `kernel` bodies | 320 / 96 | 223 / 73 |

Deduplicating them shrinks the minified `todo-dom.mjs` from 82.4 KB to
60.3 KB, but gzip only from 13.3 KB to 12.3 KB, because gzip already
compresses repeats well. Sharing helpers mostly helps parse time and raw size.
It is not what closes the transfer-size gap.

### 3. The per-function code is larger (gzip size)

After deduplication, the remaining gzip gap (12.3 KB vs 7.4 KB for
`todo-dom.mjs`) comes from how each function is written:

- **Basic blocks become functions.** There are 320 `block` functions in the
  shared default, each called with its live values. Compact now has none:
  like the default emitter, it writes structured `if`/`while` code with
  labelled `break`/`continue`.
- **Single static assignment copies remain.** 399 `const a = b;` copies in the
  shared build and 434 in compact. Minifiers do not remove them. Compact also
  copies loop-invariant values into each inner loop's slots.
- **Results and options use tuples.** Branches pass `[true, value]` and
  `[false, error]` arrays. Every host `Result` is checked again with
  `checkedResult`: object shape, own-key count, tag, and `isWellFormed()` on
  strings, which is O(length). It is then repacked into a tuple, although
  `dom-checked.mjs` already enforces the same contract. The default emitter
  only tests `Object.hasOwn(result, "ok")` on the guarded value.

### 4. Shared by both backends: the demo's own JSON save

The largest single cost in the TodoMVC timings comes from the Rust demo, not
from either backend. `save()` re-encodes the whole snapshot after every
change. `json::encode_text` makes 34 full-string `replace` passes per title,
and `encode_number` builds digits by repeated subtraction. With 200 todos,
the default emitter spends 23% of all profiled time in its `replace` helper.
This makes add and toggle O(n²) in both builds. It inflates the absolute
numbers, but not the comparison.

### What would close the gap

1. Done for compact-control: loops and joins are structured `while` and
   labelled blocks with `let` locals. Next, stop carrying loop-invariant
   values through inner loop slots.
2. Emit each helper once per module and key it by its type: decoders, checked
   arithmetic, record copiers and the event trampoline.
3. Trust the `dom-checked.mjs` guard for host results and branch on the
   object directly instead of repacking it into a tuple. This removes the
   per-call re-validation and allocation.
4. Propagate single-assignment copies, and inline blocks with one predecessor.
   Compact forwarding already does part of this.
5. Separately, make the demo's JSON encoder single-pass. That would speed up
   both builds.

## Shipping the shared build

```sh
JS_BACKEND=shared bash tools/build.sh ../aeneas-bundle
```

This runs the same build and checks as the default. At the end it puts the
shared backend's `todo-dom.mjs`, `todo-dom.d.mts`, `todo-app.mjs`,
`counter.mjs` and `counter.d.mts` in `dist/`, and the default emitter's
copies in `dist/default/`. The rest of `dist/` is unchanged: runtime, DOM
bindings, scanner and the other counter variants. `browser/todo/` and
`browser/index.html` then serve the shared modules. `tools/verify.py` checks
the default build: the default emitter's output stays the differential
oracle, and CI already runs the shared modules through these checks:

- `browser/todo/test.html` and the revised app's `abi/test.html`, which
  compares the shared and default modules call by call.
- The counter page (`tools/verify_shared_counter.py`) and the Lean
  translation validation of `counter-shared-llbc.mjs`.

## Reproduce

`tools/verify.py` runs the default-vs-shared comparison after the browser
checks, with 7 rounds. It writes `target/bench/report.{json,md}`, which CI
uploads with the other receipts and adds to the job summary. The comparison
has no pass/fail thresholds. To run it yourself, put the modules in one
folder per variant. Each folder needs `todo-app.mjs` and `scanner.mjs`, plus
the modules they import, and optionally `counter.mjs`. Then run:

```sh
node tools/bench/run.mjs --chrome "$CHROME" --rounds 15 \
  --variant default=path/to/default --variant shared=path/to/shared \
  [--variant compact=path/to/compact] --json report.json --markdown report.md
```

To build the compact variant, build the emitter with
`cargo build --manifest-path emitter/Cargo.toml --features backend-js/compact-control --target-dir target/compact`.
Then rerun `tools/verify_revised_app.mjs` with that `scalar-unit-emit`, and
emit `scanner-scalar-unit.json` and `shared-llbc-counter.json` with it.
