# Dirty CSV inspector

Open the [static page](index.html) over HTTP. From the repository root run

```sh
python3 -m http.server 8765 --bind 127.0.0.1 --directory browser/dirty-csv
```

Visit [the inspector](http://127.0.0.1:8765/). No build is needed. The server must
serve ES modules as JavaScript and Wasm as `application/wasm`. Choose a backend,
open a local UTF-8 file (up to 256 KiB) or use the synthetic coffee lots.
Click a diagnostic to jump to its record. Compare runs a second parser on the
same bytes. Switching the selector shows its actual preview and diagnostics.
Expand **Rust scanner** for the compiled source and **Benchmarks** for the
receipt and links to the timed workload.

The page reads files in memory, sends bytes to a local module worker and
renders text nodes. No upload, remote scripts, persistence or analytics.
The cap bounds a full-file read and full result materialization. The preview
paginates 12 records at a time, shows at most 24 fields and clips long cells
after 200 JS string units. Missing fields display as a dash. Counts cover all
records. Only the first 100 issues get jump buttons.

## What runs

- [csv.rs](csv.rs) is the scanner. Both the repository's default LLBC emitter
  (with [scanner bindings](../../scanner-bindings.json)) and the experimental
  encoder consume the **same Charon file**. The emitted module needs no separate
  scalar import for this function. [Direct Wasm](wasm.rs) wraps the same function
  with a 4 KiB input buffer and packs each event into a word.
- The encoder and interpreters come from [draft #328 at 62c16beb](https://github.com/jonathanKingston/rust-js-verified-emitter/tree/62c16beb92b83f68c9924c5bb05eff1d684e1c0a/experiments/shared-bytecode).
  The build extracts that revision and its Rust dependencies under ignored
  `work/pin`, using its lockfile and a separate target directory. Both VMs
  execute [the same 128-byte program](assets/csv.bin). Only trusted compiler
  output is loaded as code. The Wasm VM copies the chunk on each event call,
  while direct Wasm copies once per chunk. These costs remain in the timings.
- [Shared JS](fields.mjs) drives all four scanners, handles EOF, decodes fields,
  removes balanced quotes, unescapes doubled quotes and builds the report.
  [Native Rust](native.rs) supplies an event trace to the same driver for tests.
  This is a comparison of scanner backends within one application.
- [Papa Parse 5.5.3](https://www.npmjs.com/package/papaparse/v/5.5.3) is a
  separate general-purpose reference. The [adapter](reference.mjs) bundles the
  package main entry from [the lockfile](package-lock.json) with the same
  esbuild version and minification settings. It includes library capabilities
  outside this task. Comparing this bundle cannot isolate a language effect.

## Observable contract

[Normalization and reporting](contract.mjs) are common. Decode strict UTF-8
in chunks, consume one initial BOM, preserve subsequent U+FEFF and normalize
CRLF to LF everywhere, including quoted data. Bare CR is data. The Rust paths
scan normalized UTF-8 in chunks and retain state between calls. Papa receives
the joined normalized string in one call. This tests split input and scanner
continuation, without claiming incremental Papa parsing or streaming file I/O.

Comma delimiter, double quote for quoting and escaping, LF terminator, no
comments, trimming, type conversion or empty-line skipping. Empty input gives
zero rows. A final LF closes a record without adding a phantom row. Interior
blank lines yield one empty field. Papa uses `header: false` and `fastMode: false`.
The adapter drops its extra terminal empty record when present. Header/object
mode's field mismatch errors do not enter this comparison.

Compare complete row arrays separately from ordered diagnostics. Record 1
is data and sets the width. A width diagnostic includes expected and actual
field counts. Quote diagnostics carry a code and a one-based logical record.
No byte or UTF-16 offsets are compared. The Rust policy reports the first
quote problem per field, retains its raw spelling after newline normalization
and resumes at the next delimiter or LF. A still-open quote consumes through EOF.

| Synthetic case | Rust policy | Papa Parse 5.5.3 |
| --- | --- | --- |
| Short or long row | Shared width check | Same cells and width issue |
| `x"y` in bare field | Keep text, report StrayQuote | Same cells, no issue |
| Space after closing quote before comma | Keep raw field, InvalidQuotes | Drop space and outer quotes, no issue |
| Unclosed quoted field | Retain opening quote, MissingQuotes | Drop opening quote, MissingQuotes |
| `"a"b` followed by another record | Retain raw field, InvalidQuotes, resume | Joins records, InvalidQuotes and MissingQuotes |
| Coffee lots | 11 rows, flags 4, 6, 7, 10 | 10 rows, flags 4, 6, 10 with two issues on 10 |

[Cases](cases.mjs) and [checks](test.mjs) assert the expected differences.
Neither implementation defines the correct recovery for malformed CSV.

## Recorded run

[Machine-readable receipt](receipt.json) includes asset hashes, compressed
body sizes per response, observed request lists, workload and output hashes,
environment and timing samples. All inputs are synthetic. The [fixed workload](inputs.mjs)
is 14,788 bytes with quotes, escaped quotes, embedded newlines, UTF-8 and
ragged rows. Every timed worker result matched all 769 arrays and 256 width
issues. Quote recovery differences are tested separately.

Each size triple is **raw / gzip level 9 / Brotli quality 11**, in bytes.

### Same Rust scanner

| Delivery | Cold page | Cold worker including backend | Cached marginal | Page ms | Worker ms | Warm MiB/s |
| --- | --- | --- | --- | ---: | ---: | ---: |
| Emitted JS | 16191 / 7540 / 6449 | 1835 / 1167 / 1036 | 1676 / 1022 / 916 | 53.4 | 7.4 | 17.63 |
| Direct Wasm | 16217 / 7631 / 6548 | 1861 / 1258 / 1135 | 1702 / 1113 / 1015 | 53.1 | 9.1 | 17.63 |
| JS VM | 18773 / 9015 / 7818 | 4417 / 2642 / 2405 | 1525 / 1014 / 919 | 59.5 | 13.0 | 8.30 |
| Wasm VM | 19853 / 9652 / 8461 | 5497 / 3279 / 3048 | 1527 / 1014 / 921 | 61.3 | 12.6 | 8.30 |

### Library reference

| Delivery | Cold page | Cold worker including backend | Cached marginal | Page ms | Worker ms | Warm MiB/s |
| --- | --- | --- | --- | ---: | ---: | ---: |
| Papa Parse | 35221 / 14305 / 12614 | 20865 / 7932 / 7201 | 20706 / 7787 / 7081 | 54.6 | 7.5 | 23.50 |

Emitted JS had the smallest cold transfer here. The two VMs saved just eight
gzip bytes each against emitted JS with a cached runtime. Papa had the highest
warm throughput on this input.

[Browser driver](browser.mjs) uses Chromium 149.0.7827.55 on Apple M1 Max,
Darwin 25.6.0 arm64, Node 24.22.1, gzip loopback HTTP. The build strips HTML
indentation, minifies JS and CSS, optimizes Wasm for size and serves separate
responses. Cold page includes HTML, CSS, UI, worker, adapters, loaders,
runtime and program as fetched. Cold worker is the subset requested from a
blank harness. Cached marginal assumes an existing shell, worker module and
any reusable VM runtime (including its Wasm). It charges the full CSV driver,
entry, program and any direct Wasm or Papa library. The driver primes those
runtime files, runs a new worker and checks server requests. A literal repeat
with every response fresh in cache would require zero body bytes. Headers,
TLS, optional comparison, source and receipt panels are excluded.

Five fresh contexts per route and measurement, rotating order in one browser.
Page median runs from navigation through preview DOM creation, before any
paint guarantee. Worker median runs from worker creation to receiving the
complete result, including messaging. After four additional warmups per
worker, divide original input MiB by median elapsed seconds over 155 warm
round trips. Validation happens outside each interval. Small samples, timer
resolution and local load limit precision. No WAN or cross-device inference.

## Replay

Start with this branch (base `09905f641209c2dae30dbc1c5085dda7802e3bd2`).
Use the repository Rust nightly 2026-11-25 with rustc-dev, rust-src and
wasm32-unknown-unknown. Put [Charon 0.1.336 from the pinned bundle](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.06-7d2dc39)
and [Binaryen 134.a](https://github.com/WebAssembly/binaryen/releases/tag/version_134.a)
on PATH. The script fetches the exact experimental commit from origin if absent.
Use the recorded Node version for matching compression. From the repository root

```sh
npm ci --prefix browser/dirty-csv
browser/dirty-csv/node_modules/.bin/playwright install chromium --only-shell
bash browser/dirty-csv/replay.sh
```

The default reruns timings and checks the committed artifact sizes, hashes,
request sets and output hash. To intentionally replace the receipt pass
`--record` and update the tables. Edit `page.html`, top-level JS, CSS and Rust
sources, then regenerate `index.html` and `assets/` with the replay.

90 trials cover 15 cases at chunk sizes 1, 2, 3, 7, 31 and 4096, including
CRLF, doubled quotes and multibyte splits. 45,237 native events were checked
on each Rust route plus complete outputs, invalid UTF-8 rejection and pinned
reference recovery. Desktop and 375 × 812 touch emulation exercise file
selection, sample reset, backend selection, comparison, jumps, pagination,
text rendering, file errors, Rust source and results. These finite tests cover
Chromium only. No formal proof was checked for this scanner or the VMs.

Demo and synthetic inputs follow the [repository license](../../LICENSE).
The bundled Papa Parse distribution is [MIT licensed](PapaParse-LICENSE.txt),
copyright Matthew Holt.
