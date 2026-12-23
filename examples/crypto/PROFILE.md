# Where LLBC SHA-256 spends time

This compares unmodified RustCrypto sha2 0.10.9 through Vetch's monomorphic
LLBC emitter with the pinned SJCL 1.0.8 byte adapter. All builds run
synchronous JS. The input and output are byte arrays.

## Warm medians in µs per digest

| Engine | Bytes | Baseline | + sharing | + indexing | + iterators | SJCL | Speedup vs baseline | Final / SJCL |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Node | 32 | 41.25 | 31.21 | 27.72 | 20.92 | 0.96 | 1.97× | 21.82× |
| Node | 1024 | 351.90 | 195.36 | 133.63 | 91.81 | 11.74 | 3.83× | 7.82× |
| Node | 65536 | 19120.13 | 9404.74 | 5997.26 | 4310.91 | 686.37 | 4.44× | 6.28× |
| Chromium | 32 | 36.15 | 26.15 | 23.20 | 16.95 | 0.95 | 2.13× | 17.84× |
| Chromium | 1024 | 288.00 | 153.00 | 108.25 | 78.25 | 13.00 | 3.68× | 6.02× |
| Chromium | 65536 | 15912.50 | 7787.50 | 5137.50 | 3687.50 | 762.50 | 4.32× | 4.84× |

## What changed

1. [Share read-only arrays](https://github.com/jonathanKingston/vetch/pull/376).
   The baseline spent 39.4% of sampled ticks on generated lines containing
   array clones. A separate counter recorded 11,774 zero-argument slice
   calls per warm 1 KiB digest. This includes 4,352 constant rows across
   17 blocks. Checking the effects of straight-line callees and requiring
   fresh results reduced this to 282 calls, including zero constant rows.
2. [Resolve fixed indexes](https://github.com/jonathanKingston/vetch/pull/377).
   After sharing, `$index` took 8.5% of samples. LLBC supplies fixed lengths
   and often stores constant offsets in locals. Proving the offset is
   in range removed 120 static calls. Dynamic offsets retain panic checks.
3. [Use indexed iterators](https://github.com/jonathanKingston/vetch/pull/378).
   After indexing, the zip generator alone took 13.2% of samples.
   Iterating slots and byte chunks with cursors avoids generator suspension
   on each step. The generated code still returns distinct mutable locations
   and byte views, advances left first and drops incomplete chunks.

## Remaining cost

SJCL spends 76.7% in its scalar block routine with a rolling 16-word
schedule. RustCrypto's portable backend composes four-word array operations.
The generated path still advances iterators, materializes byte views,
copies the four-byte input for `try_into`, unpacks a Result and writes
through a mutable slot. In the final profile, functions named next took
13.7%, `$tryArray` 12.4%, the slot setter 6.2% and garbage collection
3.7%. That suggests checking whether a nonescaping four-byte
conversion immediately consumed by `from_be_bytes` can be fused while
preserving length checks and observable copies. These sample shares
are approximate. A source line includes surrounding work, and a slice
call count does not measure heap allocations.

## Reproduce

Run the [comparison build](README.md#reproduce), then run
`node profile.mjs` from this directory in a Git checkout containing the
four revisions pinned in the script. It reads their exact LLBC snapshots
with `git show`. [All samples](profile.json) include the commit IDs. The
complete profiles stay in `out/*.cpuprofile` and include local paths.

* One Apple M1 Max, Node v26.7.0 and headless Chromium 149.0.7827.55.
  Rotate the order of five original modules, precheck each result against
  Node SHA-256 and consume returned bytes in the timed loops. Discard the
  first batch and report medians of seven batches of 2,000, 400 or 8 calls.
* Collect each CPU profile separately in Node for 3.5 s after a 700 ms warm-up
  on the 1 KiB workload at a requested 250 µs sampling interval. Aggregate
  self samples by function name. Instrument slice calls in a separate copy.
  No counters or CPU profiling in timings. JIT, GC and timer resolution vary.
* The independent [full benchmark](optimized-results.json) also includes
  native, Wasm, Binaryen, hybrid, portable and async Web Crypto controls.
  The final LLBC SHA-only module plus adapter measured 54,353 / 12,597 /
  8,809 bytes (raw / gzip-9 / Brotli-11), or 25,591 / 9,795 / 7,786
  after bundling and minification. The scoped SJCL adapter includes HMAC
  and measured 5,225 / 2,128 / 1,961 after minification.
