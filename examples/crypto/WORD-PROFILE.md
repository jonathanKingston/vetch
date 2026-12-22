# LLBC iterator and word conversion profile

The compiler changes sped up a 1 KiB digest by 1.77× in Node and 1.74×
in Chromium. Most of the improvement
came from reading complete pairs of word slots and byte chunks directly.
The final build beat the baseline in all 42 paired batches across sizes
and engines. SJCL still finished sooner at every size.

## Warm medians in µs per digest

Each column adds one compiler change. The first column of timings is
[the previous iterator build](https://github.com/jonathanKingston/vetch/pull/378)
remeasured alongside the four new revisions. The SJCL 1.0.8 byte adapter
uses the same input and output representation.

| Engine | Bytes | Previous | + reads | + zip | + enumerate | + writes | SJCL | Final / SJCL |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Node | 32 | 18.37 | 17.35 | 13.45 | 11.51 | 10.18 | 0.92 | 11.02× |
| Node | 1024 | 86.84 | 75.23 | 53.80 | 52.16 | 49.03 | 11.37 | 4.31× |
| Node | 65536 | 4150.64 | 3485.08 | 2417.42 | 2462.74 | 2461.57 | 666.78 | 3.69× |
| Chromium | 32 | 16.00 | 15.00 | 11.70 | 10.75 | 8.85 | 0.90 | 9.83× |
| Chromium | 1024 | 74.00 | 61.50 | 45.50 | 43.75 | 42.50 | 12.50 | 3.40× |
| Chromium | 65536 | 3600.00 | 2912.50 | 2137.50 | 2125.00 | 2125.00 | 725.00 | 2.93× |

## Where the work went

- [Checked reads](https://github.com/jonathanKingston/vetch/pull/393)
  replace an immediately consumed slice conversion, unwrap and big-endian
  decode with one checked load. On 17 blocks including padding, the count
  of `$tryArray` calls dropped from 272 to zero, and zero-argument
  `slice()` calls from 282 to 10.
- [Zipped word reads](https://github.com/jonathanKingston/vetch/pull/397)
  recognize a loop whose only successful action is that read and store.
  Advancing the two cursors directly reduced slot constructions from 466
  to 194 and chunk views from 280 to 8. The ordinary loop still handles
  exhaustion, partial tails, different widths and other iterator types.
- [Enumeration](https://github.com/jonathanKingston/vetch/pull/399)
  advances mutable slots directly through `for_each`, retaining distinct
  locations. [Output conversion](https://github.com/jonathanKingston/vetch/pull/400)
  writes each u32 into fresh storage without a DataView. These two changes
  helped 32-byte messages. The 64 KiB results show no clear further gain.
  Node's 64 KiB median rose 1.9% at the enumeration step.

Before these changes, functions named `next` and `$tryArray` together
accounted for 25.5% of warm Node CPU samples on 1 KiB. Both fell outside
the top 16. The largest remaining functions were RustCrypto's
`sha256_digest_round_x2` (14.2%), `shl` (9.7%), `add` (7.3%) and
`shr` (6.7%). Sample shares describe where the new runtime spends time.
They do not establish the speedup available from any particular next change.

The SHA-only module and adapter grew from 7,786 to 8,002 bytes minified
with Brotli-11 (+216 bytes). Final raw / gzip-9 / Brotli-11 sizes are
55,800 / 13,104 / 9,236 bytes before minification and 26,144 / 9,978 /
8,002 after bundling and minification.

## Reproduce

After the [comparison build](README.md#reproduce), run
`node profile.mjs --words` in this directory with all five commits in
your Git history. It reads the unminified snapshots, verifies each workload
against Node SHA-256, then rotates all six implementations. The
[recorded samples](words-profile.json) include commit IDs, counters,
CPU summaries and individual batch timings. Fresh results go to
`out/words-profile.json`. Running without the flag reproduces the
[earlier comparison](PROFILE.md).

One Apple M1 Max, Node 26.7.0 and headless Chromium 149.0.7827.55.
Discard one warm-up batch, then take the median of seven batches of
2,000, 400 or eight calls respectively. Counts come from separately
instrumented modules and count calls independently of heap allocations. Sample
CPU time separately in Node after 700 ms warm-up for 3.5 seconds at a
requested 250 µs interval. Engine optimization, garbage collection,
system load and timer resolution limit precision.
