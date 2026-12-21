# SHA-256 and HMAC-SHA-256 compiler comparison

Both Vetch builds call the [same unmodified RustCrypto SHA-256](../rustcrypto-sha256).
The LLBC build follows the complete dependency graph from a single Charon
extraction. The previous hybrid build translates the caller from optimized
rustc IR and uses a separate LLBC compressor. Both are synchronous JS.

## Compiler optimization results

The [iterator and word profile](WORD-PROFILE.md) measures the latest
four compiler changes against SJCL. The [earlier LLBC profile](PROFILE.md)
and [full benchmark](optimized-results.json) cover the prior three changes.
The historical measurements below are from c004a1bd before the copy,
index and iterator optimizations. Running the commands now measures the
current compiler.

## Effect of switching from hybrid to LLBC

Warm median µs per call on an Apple M1 Max. Negative changes mean faster.
Both builds process the same inputs and alternate order between batches.

| Engine | Message | Hybrid | LLBC | Change |
| --- | --- | ---: | ---: | ---: |
| Node | 32 B | 41.18 | 38.07 | -7.5% |
| Node | 1 KiB | 641.91 | 336.88 | -47.5% |
| Node | 64 KiB | 40780.50 | 18917.09 | -53.6% |
| Chromium | 32 B | 41.23 | 31.43 | -23.8% |
| Chromium | 1 KiB | 629.40 | 283.80 | -54.9% |
| Chromium | 64 KiB | 37883.33 | 15500.00 | -59.1% |

LLBC finished sooner in all 42 paired batches. The largest reduction came
at 64 KiB. On the same Chromium run, SJCL still took 12.8 µs at 1 KiB and
direct RustCrypto Wasm took 4.0 µs, compared with 283.8 µs for Vetch LLBC.

Minified Brotli transfer including the adapter changed from 7,247 to 7,889
bytes (+8.9%). Both bundles cover SHA-256 alone. This comparison changes the lowering of the entire
program, including the compression loop. It cannot isolate the cost of
the caller. The reported times exclude compilation and cold startup.

These are warm measurements on one machine using public fixtures only.
No production API, deployment, constant-time claim or side-channel assessment.

## Reproduce

This comparison builds the hybrid baseline as well as the LLBC-only example.
Use the [repository prerequisites](../../README.md#compile-your-own-crate),
including nightly-2026-11-25, Lean 4.36.0 and the pinned Aeneas bundle with
Charon 0.1.336. The measurements used Node 26.7.0. Run from the repository root.

```sh
export BUNDLE=/absolute/path/to/aeneas-bundle
rustup target add wasm32-unknown-unknown
cd examples/crypto
npm ci --ignore-scripts
npx playwright install chromium
npm run build -- "$BUNDLE"
npm test
npm run bench
```

The build runs the documented `bash tools/compile_crate.sh` path, checks the
bytes and proofs, builds native and Wasm targets, translates the RustCrypto
binary with wasm2js and measures sizes. `npm test -- --node-only` skips the browser.
`npm run bench` repeats correctness checks before writing `out/results.json`.
[Captured results](results.json) include every measured sample and file list.

Try the LLBC-only RustCrypto build after compilation.

```sh
node --input-type=module -e '
  import {sha256} from "./out/llbc.mjs";
  console.log(Buffer.from(sha256(new TextEncoder().encode("abc"))).toString("hex"));
'
```

## What ran

| Name | Computation and boundary |
| --- | --- |
| SJCL | [Stanford library](https://crypto.stanford.edu/sjcl/) npm 1.0.8, identical core sources in both engines. Only sjcl, bitArray, codecBytes, sha256 and hmac, concatenated with an ES export. Includes conversion to and from bit arrays. |
| Vetch LLBC | [digest.json](../rustcrypto-sha256/digest.json) selects the specialized LLBC graph. The [standalone module](golden/llbc.mjs) includes the entry, digest stack, public compression function and software implementation. SHA-256 only. |
| Vetch hybrid | [Entry](../rustcrypto-sha256/lib.rs) translated from optimized rustc IR by Vetch, linked to the LLBC-emitted [compressor](golden/direct.blocks.mjs). The [binding](../rustcrypto-sha256/hybrid.json) asserts the equivalence of compress256 and the soft backend. SHA-256 only. |
| Portable via Vetch | [Rust](portable/lib.rs) implements padding, schedule, rounds, digest encoding, key normalization and HMAC. Default LLBC emitter produces [portable.mjs](golden/portable.mjs) and imports [scalar.mjs](golden/scalar.mjs). [Adapter](adapters/vetch.mjs) converts Uint8Array to ordinary arrays and validates output. One u32 per byte, a match for round constants, explicit rotate shifts. |
| RustCrypto via Binaryen | [RustCrypto calls](upstream/lib.rs) → wasm32-unknown-unknown → Binaryen 123.0.0 `wasm2js -O3 --enable-bulk-memory --enable-sign-ext`. The resulting `out/rustcrypto.mjs` runs synchronously with a JS array buffer and needs no .wasm at runtime. This bypasses Vetch. |
| Portable Wasm | The same Rust as Portable via Vetch, widened inside the [Wasm wrapper](wasm/lib.rs). |
| RustCrypto Wasm | The actual binary fed into wasm2js. Both Wasm builds use release, LTO, one codegen unit, stripped, no host imports. The shared JS adapter copies key and message into memory and copies the result back. |
| Native | Same RustCrypto calls on arm64, release, measured inside the process. |
| Web Crypto | Separate asynchronous digest or raw HMAC key import plus sign, serially awaited. |

RustCrypto uses sha2 0.10.9 with `force-soft` and hmac 0.12.1, both without
default features. This controls for backend selection. Native is also the
software path. The two Vetch RustCrypto entries take a message. Other JS adapters also accept an optional key. Each returns a fresh
32-byte Uint8Array. Instantiation, file access, hex parsing and test logic stay
outside timed calls. The lab caps Wasm input at 1,000,000 bytes and keys at
256 bytes and assumes single-threaded use. The portable code copies the full
padded input and models the length as a u32 before writing the bit count.
It is a bounded, one-shot comparison.

## Checks and proof boundary

- [Fixtures](fixtures.mjs) include both [NIST worked messages](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf), a million `a` bytes from [RFC 6234](https://www.rfc-editor.org/rfc/rfc6234.html) and [RFC 4231](https://www.rfc-editor.org/rfc/rfc4231.html) cases 1, 2, 3 and 6. Fixed expected hex must also match Node crypto.
- Another 260 deterministic comparisons against Node crypto cover 26 message lengths, SHA plus nine HMAC key lengths per message. These include empty inputs, 55/56, 63/64/65, 119/120 and 127/128/129 bytes, and keys either side of 64 bytes.
- Both Vetch RustCrypto digests passed all 29 SHA cases plus the separate 268-length [digest check](../rustcrypto-sha256/check-digest.mjs) during the build. The native build and every SHA + HMAC synchronous route passed 267 cases. Node and Chromium each ran original and minified code. The harness disabled WebAssembly and fetch during JS imports and calls. Playwright fulfilled local modules in memory and rejected other requests. Both Web Crypto runs matched 241 outputs and returned DataError for the 26 empty key imports.
- [Lean](Words.lean) proves Ch, Maj and the four sigma identities on arbitrary 32-bit words. It then proves a hand-modeled round equals the [FIPS 180-4](https://csrc.nist.gov/files/pubs/fips/180-4/final/docs/fips180-4.pdf) round for arbitrary state, constant and schedule word, and checks NIST's first round for abc.
- A separate Lean IO check compares the standalone module, the two hybrid modules, the portable module and the portable runtime with [exact byte snapshots](golden). Appending one space to any file independently must fail. The snapshots pin this toolchain and may differ on other targets. These are regression checks. There is no machine-checked link from the round model to Rust, LLBC or JS evaluation, and no proof of padding, iteration, HMAC, minification, Binaryen or end-to-end correctness.

## Transfer sizes in bytes

Vetch LLBC and Vetch hybrid cover SHA only. Other rows cover SHA and HMAC.
Each includes its adapter and required runtime. Original sums separately compressed files. Minified bundles JS with
esbuild 0.25.12 for ES2022 and adds any unchanged Wasm binary as a separate
file. gzip uses level 9 and Brotli quality 11. Excludes the harness, fixtures,
declarations, compilers, source maps and browser or native runtime. The JS
translation excludes its build-time Wasm input. No full SJCL distribution is
counted.

| Route | Raw | gzip | Brotli | Min raw | Min gzip | Min Brotli |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SJCL | 17880 | 6273 | 5336 | 5225 | 2128 | 1961 |
| Portable via Vetch | 18803 | 5149 | 3602 | 7943 | 3673 | 2900 |
| Vetch hybrid | 47941 | 11916 | 7593 | 23892 | 9739 | 7247 |
| Vetch LLBC | 57138 | 12658 | 8793 | 27739 | 10045 | 7889 |
| RustCrypto via Binaryen | 131867 | 20500 | 15686 | 46750 | 14668 | 11365 |
| Portable Wasm | 22844 | 9621 | 8235 | 22533 | 9436 | 8085 |
| RustCrypto Wasm | 26130 | 9831 | 7913 | 25819 | 9646 | 7763 |

## Warm median microseconds per call

Apple M1 Max, Darwin 25.6 arm64, Node 26.7.0 and headless Chromium
149.0.7827.55. Original modules, one warm-up batch then seven timed batches,
median of batch means. In the raw results, `direct` is the previous hybrid build and `llbc` is the standalone build. For 32 B, 1 KiB and 64 KiB the synchronous batches
used 3,000, 500 and 12 calls. Web Crypto used 1,000, 500 and 100. HMAC
recreates the 32-byte key context every call. Input and output conversions
are included. Browser timer quantization, JIT state, GC and system load
limit precision. Native has no JS boundary. No cold-start measurements.

| Engine | Route | SHA 32 B | HMAC 32 B | SHA 1 KiB | HMAC 1 KiB | SHA 64 KiB | HMAC 64 KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Native | RustCrypto | 0.21 | 0.80 | 3.22 | 3.83 | 188.01 | 190.90 |
| Node | SJCL | 1.19 | 3.67 | 12.33 | 15.19 | 724.68 | 739.48 |
| Node | Portable via Vetch | 3.95 | 14.17 | 94.01 | 116.66 | 7424.26 | 7998.15 |
| Node | Vetch hybrid | 41.18 | — | 641.91 | — | 40780.50 | — |
| Node | Vetch LLBC | 38.07 | — | 336.88 | — | 18917.09 | — |
| Node | RustCrypto via Binaryen | 3.35 | 4.33 | 16.68 | 19.78 | 990.61 | 995.72 |
| Node | Portable Wasm | 0.73 | 2.92 | 8.68 | 11.62 | 497.94 | 566.32 |
| Node | RustCrypto Wasm | 0.36 | 1.07 | 3.88 | 4.64 | 230.05 | 227.09 |
| Node | Web Crypto (async) | 10.88 | 23.78 | 12.14 | 23.73 | 51.99 | 62.69 |
| Chromium | SJCL | 1.03 | 3.70 | 12.80 | 15.60 | 750.00 | 750.00 |
| Chromium | Portable via Vetch | 3.13 | 10.77 | 57.00 | 71.40 | 4716.67 | 5008.33 |
| Chromium | Vetch hybrid | 41.23 | — | 629.40 | — | 37883.33 | — |
| Chromium | Vetch LLBC | 31.43 | — | 283.80 | — | 15500.00 | — |
| Chromium | RustCrypto via Binaryen | 3.47 | 4.60 | 18.20 | 21.80 | 2316.67 | 2316.67 |
| Chromium | Portable Wasm | 0.77 | 2.97 | 8.80 | 11.80 | 508.33 | 566.67 |
| Chromium | RustCrypto Wasm | 0.37 | 1.10 | 4.00 | 4.60 | 225.00 | 233.33 |
| Chromium | Web Crypto (async) | 1.70 | 3.70 | 2.00 | 4.00 | 32.00 | 35.00 |

## Later AES and AEAD experiment

Start with [NIST AES-128 intermediate states](https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values)
for one block. This exercises fixed-size arrays and byte operations independently
of mode logic. Compare a Vetch subset, the pinned SJCL AES core and a genuine
RustCrypto software path under the same size and test rules. A one-block
match says nothing about authentication.

For authenticated encryption, [CCM](https://csrc.nist.gov/pubs/sp/800/38/c/upd1/final)
would exercise length formatting and CBC-MAC with AES. [GCM](https://csrc.nist.gov/pubs/sp/800/38/d/final)
would add a separate GHASH finite-field model and a browser Web Crypto reference.
Prefer GCM for the cross-engine comparison, CCM for a smaller arithmetic
proof after AES. Use public vector nonces, AAD, ciphertext and tags, including
empty and partial blocks. Require failure with no plaintext returned for
changed tags, AAD or ciphertext. Neither mode was implemented in this spike.

## Standard HMAC example

[The byte-only adapter](adapters/hmac-example.mjs) wraps the complete emitted
SHA-256 digest. It is a synchronous interoperability example, not a production
cryptography API. After building `out/llbc.mjs`, run
`node check-hmac-example.mjs` from this directory for two standard vectors,
padding-boundary comparisons against Node, and invalid input checks.

### Restricted SJCL compatibility

[The compatibility module](adapters/sjcl-compat.mjs) exports `sjcl` with
`codec.utf8String.toBits`, `codec.hex.fromBits`, `hash.sha256.hash` and
`new sjcl.misc.hmac(key, sjcl.hash.sha256).encrypt(message)`. It handles
strings and byte-aligned bit arrays, plus bounded finite numbers with the
legacy word-coercion semantics. Numeric inputs are not standard byte HMAC.
This is not the full SJCL API: it does not implement AES, ciphers, a random
generator, or general partial-bit arrays. The compatibility adapter is
handwritten JavaScript; its digest and block compressor are emitted by Vetch.

After installing this example’s test dependencies, compile both functions and
run the offline check from this directory:

```sh
src=../rustcrypto-sha256
bash ../../tools/compile_crate.sh "$BUNDLE" "$src" "$src/digest.json" out/llbc.mjs
bash ../../tools/compile_crate.sh "$BUNDLE" "$src" "$src/bindings.json" out/direct.blocks.mjs
node check-sjcl-compat.mjs
```
