# Compile RustCrypto SHA-256 to synchronous JavaScript

[lib.rs](lib.rs) calls `Sha256::digest(message).into()`. The crate uses
unmodified RustCrypto sha2 0.10.9 from Cargo.lock with the portable backend
selected. From the Vetch root with the [pinned toolchain](../../README.md#compile-your-own-crate)
and Node 20 or later, set `BUNDLE` to the Aeneas bundle directory and run

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/rustcrypto-sha256 \
  examples/rustcrypto-sha256/digest.json target/crypto/sha256.mjs
node examples/rustcrypto-sha256/check-llbc.mjs target/crypto/sha256.mjs
node examples/rustcrypto-sha256/check-digest.mjs target/crypto/sha256.mjs
```

```js
import { sha256 } from './target/crypto/sha256.mjs';
const digest = sha256(new TextEncoder().encode('abc')); // fresh 32-byte Uint8Array
```

Only `sha256.mjs` is needed at runtime. The compiler also writes
`sha256.llbc`, TypeScript declarations and the standard scalar runtime,
which this module does not import. No Wasm, Binaryen, LLVM IR, host hash
function or network service participates in this build or in execution.

The LLBC check re-emits the exact JS from the one saved graph, refuses
a missing public compression body and changes the upstream padding byte
to verify that it affects execution. The digest check compares 268
messages to Node's SHA-256. It includes every length from 0 through 260,
nonzero byte offsets and the million-a test vector. To also run the same
cases in Chromium with Playwright available, use

```sh
npm install --prefix target/crypto-browser --no-save --ignore-scripts playwright@1.61.1
target/crypto-browser/node_modules/.bin/playwright install chromium
NODE_PATH="$PWD/target/crypto-browser/node_modules" node examples/rustcrypto-sha256/check-digest.mjs target/crypto/sha256.mjs --browser
```

## How the full digest builds

[digest.json](digest.json) requests Charon monomorphization from
`rustcrypto_sha256::sha256`. Charon specializes the trait implementations
and includes bodies from sha2, digest, block-buffer, generic-array and
typenum. This requires concrete tuple declarations, so the invocation
omits the Aeneas preset. The Rust [LLBC emitter](../../emitter/src/mono_llbc)
follows the concrete function IDs. The emitted graph includes initialization,
buffering, bit counting, padding, truncation, output encoding, the public
`compress256` and the portable compression loop. No binding substitutes one
Rust function for another.

This opt-in mode targets the pinned Charon and trusted typed LLBC. Opaque
core operations are modeled by the emitter, including byte-slice operations,
iterator adapters, integer intrinsics and fixed-size GenericArray conversions.
It models the byte layouts used here, including MaybeUninit during array
construction. It does not model arbitrary pointer operations, unwinding,
destructor side effects or all of Rust's aliasing rules. Slice indices must
fit safe JS integers. Use ordinary, stable inputs. There is no Lean proof
of the lowering or end-to-end digest and no side-channel or security claim.

For the previous hybrid benchmark only, substitute `hybrid.json` and use
a different output basename. That mode compiles the caller from optimized
rustc LLVM IR and maps its external block call to the LLBC compressor.
Use `check-digest.mjs <output> --hybrid` for that build. The unmangled
symbol in the small Rust adapter is for this comparison only.

## Compile only the portable compressor

For the original Aeneas-preset LLBC example run

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/rustcrypto-sha256 \
  examples/rustcrypto-sha256/bindings.json target/crypto/compress.mjs
node examples/rustcrypto-sha256/check.mjs target/crypto/compress.mjs
```

Cargo resolves the original sha2 0.10.9 with force-soft and compress.
The optional `dependency_root` binding gives Charon one start path and
includes bodies from that dependency. The default LLBC emitter checks
that the selected public function has a structured body, emits its
same-crate definitions including private helpers and exports just that
entry. The original LLBC retains its dependency identities. There is no
vendored or edited copy, JS crypto host call, Wasm or Binaryen.

`compress(state, blocks)` writes back to eight u32 words. Pass a Uint32Array
or dense writable array, and an array of 64-byte Uint8Arrays or dense byte
arrays. The check uses NIST's padded abc block, then compares seven sets
of arbitrary states and blocks with native RustCrypto. It also exercises
split calls, malformed inputs and overlapping views. Use ordinary stable
JS data without proxies, concurrent writes or overridden built-ins.

The `fixed_arrays` binding enables array copy, mutable indexing and
whole-array writeback, scalar array constants and two-dimensional tables,
and slice iteration over fixed blocks. It supports a narrow iterator
combination of mutable u32 words zipped with exact byte chunks. It
requires materialized locals. Public array parameters are references to
fixed u8 or u32 arrays or shared slices of those arrays. This is an
experimental compiler extension with differential tests. There is no Lean
proof of the new lowering or the hash algorithm.

This compression-only entry point handles complete blocks. It does not call
`Sha256::digest` on the message or add any padding. The Rust adapter in
lib.rs is separate from the selected dependency root.
