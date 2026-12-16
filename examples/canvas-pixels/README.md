# Canvas pixel round trip

The Dither and Glitch demos read an image at the canvas origin, process
RGBA bytes and write an image back. This fixture exercises that boundary
from Rust. Two synthetic pixels test clamping and half-to-even rounding.
The fixture uses Dither's integer luma weights and ink colors with a simple
threshold, then reads the result back and checks all eight bytes.

The opt-in `js_dom::canvas_pixels` API keeps the raw imports private.
The context and image types cannot be exchanged. Acquisition returns
`None` on failure and releases consume their handles. Release each owned
handle on every exit, including failed writes. There is no implicit drop
handler. Width and height are limited to 1–4096 each to bound allocations
and avoid Web IDL signed conversion. Byte offsets are unsigned and whole
pixel writes must start at a multiple of four.

The generated host uses an array expression to pass four channels to
`Uint8ClampedArray.set`. A guarded boolean `try_call` reports whether a
synchronous method returned normally, including methods returning
`undefined`. It ignores the return value and cannot detect async rejection.

## Run in Chromium

Use the pinned Lean and Rust tools, set `CHARON` to the pinned executable
and `CHROME` to Chromium. From the repository root run

```sh
set -e
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen
export VETCH_EMITTER="$PWD/emitter/target/debug/llbc-emit-js"
mkdir -p target/canvas-lean target/canvas-pixels
export LEAN_PATH="$PWD/target/canvas-lean"
for mod in ScalarEmitter ScalarBranching LlbcCheckedAdd; do
  lean -R proof -o "$LEAN_PATH/$mod.olean" "proof/$mod.lean"
done
lean --run proof/ScalarEmitMain.lean > target/canvas-pixels/scalar.mjs
cp examples/canvas-pixels/index.html target/canvas-pixels/
python3 tools/build_demo.py examples/canvas-pixels/pixels.rs target/canvas-pixels/canvas-pixels-core.mjs \
  --web-profile canvas-pixels --browser-output target/canvas-pixels/canvas-pixels-host.mjs
python3 tools/test_canvas_pixels.py "$CHROME"
```

Add `--check` to the build command to compare both generated modules.
The Chromium check serves only the fixture and its three generated modules
on loopback. The normal page reports **Printed** after checking bounds and
readback. Removing the second canvas ID produces **Could not render**.

Only the default LLBC JavaScript path is exercised. No new Lean theorem,
Wasm or bytecode implementation, image decoder, full-size performance
claim or PNG download is included. The public demos are unchanged.
