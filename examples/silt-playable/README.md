# Silt Relay station puzzle

Repair and tune three relays, then find the lift. This is a simplified
JavaScript adaptation. Vetch emits the controller and Canvas drawing code
from Rust and generates the browser adapter from `bindings.json`.

Walk with W/S and turn with A/D, or use the arrow keys. The touch buttons
perform the same actions. When you reach a relay, press F or Repair to
raise the spanner, then E or Use to tune it. Use the lift after all three
relays turn green. Restart clears the station and closes the map.

M or Map toggles a floor plan drawn from the same tiles used for collision.
The white line follows your heading. Hollow amber means damaged, solid
amber means repaired, and green means tuned. The outlined lift turns green
when all three relays are tuned.

The puzzle uses discrete steps, a fixed water level and immediate tuning.
It omits the original timed flood, air and refuge simulation, creature
and projectile encounters, continuous controls and sound. This example
does not replace the older Wasm route or require its assets.

## Build locally

From the repository root, set `CHARON` to the pinned Charon executable.
Build into a fresh local directory.

```sh
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen
export VETCH_EMITTER="$PWD/emitter/target/debug/llbc-emit-js"
export VETCH_BROWSER_BINDGEN="$PWD/emitter/target/debug/browser-host-bindgen"
out=$(mktemp -d)
sh examples/silt-playable/build.sh "$out"
```

Adjust the executable paths if using a custom Cargo target directory.
Serve the directory over local HTTP to play. The four outputs are
`index.html`, `style.css`, `stage-core.mjs` and `stage-host.mjs`. Keep the
generated modules outside the source tree.

## Check the playable route

With the same build variables, Node 24, Playwright and its Chromium and
WebKit binaries installed, run the opt-in test from the repository root.

```sh
npm --prefix tools/deploy-smoke ci --ignore-scripts
(cd tools/deploy-smoke && npx playwright install chromium webkit)
node tools/deploy-smoke/silt.mjs
```

The test builds a temporary route, intercepts requests to serve only the
four local files, and plays through to escape and restart with keyboard and
emulated touch on both engines. It compares each step with the native Rust
controller using an in-memory host. It checks movement, heading, relay
state, status, map and spanner feedback, and Canvas fill counts. This
checks the adaptation independently of the original game's simulation.
