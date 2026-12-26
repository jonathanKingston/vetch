# Deployment smoke checks

Run these opt-in commands from the repository root with Node 24. The dependency
lock and test commands are local to this directory. The separate read-only
origin workflow leaves the compiler merge gate and deployment settings alone.

```sh
npm --prefix tools/deploy-smoke ci --ignore-scripts
(cd tools/deploy-smoke && npx playwright install chromium)
npm --prefix tools/deploy-smoke run site -- /absolute/path/to/site-dist
```

Supply the final **static site** after assembly and minification. It contains
`index.html`, `sizes/`, the demo directories, `vendor/` and its own `dist/`.
The compiler checkout alone does not contain the full demo packager. The
compiler's `dist/` alone fails this check. The harness serves the actual input
read-only on loopback at both the custom-domain root `/` and the Pages project
path `/vetch/`. This exercises relative paths locally. It does not qualify a
deployed domain, CDN policy or release.

Each click starts with a fresh browser context. The test opens the real
homepage, size index, expanded tables and CSV benchmark panel, including
duplicate links. It checks the label, relative destination, navigation,
selected control where present, and a visible result after input. It compares
the origin's engine requests (including workers, bytecode and every Wasm
file) against an independent inventory. The particle UI always loads
`particles/ui.wasm`. Only direct Wasm can load `particles/particles.wasm`.
The decimal parser's default comparison deliberately runs all four engines.
Missing engines, unexpected requests for other kernels, HTTP errors, page
errors, missing links and unimplemented interactions fail. Size and speed
have no pass threshold.

## Network regression

Use the default `site` inventory for the gallery with per-demo size cards
and Streaming Markdown. Use `--pages` for the public layout with the central
size matrix. Both inventories check duplicates and unavailable entries.
Neither accepts the other layout as a fallback. To reproduce the Pages run
use a checkout with an up-to-date `origin/gh-pages` ref.

```sh
pages=$(mktemp -d)
git archive origin/gh-pages | tar -x -C "$pages"
npm --prefix tools/deploy-smoke run site -- "$pages" --pages
```

Run the following against either static bundle.

```sh
npm --prefix tools/deploy-smoke test
npm --prefix tools/deploy-smoke run network -- /absolute/path/to/site-dist
```

Both commands that browse site assets install Playwright context request
listeners and routing before the first navigation. A request to another
origin is logged, aborted and fails the run. WebSockets have a separate
route guard. Service workers are disabled. The same rule applies to vendored
references, popups, automatic document navigations and observable dedicated
worker traffic. The page also reports attempts blocked by CSP before an HTTP
request exists. External source and licence anchors are allowed to exist.
No test follows them. The control for a deliberate user click cancels the
navigation locally. A navigation request alone never proves user intent.

The `network` command visits every static index on both mounts, checks for
a connection policy that allows only the page's own origin or nothing,
performs the listed demo actions and switches engines in place, including
the CSV and Markdown worker implementations.
The root mount uses the desktop viewport. The project mount uses 375 × 812
CSS pixels and checks for horizontal document overflow. Each selector is
tested from a fresh default load with each alternative, except for the decimal
parser where all builds start loaded and the test switches to the Wasm VM.
Each switch observes the selected input, newly requested engine where
applicable, and visible interaction result. It observes another 500 ms after
the action. For the same input and viewport, it compares CSV cells, rendered
Markdown, Life and point brush canvases, exported Glitch and Dither PNGs,
and each sound demo’s filtered waveform across its engines. Image tests
also reject corrupt uploads and check that the rendered image survives.
This is a bounded Chromium check. It makes no assumptions about
worker response headers. The test uses two loopback origins to prove a page
fetch and an independent worker fetch are blocked before the second server
receives anything, and also checks rejection by a page CSP.

`.github/workflows/deployment-origin.yml` runs the controls, network check
and Pages link inventory against a separate checkout of `gh-pages` on manual
dispatch and PRs touching this harness. It never deploys. Run against freshly packaged assets
before publishing as well. The warm-cache replay below deliberately omits
routing because Playwright routing disables the HTTP cache.

## Coverage

The command prints a four-column matrix for both mounts together. “Exercised”
means the interaction ran. “Experimental” records a working comparison with
a remaining production parity gap. “Not built” records missing support.
An unverified enabled mode always fails. Add `--require-parity` after the
site path to also fail on experimental or unavailable cells. That stricter
check currently fails by design. The shared bytecode interpreter work is
experimental across these demos.

| Demo | Emitted JS | Direct Wasm | JS VM | Wasm VM | Required action |
| --- | --- | --- | --- | --- | --- |
| Counter | Yes | Yes | Experimental | Experimental | Increment and decrement |
| TodoMVC, both entries | Yes | Yes | Not built | Not built | Submit a task |
| Heading scanner | Yes | Yes | Experimental | Experimental | Scan one marker |
| Decimal parser | Experimental | Yes | Experimental | Experimental | Parse 12.34 |
| CI explorer | Yes | Yes | Experimental | Experimental | Filter out all groups |
| CI report model | Not built | Yes | Not built | Not built | Filter out all groups |
| Life | Yes | Yes | Experimental | Experimental | Step a blinker twice |
| CommonMark lab | Experimental | Experimental | Experimental | Experimental | Render an escaped heading and list |
| CSV inspector | Experimental | Experimental | Experimental | Experimental | Parse quoted UTF-8 fields |
| Glitch art | Yes | Yes | Experimental | Experimental | Change preset, import and save PNG |
| Dither | Yes | Yes | Experimental | Experimental | Print and save an uploaded image |
| Point brush | Yes | Yes | Experimental | Experimental | Change the point count |
| Island Routes | Not built | Yes | Not built | Not built | Generate another island |
| Particles | Yes | Yes | Experimental | Experimental | Resume and pause |
| Floating-point sound | Yes | Yes | Not built | Not built | Change cutoff and check waveform |
| Fixed-point sound | Yes | Yes | Experimental | Experimental | Change cutoff and check waveform |
| Sequencer clock | Yes | Yes | Experimental | Experimental | Play, observe step advance, stop |
| City traffic | Not built | Yes | Not built | Not built | Advance one tick |
| Pinboard | Not built | Yes | Not built | Not built | Drop 12 balls |

Counter, scanner and decimal parser remain accessible through the size index.
Glitch Art uses a selector. The test opens its three additional modes directly
and the network check also switches to them in place. Two-ink Dither opens
from Glitch Art. Music Visualizer imports a generated PCM tone and checks a
gain change, a non-silent WAV export, a muted export and invalid audio.
It is a Web Audio app outside the compiler matrix. Other host-only checks
advance a captured Lean proof, open a step of the recorded Mathlib primes
proof, select a Streaming Markdown frame in the gallery and toggle dry
playback while Guitar Take advances.
Fixed-point sound opens from floating-point sound. The links for commonmark.js,
cmark, Papa Parse, handwritten point selection, KDBush and handwritten particle
motion are comparisons outside the four columns. The harness checks disabled
“Not built” rows and the direct-only explanations on Island Routes and Pinboard.
The network check also switches to the inline JS reference in the floating-point
sound demo. Listening quality and numerical equivalence across entire input
domains are out of scope.

For a new kernel add the actual paths and engine names to `inventory.mjs` in
column order, document any unavailable entries, and add an observable action in
`interact.mjs`. The link inventory rejects unknown routes. Track the applicable
compiler frontends separately from the browser execution modes.

## Warm counter rollback

Install the repository's own dependencies for the unchanged browser import map.
Use the pinned Charon from the Aeneas release bundle and the generated Lean
scalar runtime from a matching compiler build.

```sh
npm ci --ignore-scripts
bash tools/deploy-smoke/build-counter.sh /absolute/path/to/charon /absolute/path/to/scalar.mjs
```

This builds the shared compilers and a separate reference binary, extracts
fresh LLBC and emits both counters, the shared host and declarations under
`target/`. The replay runs in a temporary site. It uses the real
`browser/index.html`, `browser/main.mjs`, host and d3-format. It does not run
the full Lean verifier or change installed outputs.

After `tools/build.sh`, the replay reads the installed shared pair from
`dist/` and the reference pair from `target/legacy-reference/dist/`.
The full build adds the Aeneas scalar counter.

```sh
npm --prefix tools/deploy-smoke run rollback -- "$PWD/dist" --aeneas
```

One Chromium tab visits legacy → shared LLBC → legacy. The optional Aeneas
check adds Aeneas → legacy. Without that flag Aeneas is reported unverified.
Stable dependencies use a ten-minute freshness lifetime. HTML and the
mutable module and declaration URLs use ETags and mandatory revalidation.
The test verifies the entry stays warm, hashes the browser's actual module
import and fetches the declaration in that same page with ordinary cache
semantics. It exercises both buttons at every step. No routing hooks, cache
clears, URL version changes or reload overrides are used.

To reproduce the negative controls against the same build, run
each command separately. Both must exit nonzero at the shared step with
`stale served` for the named file. Each makes one mutable URL fresh for ten
minutes while replacing both files normally.

```sh
npm --prefix tools/deploy-smoke run rollback -- "$PWD/dist" dist/counter.mjs
npm --prefix tools/deploy-smoke run rollback -- "$PWD/dist" dist/counter.d.mts
```

Pass `--installer` after the arguments to `build-counter.sh` to exercise the
production publisher in a temporary site at both `/` and `/vetch/`. It checks
that the reference pair stays outside the served directory, the old
`dist/default` fallback disappears and the host and scalar runtime remain
unchanged. Only this test swaps the reference pair into the served URLs.
The full installer accepts the shared backend exclusively.
`tools/test_install_backend.py` covers the installer's own interrupt and
rollback cases without a browser.

Before a default change, qualify the full package and proofs on the exact
integration tree, and repeat against the deployed cache policy with the final
served bytes. Shared TodoMVC and the Aeneas scanner need separate qualification.
Retain the separate reference replay for differential testing.
