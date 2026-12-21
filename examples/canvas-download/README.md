# Canvas PNG downloads

Dither and Glitch both export a canvas to a PNG and click a temporary
download link. This standalone example exercises that operation on two
transparent canvases at their sample sizes. The filenames, button actions
and status messages live in Rust. The shared builder generates both
JavaScript modules.

Use `js_dom::canvas_download::download_png(canvas_id, filename, token)`
from a user action. Supply a local canvas ID and a filename ending in
`.png`. The 1–120 character stem must start with an ASCII letter or digit
and may also contain underscores and hyphens. No URL is accepted.

The generated host calls the Rust export `dispatched(token: u32, ok: bool)`.
A missing canvas or rejected filename can fail synchronously. Encoding via
`toBlob` normally completes later. Success means the link click returned.
The browser decides whether to allow the download and where to save it.

Each request owns its temporary object URL. Failure after creation revokes
it immediately. After dispatch, the host allows 1.5 seconds for the browser
to consume the URL before revocation. A `pagehide` event revokes outstanding
URLs and suppresses late encoding callbacks. The button listeners belong
to their DOM elements for the page lifetime.

## Build and test

Set `CHARON` to the pinned Charon executable. From the repository root run

```sh
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen
export VETCH_EMITTER="$PWD/emitter/target/debug/llbc-emit-js"
mkdir -p target/canvas-download
cp examples/canvas-download/index.html target/canvas-download/
python3 tools/build_demo.py examples/canvas-download/download.rs target/canvas-download/canvas-download-core.mjs \
  --web-profile canvas-download --browser-output target/canvas-download/canvas-download-host.mjs
```

Add `--check` to the last command to compare both modules byte for byte.
The optional test dependency and Chromium can be installed separately
from the fixture.

```sh
python3 -m venv target/download-test
target/download-test/bin/python -m pip install playwright==1.61.0
target/download-test/bin/python -m playwright install chromium
target/download-test/bin/python tools/check_canvas_download.py
```

The loopback test checks both real files, live and revoked blob URLs,
timer and page teardown, missing and zero-width canvases, page errors
and off-origin requests. It uses a controlled clock and dispatches
`pagehide` while the document remains alive to isolate explicit cleanup.
Only the LLBC JavaScript browser path is covered. This profile leaves
PNG rendering and WAV export to separate work.
