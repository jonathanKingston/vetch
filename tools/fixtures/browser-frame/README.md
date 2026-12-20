# Animation frame fixture

Particles and Pinboard use the browser's frame timestamp to advance their
simulation. Sound, the visualizer and the sequencer also cancel pending
frames. A generated host can now do both without a handwritten JS adapter.

The `frame` operation can append the browser's native timestamp in
milliseconds to its Rust callback with `forward_timestamp: true`. Declare
the callback's last argument as `f64`. A `word` result returns the actual
request ID as `u32`, for `cancel_frame`; a `void` result and omitted
timestamp preserve the previous ABI.

This fixture exercises a manually cancelled frame followed by one real
frame. It does not change any published demo or extend the Lean-checked
browser contract.

From the repository root, with the pinned Charon and the two emitter
binaries built, set `CHARON`, `VETCH_EMITTER` and `VETCH_BROWSER_BINDGEN`
to their executable paths:

```sh
demo=$(mktemp -d)
cp tools/fixtures/browser-frame/{frame.rs,bindings.json,index.html} "$demo/"
"$VETCH_BROWSER_BINDGEN" "$demo/bindings.json" --rust-declarations "$demo/host_imports.rs"
python3 tools/build_demo.py "$demo/frame.rs" "$demo/frame.mjs" \
  --browser-bindings "$demo/bindings.json" --browser-output "$demo/host.mjs"
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$demo"
```

Open `http://127.0.0.1:8000/` in Chromium. The page must add
`frame delivered` and never `unexpected frame`.
