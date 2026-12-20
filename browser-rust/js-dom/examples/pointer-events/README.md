# Pointer capture

The Rust fixture uses the opt-in pointer profile without a handwritten host
module or unsafe code. Drag from the box to outside it; the box reports
capture, then release. Pointer event handles are valid only for the synchronous
callback that received them. The fixture deliberately checks that its earlier
handle cannot be reused.

Build with the repository's pinned Charon and Vetch emitter:

```sh
cd browser-rust/js-dom/examples/pointer-events
python3 ../../../../tools/build_demo.py pointer_demo.rs pointer-core.mjs \
  --web-profile pointer-events --browser-output pointer-host.mjs
```

Serve the directory from a local HTTP server to open the fixture. This profile
is emitted JavaScript only and does not extend the Lean-checked DOM ABI.
