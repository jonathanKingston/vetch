# Browser host profiles

A profile pairs a safe Rust API in `js-dom` with the JavaScript adapter
that Vetch generates. Apps import the API; they do not maintain an import
table or JavaScript bridge.

`tab_audio.json` is the profile for the music visualizer. It covers the
browser picker, media tracks, Web Audio, and the page callbacks the app
implements. It expects the existing local `live-stage.mjs` renderer.
`tab-audio` is the opt-in build profile, not a public browser interface
name. Capture, streams, tracks and Web Audio are exposed in separate API
modules. The visualizer-specific callback and renderer wiring is separate
in `tab_audio_runtime`. Ordinary DOM bindings are unchanged.

When changing a profile, regenerate the Rust module with
`browser-host-bindgen browser-rust/js-dom/profiles/tab_audio.json --rust-declarations browser-rust/js-dom/src/tab_audio_imports.rs`.
The shared demo builder checks that the declarations and profile agree.

`file-read` adds local `FileList`, `Blob.arrayBuffer()` and byte-buffer
access for a local input fixture. It is a starting point for CSV imports and
audio/image file handling, not yet an image decoder, download API, or promise
API for arbitrary callers. See [the fixture](../../../examples/file-read/README.md)
for a real input example. The sample passes file-read completion and failure
through Rust exports from the crate-owned profile.
