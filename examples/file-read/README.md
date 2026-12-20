# Local browser file reading

This small fixture selects a local file with an HTML input, reads its bytes with
`Blob.arrayBuffer()` and inspects the first byte in Rust. The browser profile
generates all JavaScript. The app cannot read unselected files and does not
upload files.

Build from the repository root with pinned Charon and the Vetch emitter binaries:

```sh
python3 tools/build_demo.py examples/file-read/file_read.rs \
  examples/file-read/file-read-core.mjs --web-profile file-read \
  --browser-output examples/file-read/file-read-host.mjs
python3 -m http.server --bind 127.0.0.1 --directory examples/file-read
```

In the fixture, select a small CSV starting with `a`, a small file with a
different first byte, then an empty file. The status reports each case distinctly.
`--check` verifies both generated modules without rewriting them.

This is a focused fixture, not a text decoder or a complete replacement for the
demos' existing browser glue. `arrayBuffer()` reads the entire selected file
into memory; a production importer still needs a size limit and a latest-read
policy. The byte accessor accepts a view handle and an index already checked
against the buffer length.
