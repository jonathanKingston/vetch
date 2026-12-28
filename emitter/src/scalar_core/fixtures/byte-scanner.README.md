Reduced Charon 0.1.343 fixture from the `src/scanner.rs` extraction in
`tools/build.sh` on aarch64-apple-darwin. Full LLBC SHA-256
`c3eebdcb670636bafe3622709dc23b5605eee50a27c06f67c24d5040425d037a`.

It retains the scan body, len and index declarations, linked SliceIndex
trait and implementation, and ScanState. Unrelated declarations, locations
and diagnostic prose are removed. The full unmodified extraction is checked
separately by the build.
