# Opt-in Rust feature composition checks

The default emitter supports counted `while` loops, `if`, integer `match` and
direct calls separately. Does it also preserve the behavior when two of these
interact? This is a small exploratory sample, not a
claim that every composition or these particular emitted bytes are certified.

Run from a checkout with the existing pinned Charon bundle, a built default
emitter from that checkout, and its generated scalar runtime. The regular
quickstart or `tools/compile_crate.sh` produces the latter two; this spike does
not rebuild or download them.

```sh
python3 tools/check_feature_compositions.py \
  --charon /path/to/pinned/aeneas-bundle/charon \
  --emitter target/emitter/debug/llbc-emit-js \
  --scalar /path/to/generated/scalar.mjs \
  --out /tmp/vetch-composition-new
```

Use `--chrome /path/to/chrome-headless-shell` to run the same local check in
Chromium as well as Node. Output must be a new directory; logs and
`result.json` remain there. On a platform with a sandboxed command runner,
the Chromium check needs access to a localhost listener and a browser process.

- Four separate control programs exercise the constituent features, plus a
  control for a signed helper result feeding a branch without a loop.
- Five independent programs combine supported features: a counted loop with a
  branch, a match, or a helper call; a signed helper result choosing the branch
  within a loop; and a match arm calling a helper. Bounded inputs exercise zero
  iterations, the negative/positive sign transition, and each match arm.
- Native Rust must match handwritten expectations first. Then the exact
  emitted modules must agree with those native observations.
- A Rust program with a documented unsupported `usize` public parameter must
  get the named emitter refusal, not a setup/extraction or execution failure.
- A deliberate incorrect result in the Node comparison must be reported as
  wrong output, not an emitter refusal or runtime exception.

This script isn't wired into CI. It does not generate Lean certificates or
interpret a successful comparison as proof coverage.

## Measured warm runs

On `897244af` on Apple Silicon, the expanded suite ran 50 native comparisons
per runtime; all ten emitted files matched byte-for-byte across four fresh
output directories. No composition was refused or produced a mismatch.

With prebuilt tools, two Node-only runs took 5.6 and 6.4 seconds total, and two
Node+Chromium runs took 6.7 and 6.8 seconds. One warm rerun of the smaller
suite on the same machine took 4.1 seconds (Node) and 5.5 seconds (both),
roughly 1–2 seconds less. These timings exclude installing tools or building
the emitter. Prefer reusing an existing build if this ever runs in CI.
