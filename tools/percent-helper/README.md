# The percent-decoding cursor

Run this focused check from the repository root with the pinned Rust and
Lean toolchains, Node.js, the wasm32 target, and a cached copy of the locked
`percent-encoding` crate. The second command also needs the built Aeneas
Lean library in the bundle. Neither command builds the Vetch compiler.

```sh
python3 tools/check_percent_helper.py "$AENEAS_DIR" --quick
python3 tools/check_percent_helper.py "$AENEAS_DIR"
```

The quick check compiles the original registry sources with rustc. It
observes `percent_decode` on all 65,536 possible byte pairs after a percent
sign and all 257 truncated prefixes. It checks the next byte, the remaining
length and the suffix. Valid UTF-8 inputs also go through
`percent_decode_str`.

Charon extracts the private `after_percent_sign` helper separately and
through the real iterator. The latter needs both `percent_decode_str` and
`PercentDecode::next` as roots because the constructor only builds an
iterator. The check compares the local LLBC declarations on the host and
wasm32 and requires the closure in `next` to call that helper. Both modes
also challenge the pointer width, overflow checks, function safety and
chosen root on each target, then redirect the closure's call and remove
the callee's source in separate negative cases.

The full check translates the private helper with Aeneas and checks
`Cursor.lean` against the generated function. For an arbitrary slice and
position, two hex digits return their exact byte and advance the cursor
by two. An incomplete or invalid pair returns `None` and leaves the
original cursor unchanged. The theorem uses Aeneas's slice iterator
semantics and five explicit external models in `FunsExternal.lean`.

A final control changes the generated low-digit failure to commit the
two reads. It reruns the cursor proof and accepts only the exact Lean
equality failure at the expected line for advancing by two on `None`.
Earlier errors, unrelated failures and successful checking all fail the
control.

This check covers the Rust helper under those models. The nested mutable
capture in `PercentDecode::next` remains an Aeneas blocker. Neither public
decoder emission nor JavaScript correspondence is claimed here.
