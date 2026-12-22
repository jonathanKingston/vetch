# Signed remainder counterexamples

Run both examples from the repository root with the pinned tools installed.

```sh
python3 tools/check_signed_remainder.py --aeneas-dir "$AENEAS_DIR"
```

Both calls use `i32::MIN` and `-1`. The first fixture evaluates the Rust
remainder operator. The second matches the result of `checked_rem` and
returns `7` when it gets `None`.

| Rust fixture | Native Rust and shared JavaScript | Pinned Aeneas translation |
| --- | --- | --- |
| [`rem_i32`](../signed_float.rs) | Panic | Returns `0` |
| [`checked_rem_i32`](../wrapping_checked.rs) | `None` selects `7` | `Some(0)` selects `0` |

The runner extracts the two unmodified roots separately and compares their
compact shared modules with the native executables. Lean then parses each
exact JavaScript file and checks its one-input outcome alongside the
translated Rust. The checked-operation witness also evaluates the pinned
`I32.checked_rem` model itself. The model accepts this overflow case as
a successful remainder.

Both examples remain outside the proof ledger. A successful run confirms
the two discrepancies. If the upstream model changes, rerun both checks
before seeking all-input proofs for these functions.
