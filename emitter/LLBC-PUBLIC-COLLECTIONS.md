# Public conditional vector updates

The experimental LLBC external route accepts two checked forms on a writable
nominal record. The original emitter stays the default.

* `(&mut R, bool) -> bool` walks a vector field, assigning one Boolean field on
  each row whose current value differs from the argument.
* `(&mut R) -> bool` removes rows whose Boolean field is true, advancing the
  cursor only when the row stays in the vector.

Both report whether a write or removal occurred. The signature selects the
source checker. The checkers in [set_all.rs](src/scalar_core/vectors/bounded_map/set_all.rs)
and [indexed_removal.rs](src/scalar_core/vectors/bounded_map/indexed_removal.rs)
require the original method identities, field and loan provenance, bounds
checks, checked cursor increment, control flow and cleanup. Function names
do not select the algorithm. The root must be public and explicitly exported.
The standalone bindings file must contain exactly
`{"imports":{},"host_signatures":{}}`.

The wrapper checks the caller's record before any Boolean argument. Each
iteration captures the guard vector, then captures the index vector again.
The assignment targets the specific indexed row. Removal captures the
writable vector a third time and observes the result of its checked splice.
A throw stops execution with the original error and all earlier mutations
visible. The operations reuse the browser lowering for live external effects.
Neither a mutable handle nor an untyped late field value may be returned.

## Reproduce

Use the workspace's pinned extraction of `src/todo.rs`, the existing legacy
Todo module and scalar dependency, and the native executable built from
`tools/todo_native.rs`.

```sh
node tools/llbc_public_collections.mjs "$EMITTER" "$TODO_LLBC" "$TODO_JS" "$TODO_NATIVE" "$TSC"
```

The script selects each operation separately and both together with
`new_model`, using `--host-bindings ... --wire-views --external-views`.
It compares ordinary histories against Rust and the legacy module and
compares live alias, getter and exception histories against legacy JS.
It checks strict declarations, repeated bytes, malformed source and host
policies, and refusal without external admission. The existing
`fresh_set_all` tests also exercise the public Core entry on a second layout.

A hand-written Lean model of this (`proof/LlbcPublicCollections.lean`)
was removed in the December 2026 proof cleanup because it was not tied to the Rust source, LLBC or emitted JavaScript; it is in git history. Standalone dispatch,
text edits, read-only projections and restore still need separate admission.
