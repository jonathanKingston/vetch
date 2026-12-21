# Public conditional vector updates

The shared LLBC external-view route accepts two checked forms on a writable
nominal record. The [default compiler](src/shared_cli.rs) can select it
for an unhosted owned-collection request such as the Todo model.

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

Use `scalar-unit-emit` as `$EMITTER`, the pinned extraction of `src/todo.rs`,
the reference module `target/legacy-reference/dist/todo.mjs` with its sibling
scalar dependency, and the native executable from `tools/todo_native.rs`.

```sh
node tools/llbc_public_collections.mjs "$EMITTER" "$TODO_LLBC" "$TODO_JS" "$TODO_NATIVE" "$TSC"
```

The script selects each operation separately and both together with
`new_model`, using `--host-bindings ... --wire-views --external-views`.
It compares ordinary histories against Rust and the legacy module and
compares live alias, getter and exception histories against legacy JS.
It checks strict declarations, repeated bytes and malformed source and
host policies. The no-flag unit command must reproduce both single-root
pairs. A wire-only request still refuses the public references.
The `fresh_set_all` tests exercise a second layout.

The former standalone Lean model was removed during proof cleanup. It
lacked a connection to Rust, LLBC or emitted JavaScript. Standalone dispatch,
text edits, read-only projections and restore have separate tests in the
[whole-module inventory](../tools/verify_retirement.mjs).
