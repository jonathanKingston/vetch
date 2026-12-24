# Named LLBC callback targets

Use the original typed LLBC source and the authorized BrowserBoundary bindings bytes.

```rust
let callbacks = crate::llbc_callback_targets::resolve(source, bindings)?;
let targets = callbacks.sites.iter().map(|site| site.target);
```

Check `callbacks.state_export` against the selected root and `state_type`
against the planned nominal record. Add the target declaration IDs to the
private reachability worklist, deduplicating bodies by ID. Retain every site
in order, including repeated targets. Each site's `transfers` records its
context from constructor to authorized host declaration (`site.host`).
Within `caller`, the zero-based top-level index `assignment` identifies the
cast or copy into `temporary`. The next statement moves that local to
`callee` at zero-based `argument` and writes `destination` on success.
`input` is the copied formal local or `None` for the original cast. One
helper statement may forward multiple different targets.

## Scope

The state constructor is nullary. Its registrations and the forwarding
helpers must be straight-line. A temporary has one live, assignment, move
and dead sequence. A helper copies one pointer parameter exactly once.
The final host has one pointer parameter. Resolution checks exact source
types across all edges, including the function item IDs, lifetime binders,
safe Rust signatures and nominal argument types. The target must be a local
named function with a structured body and no nested function pointers.

Registration cleanup must resume. A constructor with a separate state local
must have exactly one such local and conditionally drop it with matching
generated glue. Helpers close their formals in reverse order. These checks
do not establish that any drop is unobservable. The caller must still
validate storage, every reachable body, retained effects, cleanup and
failure paths. The witness grants no general pointer representation or
call permission. Runtime state binding, reentrancy, host handle identity,
Core, JS, exact-byte and browser validation remain separate obligations.

## Revised extraction

For LLBC SHA-256 `17b5eae6f976cbc84ea4719c5cd8fa58dd1b8b858503d07f726d2404c21d61e6`,
`mount` is declaration 395, `App` is type 33 and `Event` is type 7.

| Cast index | Temporary | Target ID | Function | First callee |
| --- | --- | --- | --- | --- |
| 77 | 28 | 386 | on_submit | listen |
| 101 | 36 | 387 | on_change | listen |
| 125 | 44 | 388 | on_click | listen |
| 149 | 52 | 389 | on_double_click | listen |
| 173 | 60 | 390 | on_focus_out | listen |
| 197 | 68 | 391 | on_key_down | listen |
| 209 | 70 | 392 | on_hash_change | event_function |

`listen` (394) copies formal 4 to local 6 at index 3, then calls
`event_function` (370). That wrapper copies formal 1 to local 2 at
index 2 and calls `dom_event_function` (442). The IDs are specific to
this extraction. The compiler follows source references.

## Focused checks

Set `LLBC_REVISED_TODO` and `LLBC_REVISED_TODO_HOSTS` to the saved LLBC
and bindings. Use a fresh build directory in `CALLBACK_OUT` and the pinned Charon
executable in `CHARON`.

```sh
export LLBC_HOST_CALLBACKS="$CALLBACK_OUT/host-callbacks.llbc"
"$CHARON" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
  --dest-file="$LLBC_HOST_CALLBACKS" -- --crate-name=host_callbacks \
  --crate-type=lib --edition=2024 --out-dir="$CALLBACK_OUT" tools/host_callbacks.rs
cargo test --manifest-path emitter/Cargo.toml --locked --target-dir "$CALLBACK_OUT/emitter-target" \
  --lib llbc_callback_targets:: -- --include-ignored --test-threads=1
```

Two tests run without external files. The four extraction-based tests also
cover a different event helper, a direct timer host, source retargeting
and in-memory refusal mutations.

## Opt-in runtime contract

The Core effect `RegisterEvent` names a nullary state constructor, a
private handler, and the state, event and function-handle records. The
handler takes the live writable state and one owned event. A public
handler, wrong nominal, direct call to either endpoint, or registration
outside this constructor fails validation. Registration requires an
authorized effect and checked import. The reference host must explicitly
implement registration. No function pointers are Core data.

The Oxc backend generates one private adapter per target and checks
the single u32 field of the incoming event and returned handle. The
checked browser host supplies the current state when dispatching. It
owns queueing, handle allocation and cleanup. No state is captured when
binding a function.

The Chromium test uses a constructed Core unit against the generated
browser host. It covers repeated targets, nested dispatch, original
state identity, normal stop and a throwing mount. The Lean registration
model assumes injective symbols and corresponding host steps. Neither
check proves the LLBC constructor or its callback bodies. Connecting the
source witnesses to validated functions remains separate work.

## Constructor and private entries

The external mode selects the constructor through the authorized
`callback_state` export. The scoped plan checks a fresh state with a
record, an optional u32 and an empty handle vector. Its prefix checks
the projected mutable child, readonly parent, receiver lookup and
checked method. Each registration calls its original function binder,
checks the method and Result consumer, and moves that same handle into
the vector. An optional final site can construct a different receiver
after binding. Each unwind checks the original generated destructors.
The vector starts empty and the constructor admits at most 255 sites.

The two supported entry shapes are a direct private call with the
reborrowed state and event (with an optional literal flag), and a clear
followed by a projected update and fresh shared observation. Name and
selector strings never select helpers. Live state and Core-owned state
have different parameter types. Unresolved links refuse emission.

To run the focused controls against the revised LLBC and bindings,
set the same two environment variables as for the target tests and run
`cargo test --locked --manifest-path emitter/Cargo.toml --lib revised_todo_registration -- --ignored`.
The tests check repeated registration, source substitutions and the
actual install helper with host observations. The ordered registration
model assumes the step relation for the host and Rust result consumer.
Full application replay and proof of the remaining callees are separate.
