# Rust TodoMVC

Open [the local demo](http://127.0.0.1:8000/browser/todo/) after running the
[pinned build](README.md) and serving the repository over HTTP. It follows the
[TodoMVC behavior specification](https://github.com/tastejs/todomvc/blob/master/app-spec.md)
and uses the pinned TodoMVC CSS packages.

## Application

The model in `src/todo.rs` owns task titles, stable IDs, completion, filters and
the snapshot format. The controller in `browser-rust/todomvc/src/lib.rs` handles
browser events, routing and persistence policy. The view in
`browser-rust/todomvc/src/view.rs` creates the interface, renders filtered rows,
sets focus for editing and updates the counter and controls. Visible tasks keep
the same DOM row and input elements while their state changes. All three are
extracted with Charon and emitted to one JavaScript ES module. The HTML document
loads the module and stylesheets. Rust supplies the app markup at mount and
writes untrusted task titles through `textContent`.

The controller registers one named handler per event, such as
`fn on_click(app: &mut App, event: Event)`. `js_dom::callbacks!(App)` turns a
handler into a `Function` that `add_event_listener_with_callback` accepts, as
web-sys takes `&js_sys::Function`. The host calls the handler with the `App`
that `mount` returned, so handlers capture nothing. Each emitted handler
checks its state and event arguments on entry, as an export does.
The controller, model and view use a fieldless `Filter` enum with `All`,
`Active`, and `Completed` variants. JavaScript carries the existing numeric
tags, and generated guards accept only those three values. An unknown hash
selects `All`. The controller calls typed model operations directly. The
standalone replay API validates its numeric action and filter tags before
passing them to the model.

The active edit is an `Option<u32>` containing a task ID. On the JavaScript
app object this is `null` or `{ value: id }`. The stored task snapshot keeps
its existing format.

The shipped behavior includes add, edit, single and bulk completion, remove,
clear completed, active counts, and filters at `#/`, `#/active` and
`#/completed`. Enter and blur save edits, Escape cancels them, and an empty edit
removes the task. The selected route comes from the current URL on reload.

The version-1 `todos-rust-llbc` snapshot stores each `id`, `title` and
`completed` flag and the next ID. Rust rejects unsupported versions, blank
titles and invalid or non-increasing IDs. It discards the whole invalid
snapshot. The controller reads and writes it through js-dom's
`local_storage()` and `Storage::get_item`/`set_item`. A missing storage area,
a `DomError` such as `QuotaExceededError`, or an unreadable snapshot leaves the
current session usable. The TodoMVC app uses its own storage key.

The controller's `browser-rust/todomvc/src/json.rs` turns the snapshot into
text in Rust. It sits outside `src/todo.rs` because Aeneas cannot translate
the `str` pattern methods it uses. `encode` writes exactly what
`JSON.stringify` writes for the same record: keys in field order,
no whitespace, and the same string escapes (`\"`, `\\`, `\b`, `\t`, `\n`,
`\f`, `\r` and `\u00xx` for other control characters). `decode` reads only
that form, so other JSON spellings, leading zeros and numbers above
`u32::MAX` decode as `None`. It uses `strip_prefix`, `strip_suffix` and
`split_once` rather than byte offsets, so the emitted JavaScript cannot split
a UTF-8 character. The host's `dom_read_json`/`dom_write_json` and the
snapshot boundary shape are no longer used by the app.

## DOM crate

`browser-rust/js-dom` exposes a small subset of the DOM with distinct Rust
`Element`, `Event`, `Window` and `Function` types. Query and closest use
`Option<Element>` for missing nodes. The app uses delegated listeners and
detaches them on unmount. The host discards event and node handles when their
current Rust callback returns. Handles are never reused and each use checks
the browser class, including the input-element requirement for value and
checked operations. Native event accessors check events across browser windows. The host also detaches listeners if mount fails.

The build derives 25 entries in the `js-dom` binding table from selected Web IDL
members and adds a Rust text equality helper. The resolver reads
`dom.idl`, `html.idl`, `uievents.idl` and `cssom-view.idl` from `@webref/idl@3.86.0` and finds
members on base interfaces, partial declarations and included mixins. The
same table drives all 52 foreign declarations, the public Rust wrappers and Oxc
dispatch. The build compares the generated ABI with the Lean host contract.

The build also compares each generated wrapper with web-sys 0.3.107 (pinned in
`tools/websys-parity`, read but never built). For the same Web IDL member,
the Rust name must exist on the receiver's web-sys interface chain, the
wrapper returns `Result` exactly when web-sys catches exceptions, and it
returns `Option` exactly when web-sys does. Known differences are listed in
`tools/websys_parity_gaps.json`; a new difference or a gap that has been fixed
both fail the build, so the list only shrinks.

Members that web-sys binds with `catch` return `Result<T, DomError>`, where
`DomError { name }` carries the DOMException name (for example `SyntaxError`
for a bad selector). The host runs the native call through `attempt`, which
returns `{ ok }` on success and `{ err: { name } }` for a DOMException. Any
other error, such as a stale or wrong-kind handle, still propagates. The Lean
contract checks this as `Shape.result`, with exactly one `ok` or `err` field,
and the emitter lowers owned `Result<T, E>` values (construction, `match` and
payload projection) to the same objects, with the host contract
`result(T,{name:text})`.

`local_storage()` returns `Result<Option<Storage>, DomError>` as in web-sys,
which follows Gecko's nullable declaration. The standard attribute is non-null
and throws `SecurityError` for opaque origins. `Storage::get_item`, `set_item`
and `remove_item` also return `Result`, so a full quota reaches Rust as
`QuotaExceededError`. Named getters, setters and deleters such as `getItem`
resolve as ordinary operations.

Weedle2 5.0.0 needs two compatibility edits to the parser input. Standalone
`[Exposed=*]` lines are skipped, and the unrelated floating-point
`ReflectDefault=1.0` metadata on `HTMLProgressElement.max` is omitted.
Selected member names, types and annotations come from the pinned declarations.

The generator derives ordinary Rust names, argument names, parameter and result
types, and accessors from the resolved member. For example, `Element?` gives
`Option<Element>`, and each writable input property (`checked`, `value`,
`disabled` or `placeholder`) generates a getter and a setter. HTML types
`hidden` as `(boolean or unrestricted double or DOMString)?`; web-sys reads
and writes it as `bool`, so the `BoolUnion` result policy accepts a union with
a `boolean` branch and converts the native value with Web IDL's boolean
conversion (ECMAScript ToBoolean), so `"until-found"` reads as `true`. js-dom has one
`Element` handle, so `HTMLInputElement` members such as `select` sit on it
without the `dyn_into` cast web-sys needs. Compatibility overrides in
[`policy.rs`](emitter/src/bin/webidl-dom-bindgen/policy.rs) preserve existing Rust
and ABI names, use web-sys names where the default differs, and narrow the
native signatures. For example, `set_text_content(&str)` accepts a string for
nullable `textContent`, variadic `append` becomes `append_with_node_1(&Element)`,
and `insert_before` requires a reference element and discards the returned
node. The policy also defines numeric `data-id` conversion (`data_id` and
`set_data_id`, since `id` is the string `Element.id` as in web-sys) and the
cross-realm event adapters.

Listener generation resolves the `EventTarget.addEventListener` and
`EventTarget.removeEventListener` pair, including inheritance on `Element` and
`Window`, as web-sys's `add_event_listener_with_callback` and
`remove_event_listener_with_callback`. Timer generation resolves
`setTimeout`/`clearTimeout` and `requestAnimationFrame`/`cancelAnimationFrame`
on `Window`. Timer handles and delays are `i32`, as in web-sys. Like
web-sys, `Window::local_storage()` reads `Window.localStorage`; the free
`local_storage()` function remains for existing callers.

A `Function` names one Rust handler for the life of the application, so
asking twice for the same handler gives the same function and removal finds
the listener. Calling it queues the handler, which runs after the current
callback with the application state. The host records the listeners, timers
and frames that are still registered, and stopping the application removes or
cancels them. Rust callbacks are named functions. Closure literals are refused
by the emitter, even when they capture nothing.

Fetch generation resolves `Window.fetch` (from the pinned `fetch.idl`) and
`Response.text` as `Window::fetch_text_with_str(&self, input: &str, callback:
&Function)`. js-dom has no `Promise` yet, so where web-sys's
`fetch_with_str` returns one, js-dom takes the callback a `.then` would: a
`fetch_function(handler)` from `callbacks!`, where `handler` is a named
`fn(&mut State, Result<String, DomError>)`. A response body reaches Rust as
`Ok`, including for an HTTP error status, as with `fetch`. A rejection, such
as a network `TypeError` or an `AbortError`, reaches Rust as `Err` with the
error's name. Stopping the application aborts pending requests, and their
callbacks never run. The emitted callback checks the `{ ok }` or
`{ err: { name } }` value it receives, as an export checks its arguments.
[`examples/fetch-dom`](examples/fetch-dom) is a small app that uses it, and
`tools/verify_dom_examples.py` runs it in Chromium. The differing name is
tracked in `tools/websys_parity_gaps.json`.

Inline style comes from the pinned `cssom.idl`, as in web-sys:
`Element::style()` returns a `CssStyleDeclaration` handle (web-sys puts
`style` on `HtmlElement`; js-dom has one `Element` handle), accepting HTML, SVG and MathML elements.
Other namespaces do not expose inline style. The handle provides
`get_property_value`, `set_property(property, value)` and `remove_property`.
They return `Result`, as web-sys catches them; a read-only declaration throws
`NoModificationAllowedError`.

Canvas 2D comes from `html.idl`. js-dom has one `Element` handle, so the
`HTMLCanvasElement` members sit on it: `width`/`set_width`,
`height`/`set_height` and `get_context(context_id)`, which returns
`Result<Option<CanvasRenderingContext2d>, DomError>` and keeps only a 2D
context (web-sys returns an `Object` that callers `dyn_into`). The context has
web-sys's `clear_rect`, `fill_rect`, `stroke_rect`, `begin_path`,
`close_path`, `move_to`, `line_to`, `rect`, `arc`, `fill`, `stroke`,
`fill_text`, `save`, `restore`, `translate`, `rotate`, `scale`,
`set_fill_style_str`, `set_stroke_style_str`, and getters and setters for
`line_width`, `font` and `global_alpha`. A fixed arity selects an overload
(`fill()` over `fill(Path2D)`), and leaves out the optional arguments web-sys's
plain forms leave out. [`examples/canvas-dom`](examples/canvas-dom) draws
with it, and its browser page reads the pixels back.

`js_dom::console` has web-sys's `log_1`, `info_1`, `warn_1`, `error_1` and
`debug_1`. Each takes a `&str`, since js-dom has no `JsValue`.
`Window::performance()` returns `Option<Performance>` as web-sys does, and
`Performance::now()` returns `f64` milliseconds. Neither throws.
[`examples/console-dom`](examples/console-dom) logs at each level and times a
click, and its browser page checks the console lines.

`Element::dataset()` returns a `DomStringMap` with web-sys's `get` (an
`Option<String>`), `set` (a `Result`, since a name such as `a-b` is a
SyntaxError) and `delete`. `get` sees only the element's `data-*` attributes,
never names on the map's prototype such as `constructor`.
[`examples/dataset-dom`](examples/dataset-dom) reads, sets and deletes them.

`Event` narrows to `InputEvent`, `FocusEvent` and `SubmitEvent` with web-sys's
`dyn_ref_input_event`, `dyn_ref_focus_event` and `dyn_ref_submit_event`, which
share the event's handle like `dyn_ref_keyboard_event`. `InputEvent` has
`data` (`Option<String>`), `input_type` and `is_composing`. `FocusEvent::related_target`
and `SubmitEvent::submitter` return `Option<Element>`, keeping only an Element
as `Event::target` does (web-sys returns `EventTarget` and `HtmlElement`).
[`examples/events-dom`](examples/events-dom) reads each from a listener.

`Window::location()` returns a `Location` with web-sys's `href`, `pathname`,
`search`, `hash` and `set_hash`, each a `Result` (SecurityError across
origins). The free `hash()` stays for TodoMVC. A stringifier attribute such
as `href` now resolves like any other attribute.
[`examples/location-dom`](examples/location-dom) reads them, sets the hash and
reads it back from a `hashchange` listener. `History::push_state_with_url` is
not bound yet: its `data` is a `&JsValue` and its `url` an `Option<&str>`, and
js-dom has neither on its host ABI.

Options dictionaries and their enums are generated from Web IDL with web-sys's
names: `AddEventListenerOptions` (`capture`, `once`, `passive`),
`EventListenerOptions` and `ScrollIntoViewOptions` with `ScrollBehavior`,
`ScrollLogicalPosition` and `ScrollIntoViewContainer`. A dictionary has
`new()` and `set_*` setters, which take `&mut self` where web-sys takes
`&self`. Each member crosses the host ABI as one `u32`: `0` leaves it out, so
the browser default applies, and `k` picks the `k`-th allowed value, with
`false` before `true` and enum values in Web IDL order. The host builds the
native dictionary from those codes and rejects any other code. Listener
removal and cleanup match on the capture flag, as the DOM does.

The generator also writes `core-dom-hosts.json`, which lists every policy
member's host contract as the shared Core/Oxc backend sees it, and the build
diffs it against [`emitter/CORE-DOM-HOSTS.json`](emitter/CORE-DOM-HOSTS.json).
Members whose wire contract is only `u32`, `bool` and `unit` (handles, flags and
tree edits) are admitted as typed Core host imports from `./dom-checked.mjs`.
The others name what Core still needs: `strings` for text, `numbers` for
`i32`/`f64`, `option` for `?text` and `result` for `Result<T, DomError>`.

TodoMVC's typed storage adapter uses [the snapshot schema](schemas/todo_snapshot.json).
The schema generates the Rust records, Lean decoder and ABI shape, and
JavaScript structural guard. Rust's restore logic handles version checks, task
ID ordering, and title normalization.

After editing the schema, regenerate its two checked-in outputs.

```sh
out=$(mktemp -d)
python3 tools/gen_todo_snapshot.py schemas/todo_snapshot.json "$out"
cp "$out/todo_snapshot.rs" src/todo_snapshot.rs
cp "$out/TodoSnapshot.lean" proof/TodoSnapshot.lean
```

Restricted Oxc builders generate the dispatch in `dist/dom-idl.mjs`. The
Lean-generated host supplies the browser capabilities, validates arguments
and results, and owns the scoped handle table and listener lifecycle.
Native DOM and storage behavior remains part of the trusted browser platform.

## Supported Rust and verification

This slice uses concrete owned `String` and `Vec`, named records, shared and
mutable borrows, unsigned integers, Boolean and integer branches, loops and
concrete `Option` construction, matching, and field projection. JavaScript
represents `None` as `null` and `Some(v)` as `{ value: v }`. Rust string
inputs use well-formed Unicode and `str::trim` uses Unicode White_Space.
Strings also support `String::new`, `String + &str`, `str::replace` with a
`&str` pattern, `strip_prefix`/`strip_suffix` (to `Option<&str>`) and
`split_once` (to `Option<(&str, &str)>`, a two-element array whose fields
read as `[0]` and `[1]`). Matching a well-formed pattern in a well-formed
string finds the same text in UTF-16 as in UTF-8, and an empty `replace`
pattern inserts between code points, as in Rust.
Native fixtures compare edits, bulk actions, snapshots, filtering, Unicode,
stable task IDs and detached copies against the emitted model.

The build verifies the actual LLBC host signatures against the Lean-generated
manifest. Lean proves the modeled boundary admits only checked arguments and
typed results, decodes a successful `u32` without changing its value, and
recovers missing state for a malformed snapshot. See
[the proof boundary](EMISSION-PROOF.md#typed-browser-host-boundary) for its scope.
The suite rejects altered host signatures, invalid JS argument and result types,
stale or wrong-kind DOM handles, and using an event as an element in Rust.
Chromium exercises the app's behavior, persistence failures and listener removal.

Lean also proves model invariants over the Aeneas translation of
`src/todo.rs` in `proof/TodoInvariants.lean`. A model is valid when its task
IDs are positive, strictly increasing and below `next_id`. A new model is
valid, `dispatch` (add, toggle, remove, set filter), `edit`, `set_all` and
`clear_completed` preserve validity, and `restore` returns a valid model for
any snapshot. So task IDs stay unique and are never reused. The string
functions stay opaque in `proof/TodoFunsExternal.lean`, so the results hold
for any `trim` or `is_empty`; the build checks that file declares exactly the
externals Aeneas leaves open. These are partial-correctness results about the
Rust model; they do not cover the emitted JavaScript or the DOM layer.

These checks are checked in as `tools/todo.mjs`, `tools/todo_sequences.mjs` and
`browser/todo/test.html`, and run through `tools/verify.py` in the main CI gate.
The model tests cover the shipped build and all four combinations of readable
and compact locals, with owned collections enabled. The four corresponding
add-only runtime profiles must explicitly refuse Todo's non-add operations.
Four deterministic seeds replay 2,400 steps per profile against both native Rust
and an independent JavaScript behavior
model. Every step checks the change flag, rows, counts, filter, snapshot, stable
IDs and copy isolation. Failure messages include the seed and step for replay.
New emitter output modes should join this matrix when they land. Prototype-only
representations need their own ABI tests before integration. Finite execution
tests complement the proofs; they cannot guarantee that TodoMVC never breaks.

## Browser payload

The page loads one generated ES module, `dist/todo-app.mjs`. The compact
profile keeps source-derived function names, forwards single-use temporaries
where evaluation order permits, and shares record guards. Pinned esbuild links
the checked modules with normal formatting and full identifiers. The original
emitted modules remain available for inspection and diagnostics.

| Startup JavaScript | Raw | Gzip |
| --- | ---: | ---: |
| Previous five-file Rust build | 41.5 KB | 10.3 KB |
| Readable Rust bundle before Web IDL dispatch | 31.4 KB | 7.4 KB |
| Rust bundle with Web IDL dispatch for query and text | 32.2 KB | 7.7 KB |
| Rust bundle with the full generated `js-dom` surface | 37.2 KB | 8.7 KB |
| [Published vanilla TodoMVC](https://todomvc.com/examples/javascript-es6/dist/) | 12.1 KB | 4.5 KB |

Run `python3 tools/todo_size.py` after the build to measure the bundled and
separate modules. The comparison compresses each served JS file separately
with the same gzip settings and excludes CSS and HTML.

The upstream TodoMVC Cypress suite at `ff43b02e59dfa604386bb382034b2cd07c2bcd8a`
passed all 29 checks in Electron 138. The temporary harness pointed at this
demo, read tasks from its versioned snapshot, used the current Cypress spy
reset method, and re-queried the persisted rows after reload.
