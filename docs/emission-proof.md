# Verified scalar emission

`proof/ScalarEmitter.lean` defines a source expression language and a JavaScript expression AST with separate evaluators. The source language has two input slots, literals 0 and 1, checked `u32` addition and subtraction, and a conditional that compares two expressions and evaluates only the chosen branch. The evaluators represent an arithmetic trap as `none`.

| Theorem | Guarantee |
| --- | --- |
| `lower_correct` | Evaluating the lowered JavaScript AST gives the same result or arithmetic trap as evaluating the source expression. |
| `printer_correct` | Parsing the emitted characters with sufficient fuel reconstructs the original JavaScript expression AST exactly. |
| `emission_correct` | Parsing and evaluating the emitted expression text gives the same result or arithmetic trap as evaluating the source expression. |

These theorems quantify over arbitrary expressions in the defined grammar. The expression parser reads the actual emitted strings using the rules for the JavaScript forms this emitter prints.

`tools/build.sh` checks the theorems and uses `proof/ScalarEmitMain.lean` to generate `dist/scalar.mjs`. The Rust compiler imports the module for checked addition, checked subtraction, and unsigned less-than and greater-than. The generator aliases the checked primitives directly when lowering selects a call on the two original inputs. `boolean_comparison_agrees` equates the conditional's Boolean result with the direct comparison emitted by the module. To check the core theorems on their own, run `lean -DwarningAsError=true --root=proof proof/ScalarEmitter.lean` from the project directory. Use the verification command in [README.md](../README.md) to rebuild and exercise the actual outputs.

## Checked LLBC addition

The Rust emitter recognizes Charon's `BinaryOp::Add(Overflow::Panic)` with two
`U32` operands and a `U32` destination. The corresponding selection in
`proof/LlbcCheckedAdd.lean` is the source of both the JavaScript export and the
Rust constants for its import and call. Lean proves that the selection names
`addU32` and that parsing and evaluating its generated expression gives the
checked sum, including the modeled overflow trap.

`tools/build.sh` checks the proof and compares the generated bindings with
`emitter/src/scalar_bindings.rs`, which the emitter consumes. This file also lets
Cargo build the emitter on its own. The build rejects stale bindings and checks
that changing the Lean selection from addition to subtraction fails the proof.
The full suite also extracts a standalone Rust addition through Charon and runs
the resulting JavaScript on normal inputs, the maximum result, and overflow.

## Scalar equality and branching

| Rust source | Supported LLBC and JavaScript semantics |
| --- | --- |
| `==` and `!=` | `Eq` or `Ne` with two `bool`s or two `u32`s and a Boolean result. JavaScript uses strict equality or inequality, evaluating the left operand before the right. All `u32` values are exactly representable as JavaScript numbers. |
| `&&` and `\|\|` | Charon places the right operand in the selected block of a Boolean switch. The emitter writes an `if` that evaluates the condition once and executes exactly one block. Any panic in an evaluated operand propagates. |
| Integer `match` | A `u32` scrutinee and constant `u32` labels with an explicit LLBC fallback. JavaScript evaluates the scrutinee once, uses strict matching on the numeric labels, and executes the selected block without fallthrough. Multiple labels can share one block. A return exits the function and a panic propagates as an exception. |

`proof/ScalarBranching.lean` proves that the emitted equality tokens preserve
the modeled Boolean and `u32` results, that the `if` model selects the same
short-circuit computation including operand traps, and that converting `u32`
switch labels to exact natural values preserves the selected arm or fallback.
The build verifies the generated Rust equality bindings. The branch proofs
assume the decoded LLBC labels and blocks preserve the Rust evaluation order and
that the emitter prints those labels and blocks faithfully. The full suite
compares 90 native Rust and JavaScript cases, including both skipped and taken
panics, shared match arms, default, early return, the maximum value, and one
evaluation of the scrutinee. Signed matches, unsupported widths, non-scalar
equality and malformed switch tables are outside this subset.

## Numeric enum dispatch

The compact emitter combines a numeric decode and an adjacent exhaustive
`#[repr(u32)]` enum match when each accepted input constructs the same numeric
tag, the local is used only for dispatch, and the decode's default returns.
The generated switch keeps that default and the original dispatch arms.
The native and JavaScript fixtures exercise this transformation, including
sparse tags, grouped cases, remapped tags, and overflow between the matches.
The existing Lean theorems cover the scalar operations and branch models
described above. The switch combination is checked by these compiler tests.

TodoMVC uses a statically resolved local `TryFrom<u32>` implementation with
`Error = ()`. The emitter represents the resulting `Ok` by its enum tag and
`Err(())` by `null`. Compact emission inspects the resolved LLBC method body
and combines the call, the early-return result check, and enum dispatch when
the method maps every tag to itself and returns `Err(())` for other inputs.
Other supported implementations keep the call and result check. Native and
JavaScript tests compare sparse tags, zero, and effects on rejected inputs.

## Proof boundary

The JavaScript evaluator models the supported expression forms and the arithmetic contracts of the module's handwritten JavaScript helpers. The result for executed JavaScript assumes valid `u32` inputs and that JavaScript evaluation, the helpers, and the module wrappers implement those models. The build tests helper and wrapper behaviour directly with Node using a BigInt reference, including both arithmetic trap cases.

The checked-addition proof takes the decoded operation as its starting point. It
relies on Charon producing the expected LLBC and on the Rust decoder, width and
overflow checks, and call printer dispatching that case through the checked
bindings. It also relies on the JavaScript module loader and the implementation
of the runtime helper. Other operation mappings and the general control flow,
record, and host lowering remain outside this proof. The native differential and
Chromium tests exercise that integration. The emission theorems use only Lean's
standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The separate [counter translation validator](translation-validation.md) checks the
current counter module's control flow, helper selection, calls, and record
mutation against its Aeneas model under an abstract JavaScript semantics. It does
not extend these general scalar theorems to arbitrary LLBC programs or verify the
host module.

## Scanner readability prototype

`ScalarEmitMain.lean --add-only` emits the same checked-add primitive and alias
as the full module. Its import constants are generated from that selection and
checked against the Rust bindings during the build. Both modules are tested
against BigInt for the same 49 operand pairs, including overflow.

The scanner's guard recovery and adjacent comparison forwarding are conservative
Rust-emitter transformations outside the Lean theorems. The general rewrites are
not proved. The scanner text they produce is translation validated instead: a
Lean certificate parses the shipped module and proves its loop computes the
scanner's byte-level state machine (see [translation validation](translation-validation.md)). Their syntactic preconditions,
stable typed-array contract and differential/order regression checks are described
in [scanner.md](scanner.md). The same scanner LLBC still feeds both direct JavaScript emission
and Aeneas; ScannerBounds.lean and all existing proof checks remain unchanged.

The compact emitter uses a leading `offset < chunk.length` guard for the
adjacent read of that same byte slice and increment of that same `u32` offset.
`byte_loop_increment` proves that a strict bound and a `u32`-sized length make
the increment agree with checked addition. LLBC shape recognition and the
stable JavaScript typed-array contract are part of the compiler boundary.
Native/JS fixtures test overflow, guard order, and an index into a different slice.

## Compiler output size

Run `python3 tools/todo_size.py --all` after verification. Counter and scanner
include their scalar runtime files. TodoMVC uses the browser bundle. Gzip counts
one stream per served file.

| Output | Before raw | After raw | Before gzip | After gzip |
| --- | ---: | ---: | ---: | ---: |
| Counter | 1,657 | 1,589 | 748 | 743 |
| Scanner | 1,436 | 1,267 | 705 | 655 |
| TodoMVC | 30,422 | 30,312 | 7,189 | 7,164 |

## Typed browser host boundary

`proof/BrowserBoundary.lean` defines an abstract host value representation,
the types admitted by each DOM call, and decoders into Rust-shaped values. Its
`admitted_call` theorem relates an accepted result to both argument and result
decoding. `checked_u32_preserves_exact_value` identifies the exact bounded
integer (or `-0` for zero), and `malformed_snapshot_recovers` checks the optional snapshot
fallback. The platform contract covers arity, `u32`, Boolean, well-formed
text, unit, and the todo snapshot and its optional form.

Lean emits the checked import manifest and guard wrappers. The wrappers for
the 52 `js-dom` calls use Oxc-built dispatch generated from Web IDL and the
binding policy. The build compares the generated signatures with the Lean
manifest. TodoMVC's JSON storage uses separate host operations.
The emitter compares each used import's manifest entry with the actual Charon
LLBC signature and retains its symbol. The wrapper checks arguments before
the platform call and checks the returned value before admitting it to compiled
Rust. An invalid optional storage result becomes `None`. The build changes a
generated result signature and checks that the emitter rejects it. Node also
injects a wrong-type JS return value and tests malformed input and snapshots.

The guards themselves are data. `proof/BrowserGuards.lean` describes each
guard as a list of steps over a small set of JavaScript tests, prints
`dom-checked.mjs`'s guard functions from that description, and runs it on
`JsVal`, a model of the JavaScript values that can reach the boundary.
`proof/BrowserGuardsSound.lean` proves `guard_sound`: for every shape a call
uses, the guard returns the value unchanged when `decode` accepts the wire value
it stands for and throws a `TypeError` otherwise. `optionalSnapshot_sound`
proves that the storage read guard never throws and returns a value that
decodes the same way, and `calls_guarded` checks that every call's arguments and
result fall under one of the two. The proof found one place where the earlier
hand-written guards and `decode` disagreed: one-field records were counted
with `Object.keys`, so a non-enumerable own property could hide. The printed
guards fix it. The `u32` guard admits `-0` on purpose, because stored
snapshots keep it; the wire model has a `negZero` value that `decodeU32` reads
as `0`, while `i32` rejects it.

The proof covers the model. That each test prints to JavaScript meaning what
the model says is checked, not proved: `tools/browser_guards_diff.mjs` runs the
printed guards in Node and the Lean model on the same edge cases and random
values, and `tools/test_browser_guards_mutants.py` plants 15 bugs in the
printed guards and checks that the comparison catches each one. The model
assumes boundary values are plain data: no getters, proxies or changed
prototypes.

TodoMVC's storage round trip is proved too. `proof/BrowserJson.lean` models
`JSON.stringify` (`print`) and a fail-closed `JSON.parse` (`parse`) on `JsVal`;
`proof/BrowserStorage.lean` proves `snapshot_roundtrip`: for every snapshot,
the text `dom_write_json` stores parses back to the same object, and the
`optionalSnapshot` guard on `dom_read_json`'s result hands Rust `Some` of the
same snapshot. The JSON model leaves out what a snapshot never contains
(fractions, exponents, integers past 2^53, escaped surrogates) and says so
rather than guessing. `tools/browser_storage_diff.mjs` checks `print` and
`parse` against V8 on random values, their printed text and mutated text,
including syntax errors. It found that V8 prints integers from 10^21 up with
an exponent, which the model now leaves out. Trusted: that `localStorage`
returns the text it was given, and that emitted code builds the stored object
in the shape `encodeSnapshot` describes.

The Lean result assumes Charon's LLBC is faithful, the emitter implements the
decoded signatures, and the JS predicates implement modeled wire types for
ordinary data objects. Browser classes, handle lifetime, array and string
operations, DOM effects, and actual application behavior are exercised through
JavaScript and Chromium tests. Formal DOM semantics and compiler-wide type preservation are open roadmap items.

`proof/BrowserRuntime.lean` models the scope machinery of the platform
runtime: `start` and `stop`, the `scope.dispatch` queue and `drain`,
`scopeCall` frames and their handles, Function handles and their kinds, and
the listener, timer and fetch keys that `stop` disposes. An application is a script of `js-dom` calls
per callback, and the host is a small DOM (listener lists with the DOM's
duplicate and removal rules, one-shot timers, fetches it settles or aborts). `proof/BrowserRuntimeSound.lean`
proves, over this model, that every state the host sees after `start` and any
host steps is good (`runAll_good`): the runtime's own listener and timer lists
cover everything the app put on the host. So `stop`, even when `unmount`
panics, and a failed `start` leave no listener, timer or pending fetch of the app on the
host, and after `stop` no event, timer or settling fetch runs a callback or logs anything
(`quiet_after_stop`). That the model matches the JavaScript is checked, not
proved: `tools/browser_runtime_diff.mjs` runs the real `start` from
`dom-checked.mjs`, with the generated `dom-idl.mjs`, on a stub DOM with the same
rules and compares the callback log and the host's final listeners and timers,
and `tools/test_browser_runtime_mutants.py` plants 17 bugs (callbacks after
`stop`, nested callbacks, LIFO queue, listeners or timers left after `stop`, and
others), all caught.

## Concrete LLBC Option

`proof/LlbcOption.lean` checks the two target layouts used by the LLBC emitter.
For every payload type, constructing an Option and interpreting its JavaScript
layout preserves both the selected arm and the payload, including
`Some(None)`. The proof writes the Rust emitter's variant tags, constructor
syntax and payload property. The build rejects stale bindings and a mutation
that selects JavaScript null for LLBC Some.

The emitter checks that the decoded type names Charon's standard Option, that
the match contains its two distinct variants, and that the payload field
belongs to Some. This boundary assumes Charon's LLBC variant interpretation
and JavaScript's null comparison, property read and record semantics. Node
checks the emitted nested Option representation. Chromium exercises the
nullable DOM lookup path in the real app.

## Enums with payloads

`proof/LlbcEnum.lean` checks the layout of local enums outside the fieldless
`#[repr(u32)]` subset. A variant lowers to `{ $tag: "Name", field: value }`,
with positional fields under Charon's `_0`, `_1`, … names. For well-formed
declarations (distinct variant names, distinct field keys), the proof shows that
the emitted `switch (x.$tag)` picks the arm, or the fallback, that Rust's
`match` picks, that each field read returns the constructor's payload, and that
distinct values lower to distinct objects. The tag key cannot be a field name
because it is not a Rust identifier, which a `decide` check states. The proof
writes the emitter's tag key, the build rejects stale bindings, and a mutation
to the field-like key `_tag` is rejected.

The emitter checks variant names and field keys are identifiers, refuses
`__proto__`, generic and foreign enums, and resolves every label and projection
against the declaration. Public enum inputs pass a generated guard that accepts
only own `$tag` and field properties of the lowered shape. Node compares
native Rust with the emitted module (`tools/payload_enum.mjs`).

## Result and `?`

`proof/LlbcResult.lean` checks general `Result<T, E>` values, which use the
`{ ok: T } | { err: E }` layout of host results, and the lowering of `?`.
`lowering_preserves_match` shows the emitted `Object.hasOwn(x, "ok")` test
selects Rust's arm with the right payload, and `lower_injective` that Ok and
Err stay distinct. `try_lowering_correct` covers `?`: Rust's
`match Try::branch(r) { Continue(t) => rest(t), Break(e) => return from_residual(e) }`
equals the emitted code, where `branch` is the identity, `Continue` reads
`x.ok`, the residual is `x` itself and `from_residual` builds
`{ err: from(x.err) }`, for every value and conversion, provided the rest of the
function is lowered correctly. A mutation that stores Err under the Ok key is
rejected.

The emitter admits `?` only for `ControlFlow<Result<!, E>, T>` from
`core::ops::control_flow`, checks the type arguments of `branch` and
`from_residual` against their operands, and accepts the reflexive
`impl<T> From<T> for T` (lowered to the identity) or a local non-generic
`impl From<E> for F` (calling its `from`). Node compares native Rust with the
emitted module (`tools/result_try.mjs`).

## Readable TodoMVC bundle

The compact profile forwards literals and local references within a block. It
moves a single-use expression only to the next consuming statement and
preserves the order of other observable reads and calls. The Vec push helper
looks up the JavaScript method after argument evaluation. Node replays host
calls and checks exception order in both profiles. The browser suite runs the
linked TodoMVC module.

The Lean checks apply at generation and lowering, including the emitted
browser contracts and the concrete Option mapping. The compact emitter and
pinned esbuild linker are trusted transformations. The suite continues to
validate the separate counter artifact through its existing Lean parser and
checks the shipped TodoMVC with Chromium.
