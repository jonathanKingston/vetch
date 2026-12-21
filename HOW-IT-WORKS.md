# How Rust becomes a JavaScript module

A browser button and a native program need the same rule. Pressing **+** at
ten should leave the count at ten. You can write that rule once in Rust,
compile it natively and import it as ordinary JavaScript in the browser.
The page still owns the click handler and the display.

```js
import { update } from './dist/counter.mjs'

update(9, true)   // 10
update(10, true)  // 10
update(11, true)  // 11
```

That last result matters. The counter **stays within bounds if it starts
within bounds**. It accepts 11 as a valid unsigned integer and leaves it
alone on an increment. A TypeScript declaration can tell you that the
result is a number. A proof can tell you which numbers are possible.

## One source, two questions

![The default counter build splits at Charon LLBC. The emitter produces JavaScript and Aeneas produces a Lean model. Lean checks the files against the model.](docs/counter.svg)

**What should happen?** Charon reads the Rust compiler’s representation
and writes `counter.llbc`, a structured description of the branches, calls
and assignments. Aeneas turns it into functions in Lean, a language for
writing programs and checking proofs. The [bounds proof](proof/Bounded.lean)
shows that a count from 0 to 10 stays in that range after either operation.

**What will the page import?** The default emitter reads the same LLBC.
It writes `counter.mjs` and a TypeScript declaration file. The module imports
`scalar.mjs`, a small library of comparisons and checked arithmetic generated
by a [Lean program](proof/ScalarEmitMain.lean).

## Follow one click

Here is the increment branch in [the Rust source](src/update.rs).

```rust
        if count < 10 {
            count + 1
        } else {
            count
        }
```

Charon makes the intermediate values explicit. The emitter gives these
temporary values short names. In this excerpt from the generated
`dist/counter.mjs`, `v1` holds the incoming count and `v0` holds the result.

```js
  v5 = v1;
  v4 = $lt(v5, 10);
  if (v4) {
    v6 = v1;
    v7 = $add(v6, 1);
    v0 = v7;
  } else {
    v0 = v1;
  }
  return v0;
```

At nine, the comparison succeeds and the helper adds one. At ten, execution
takes the other branch and never calls the helper. The [bindings](bindings.json)
give Rust’s `update_count` the public name `update`. A second export,
`update_mut`, constructs a local record, calls a method that mutates it and
returns its count. Both take a number and a flag, as `dist/counter.d.mts` shows.

```ts
export function update(count: number, increment: boolean): number;
export function update_mut(count: number, increment: boolean): number;
```

### Try the boundary

Follow [Rebuild and verify](README.md#rebuild-and-verify) for the pinned
tools and build. From the repository root, run this in a shell with Node.

```sh
node --input-type=module <<'JS'
import { update, update_mut } from './dist/counter.mjs'
console.log(update(9, true), update(10, true), update(11, true))
console.log(update_mut(0, false))
for (const args of [[-1, true], [4, 1]]) {
  try { update(...args) } catch (error) { console.log(error.name) }
}
JS
```

Expect `10 10 11`, then `0`, `RangeError` and `TypeError`. The guards require
an integer from 0 to 4,294,967,295 and a genuine Boolean. A panic inside
Rust takes a different path. For example, the [indexing fixture](src/host.rs)
reads a two-element array. Index 2 throws `Error("Rust panic")` in JavaScript.
The emitter discards the original message and skips Rust stack unwinding.

## What evidence comes with the files?

**Program proof.** Lean checks the range argument for all valid starting
counts and both flag values in the Aeneas model. That link to Rust assumes
the compiler, Charon and Aeneas translated the source faithfully.

**Artifact validation.** The [counter certificate](proof/generated/CounterArtifact.lean)
includes the exact text of both JavaScript files. Lean checks the parse and
how the two exports behave under [a model of JavaScript](docs/translation-validation.md#assumptions-shared-by-every-certificate).
For every unsigned 32-bit count and Boolean, each export returns the model’s
answer. This checks a particular output. A compiler change needs a fresh
check. To review a deployment, [replay the build](docs/translation-validation.md#running-and-testing)
and compare both files byte for byte with the deployed copies. A bundler
or minifier can produce a different program that needs its own evidence.

**Tests.** The [native comparison](tools/compare.mjs) exercises 30 transitions
per export. TypeScript checks declarations. Chromium drives the page, including
clicks after a panic. The [suite](docs/ci.md) also checks that the emitter refuses
selected unsupported operations. These runs sample real implementations.
Lean’s model assumes standard built-ins and leaves the browser engine outside
the proof.

The browser supplies part of the program. [Rust’s render function](src/host.rs)
expects a formatter that returns text and a setter that updates the named
element. The [host module](browser/host.mjs) uses D3 and the DOM to do that.
Their signatures and calling conventions form the host contract. Even a
correct count cannot make a missing DOM element appear.

## Which route am I looking at?

The build produces several files for comparison. The [counter certificates](docs/translation-validation.md#the-counter-builds)
identify exactly which modules each check reads.

- **Default · `counter.mjs`.** The Rust emitter writes JavaScript directly
  from LLBC. Keep `scalar.mjs` beside it.
- **Opt-in · `counter-core.mjs`.** Only the selected calculation passes
  through [Core IR](emitter/SCALAR-CORE.md), a typed intermediate language.
  Oxc builds and prints JavaScript syntax. The original emitter still handles
  the wrapper and its mutable record.
- **Experimental · `counter-shared-llbc.mjs` and `counter-aeneas.mjs`.**
  Separate frontends take LLBC or a program exported from the Lean model
  through [the shared backend](emitter/SHARED-UNITS.md). Here the backend
  also generates the public guards and exports.
- **Still open.** Extending those checks to every accepted Rust program,
  every translation step and the final optimised bytes requires further
  work. See the [conformance inventory](emitter/SHARED-CONFORMANCE.md).

## When is this worth doing?

For a browser-only rule that changes often, TypeScript with runtime checks
and tests is usually simpler. If you already distribute a Rust library as
WebAssembly and can load it in your target browsers, keeping that build may
avoid rewriting unsupported Rust. This route suits a small, reusable core
when you want ordinary ES modules and a precise property worth checking.
The costs are a restricted Rust subset, pinned tools and proof maintenance.

Two examples show how the property changes with the application.

- The [streaming scanner](docs/scanner.md) counts line-start heading markers.
  Split a hash and the following space across two chunks and it still counts
  the marker. Its own certificate covers the scanner and helper under byte
  and state assumptions, including what happens on count overflow.
- In [TodoMVC](docs/todo-demo.md#supported-rust-and-verification), Lean checks
  properties of task IDs in the Rust model. Browser tests exercise editing
  and rendering. The model proof stops before the generated UI and DOM.
