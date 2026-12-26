# Streaming Markdown heading marker scanner

The scanner counts unindented single-hash heading markers that begin with
`# ` at the start of an LF-delimited line. It carries the count and a three-value
phase across chunks. Phase `0` is the start of a line, `1` is immediately after a
line-start hash, and `2` is the rest of the line. Start the stream at phase 0
with count 0. The subset operates on bytes and treats Markdown constructs such
as fences and indentation as ordinary input bytes.

`dist/scanner.mjs` exports `scan(chunk, phase, headings)` and returns
`{ phase, headings }`. Pass a `Uint8Array` and feed the returned state into the
next call. The scanner borrows the chunk for the call without copying it. The
JavaScript contract assumes a genuine typed array whose contents and length
remain stable during that call. Chunks and offsets are limited to `u32`; adding
a heading past the maximum throws the same generic Rust panic as the counter.

## Emitted output

The regular build emits the scanner directly from Charon LLBC. Readable emission
uses source names, folds local copies and adjacent assignments, recovers a
canonical loop guard, and puts single-use comparisons directly in conditions:

```js
$loop0: while (offset < chunk.length) {
  byte = chunk[offset];
  offset += 1;
  // ... byte switch ...
  // case 32:
  if (phase === 1) {
    headings = $add(headings, 1);
  }
}
```

The loop rewrite accepts only an initial prefix of single-use unnamed locals
built from local/constant reads, supported widening casts, shared byte reborrows,
slice length and a final comparison. The switch must break the current loop on
false and do nothing on true. A checked operation, index, other call, source write
or intervening control flow prevents recovery. The expression runs once at every
loop test, including after a labelled continue and on the final false test.
Comparison forwarding crosses only ignored storage/fake-read statements before
an immediately following Boolean switch. Negation encloses the whole comparison.
The compact scanner uses the recovered bound for the first byte read and
offset increment when both refer to the same slice and offset, with only
the recognized local copies and casts between them. The slice entry check
bounds the length to a `u32` and the typed-array contract keeps it stable.
Other shapes retain the usual checked arithmetic and indexing, including the
heading increment.

| Unminified JavaScript | Module raw bytes | Runtime raw bytes | Standalone raw bytes |
| --- | ---: | ---: | ---: |
| PR #4 readable baseline | 1,412 | 474 | 1,886 |
| Guard/condition rewrite, original import (isolated measurement) | 1,270 | 474 | 1,744 |
| Rewrite with only checked-add imported from full scalar module | 1,226 | 474 | 1,700 |
| Rewrite with add-only scalar module | 1,230 | 206 | 1,436 |
| Compact guarded byte scan with add-only runtime | 1,085 | 182 | 1,267 |
| Handwritten scanner with input and overflow checks | 698 | 0 | 698 |

The default (non-readable) scanner remains 1,621 raw bytes. The standalone
prototype saves 450 bytes (23.9%) from PR #4. The handwritten reference is
unchanged. No minification, gzip, bundler or tree shaking is included in these
raw totals. The suite also reports gzip sizes (528/608 bytes for the standalone
module/module-plus-runtime, 525/649 for the shared variant, 328 handwritten).

`scanner-bindings.json` selects `checked_add_only: true`. The build generates
`dist/scalar-add.mjs` through `ScalarEmitMain.lean --add-only`, using the same
checked-add selection, expression and primitive implementation as `scalar.mjs`.
This option rejects any scalar operation needing another helper. Readable modules
using the full runtime import only checked addition when that is all they use;
modules needing other scalar helpers retain the full import.

If `scalar.mjs` is already loaded for another module, set `checked_add_only: false`
(or omit it). The scanner then adds 1,226 bytes and no runtime bytes, down from
1,412. The add-only variant would add 1,230 + 206 = 1,436 bytes to that application,
210 more than reusing the existing runtime. Counting the existing 474-byte module,
the shared application costs 1,700 bytes versus 1,910 with both runtimes. The
206-byte helper is a standalone saving, not a saving when the runtime is shared.

See [the handwritten reference](../tools/scanner_reference.mjs) for natural JavaScript.
The full suite measures both variants, checks scanner parity, verifies the
recovered guard/direct condition, and caps the standalone scanner at 2 KiB raw.

## Proof and comparison

The build feeds the same scanner LLBC to Aeneas and the emitter.
`proof/ScannerBounds.lean` proves the Rust model terminates normally and
returns a phase in `0..=2` given a valid input phase and enough room for up to
one heading per byte. Its loop invariant bounds the offset and the sum of the
headings already counted and the remaining bytes. The remaining byte count
strictly decreases on each continuation.

The JavaScript tests compare native Rust, default emission and both runtime variants, and the
handwritten reference across 151 chunkings. They exercise empty chunks,
splits between `#` and space, UTF-8 split within a character, initial state,
overflow, and a standalone checked index fixture. Additional regression cases check an effectful guard on empty input, its final
false test, continue paths, overflow, saved comparisons, and whole-comparison
negation (24 native cases). A synthetic LLBC mutation inserts a source write
between an unnamed comparison and its switch and checks that readable emission
retains the saved condition. A second mutation checks that guard recovery
leaves a temporary in place when the loop body reads it. TypeScript checks the
slice input and scalar-record result declarations. The bounds proof above
applies to the Aeneas model. The shipped `dist/scanner.mjs` is also translation
validated: Lean parses its exact text and proves that its `scan` export
implements the Aeneas model `MarkdownModel.scan` for every chunk and valid state,
and so keeps the phase bound above. Driven chunk by chunk from the initial state,
it returns exactly the number of line-start `# ` markers in the whole stream, for
any chunking (see
[translation-validation.md](translation-validation.md#scanner-javascript-translation-validation)).
The emitter's general loop lowering and readability pass are still covered only
by the differential tests.

The `scan` export and its three-argument signature are unchanged. The default
emitter names its private implementation `$f_scan`, so JavaScript reflection
(`scan.name`) and diagnostic stack frames may show that name instead of the
older `$rust_scan`. Import and call `scan` by its public export name.
