# Streaming Markdown heading marker scanner

The [Rust scanner](../src/scanner.rs) counts unindented, single-hash heading
markers of the form `# ` at the start of an LF-delimited line. It treats
indentation, fenced code and other Markdown constructs as ordinary bytes.

`dist/scanner.mjs` exports `scan(chunk, phase, headings)`. Start both numbers
at zero. Pass a `Uint8Array` and feed the returned state into the next call.
Phase `0` is the start of a line, `1` follows a line-start hash, and `2` is
the rest of the line. A marker can span two chunks.

```js
import { scan } from "./dist/scanner.mjs"

const bytes = new TextEncoder()
const first = scan(bytes.encode("#"), 0, 0)
const next = scan(bytes.encode(" Heading\n"), first.phase, first.headings)
// next.phase is 0 and next.headings is 1
```

The scanner borrows the chunk without copying it. Its length and contents
must remain stable during the call. The length, phase and heading count must
fit in `u32`. Counting another heading past `u32::MAX` throws `Error("Rust panic")`.

## Emitted output

The [build](../tools/build.sh) extracts Charon LLBC and passes it to the shared
`scalar-unit-emit llbc` compiler with [scanner-scalar-unit.json](../scanner-scalar-unit.json)
and the `backend-js/compact-control` feature. The [installer](../tools/install_backend.py)
publishes this module and its TypeScript declaration as `dist/scanner.mjs`
and `dist/scanner.d.mts`. The default shared CLI built with the same feature
and [scanner-bindings.json](../scanner-bindings.json) must reproduce both files
byte for byte.

The installed module checks the byte view and both input numbers before
entering a loop. Each iteration checks the offset against the chunk length
before the byte read. A local helper checks both offset and heading-count
increments. The wrapper converts the private result pair to an object with
`phase` and `headings` fields.

| Scanner | Module bytes | Runtime bytes charged | Total raw bytes |
| --- | ---: | ---: | ---: |
| Installed compact LLBC | 1,503 | 182 | 1,685 |
| Compact Aeneas comparison | 1,718 | 182 | 1,900 |
| Historical add-only reference | 1,085 | 182 | 1,267 |
| [Handwritten comparison](../tools/scanner_reference.mjs) | 698 | 0 | 698 |

Both compact modules embed checked addition and have no runtime imports.
The 2 KiB budget still charges each for the 182-byte `scalar-add.mjs`
published alongside the scanner. The [size checks](../tools/scanner.mjs)
also report gzip measurements separately.

The build retains the historical scanner under
`target/legacy-reference/dist/scanner.mjs` for comparison. Its readable
loop uses `while (offset < chunk.length)`, a plain offset increment and
checked addition imported from `./scalar-add.mjs` for the heading count.
The [ordinary shared dispatch profile](shared-scanner-proof.md) is another
separately checked output of 17,580 bytes.

## Proof and comparison

The [bounds proof](../proof/ScannerBounds.lean) shows that the Aeneas model
terminates normally and preserves phase in `0..=2` given a valid input phase
and room for up to one heading per byte. The invariant bounds the offset
and the sum of headings already counted and bytes still to read.

The focused `python3 tools/validate.py scanner --aeneas-dir "$bundle"`
command rebuilds the prerequisites and compares the compact CLI output
with the installed files. The [JavaScript tests](../tools/scanner.mjs) compare
native Rust with the installed scanner, ordinary shared outputs, historical
variants and handwritten JavaScript across 151 chunkings. Cases include
empty chunks, splits inside UTF-8 characters, split heading markers, initial
states and overflow. Additional tests cover guard order, saved comparisons,
index bounds and TypeScript declarations.

[Full verification](../tools/verify.py) adds the [compact proof replay](compact-scanner-proof.md)
and Chromium checks on the accepted bytes. Lean compares the exact installed
module text with its rendering of a structured loop and proves agreement
with `MarkdownModel.scan` for stable byte views under the stated model
assumptions. Starting at phase and count zero, scanning any chunking of the
same stream counts the same line-start markers, with a panic on count
overflow.

The generated [JsCore certificate](../proof/generated/ScannerArtifact.lean)
reads the installed `dist/scanner.mjs`. It proves the
[scanner and stream claims](translation-validation.md#the-scanner-build)
from the parsed program. A separate rendering check establishes
[byte equality](../proof/CompactScannerBytes.lean) and
[model theorems](../proof/CompactScannerArtifact.lean) on the same module.

The public export is `scan` with three parameters. The legacy reference
emitter now uses `$f_scan` internally. Its private declaration and the
local side of the export are the only two spellings normalized for the
frozen byte check. The installed shared implementation has its own exact
byte check and makes no guarantee about private names.
