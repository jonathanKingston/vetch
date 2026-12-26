# Aeneas typed empty-vector slice

This opt-in source stage recognizes the actual pinned `alloc.vec.Vec.new<T>` head and arity. It retains the element type and the exact nominal record layout, then lowers to the existing shared Core `VectorEmpty` operation. Compiler changes are Rust and Lean; no Core/backend semantics or production defaults change.

The functional model carries an explicit vector element tag and encodes the actual source view as `value.val.map encodeElement`. Owned `String` values are represented for record field codecs, including the unchanged TodoMVC `Task.title` field. No string primitive is added. The supported element types are U8, U32, Bool, owned String and admitted nominal records. Empty contents never supply a missing element witness.

Vector parameters (including vector-bearing record parameters) refuse pending a separate partial decoder with bounds/view laws. Nested vectors, Unit, pointer-dependent elements, references, vector operations and text/vector comparisons refuse. Existing product and registered-alias boundary guards remain in force; the product guard traverses vector record elements.

The unchanged retained TodoMVC `new_model` advanced from refusing `Vec<Task>` to refusing the actual `Filter` type. It still does not compile as a complete source unit in this checkpoint. The isolated fixture is explicitly a feature control, not a replacement TodoMVC implementation.

## Validation

`tools/build.sh` adds the model, guard tests and complete source/native/Core/Oxc/TypeScript harness, retaining every pre-existing command and flag. The harness uses fresh per-run directories and publishes its completion receipt only after all checks pass.

- 112 emitter test executions and strict all-target Clippy passed with isolated jobs2/debug-symbol0 outputs; authoritative full Linux verification remains separate.
- Node suite: 128 passed, one existing skip. Historical loop diagnostic receipts are retained; a fresh vector-aware receipt binds the new model and explicit rejection branches in the handwritten U32 test decoder.
- Six actual Rust fixture functions passed whole source/byte certificates (13 ledgers), a separately well-typed wrong-tag prefix, stale-byte rejection, coherent-byte positive control (7 ledgers), genuine wrong-source rejection and restored whole checking. The same six native/Core/Oxc results, six detached-return checks and TypeScript checks passed.
- Six actual Rust admission refusals and one explicitly synthetic elaborated-Lean operation refusal use exact captured classes, normal exit1, resource/process exclusions and paired JSON/certificate absence. The Std text-comparison case is a missing-unfolding boundary, not a text-equivalence result.
- The unchanged scanner replay passed its existing 6144 MiB kernel controls, 4,247 histories, 6,526 Core transitions, eight getter controls and profile refusals. Its interchange, JavaScript and declarations match the retained scanner cohort exactly. General dependency/fixture kernels retained 4096 MiB, j1, async=false and warnings as errors. This is correctness evidence, not a benchmark or full CI claim.

Small model laws retain the element tag, source vector view and constructor disjointness. They use standard Lean axioms, no custom axioms or `sorry`. Source/byte certificates do not close Charon/Aeneas extraction preservation, TypeFact/layout preservation, alias/heap semantics, JavaScript arithmetic/printing, host ABI or minifier bridges. Initial model-proof and harness-root failures remain failed attempts; no resource or process failure counts as semantic rejection.
