# TodoMVC borrowed text in the Aeneas path

The opt-in exporter mode `--closed-calls --borrowed-text` and manifest boundary
`checked_rust_text` admit direct borrowed text parameters. The JavaScript
entry checks primitive, well-formed strings and bounds their UTF-8 byte count
before entering Core. Borrowed results and borrowed record fields remain
outside admission. The ordinary scalar boundary still refuses public strings.

The pinned Aeneas `Str` is `Slice U8`. Its logical type admits the invalid
single-byte value `0xFF`. The supplied text model checks UTF-8 before producing
a string and proves that decoding preserves the input bytes exactly. The
reverse direction uses the pinned `toStr` construction and preserves the exact
UTF-8 byte values of the logical string.

The pinned extractor's `-split-files` mode emits a template for external
definitions. The adapter fills the exact Rust annotations and Lean signatures
for `str::is_empty`, `str::trim`, and `String::from<&str>` using the checked
definitions in `proof/AeneasBorrowedText.lean`. It keeps the extracted function
bodies and leaves other external declarations subject to the original
admission checks. Lean certifies the fixture bodies against these supplied
definitions and checks their exact interchange bytes. Native Rust, Core and
Oxc tests cover the behavior of the actual Rust library operations represented
by those definitions.

Trimming uses Rust's Unicode White_Space set. It removes U+0085 and preserves
U+FEFF, combining marks and embedded NUL. The tests cover every member of that
whitespace set, unpaired UTF-16 surrogates, coercible objects, and malformed
UTF-8. The existing owned-text conversion remains the Core operation for
`String::from<&str>`.

With the text definitions in place, the actual extracted `TodoCoreModel.add`
gets through borrowed text and refuses the polymorphic call to
`Aeneas.Std.alloc.vec.Vec.push`. It produces neither an interchange document
nor a certificate. The existing scoped LLBC vector append is a separate Core
storage operation. Admitting the functional vector return from `Vec.push`
needs its own typed Aeneas lowering and source evidence. The public
`Result (Bool × Model)` and the model's vector and enum parameters remain
separate admission checks.

## Focused receipts

Use the compiled local Lean stage and matching pinned frontend and rebuilt Rust
binaries. The probe records tool and source hashes, process results, and artifact
hashes in a fresh directory.

```sh
node tools/aeneas_borrowed_text.mjs STAGE BUNDLE LEAN EMITTER CHECKER
```

The initial diagnostic at compiler checkpoint `dcd9f4c` reproduced the nominal
`Aeneas.Std.Str` refusal, the three generated axioms, and the independent public
product refusal. Its unchanged extraction and eight native TodoMVC cases can
be replayed separately with `tools/aeneas_todo_text_probe.mjs`.
