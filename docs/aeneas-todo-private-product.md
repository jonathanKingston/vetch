# TodoMVC private product evidence in Aeneas

An extracted Rust `&mut` function can return a functional product such as
`Result (Bool × ScalarState)`. The first component is the ordinary result. The
second is the updated value available on successful return. The ordinary public
exporter still refuses product signatures.

The opt-in `--private-product-results` flag on a closed-call export certifies
these results with the existing product and record encoding. The exact byte
certificate includes a `private_aeneas_result` envelope. The public emitter and
Core command-line checker reject that envelope. The changed mode leaves product
parameters, source-module ownership, and composite parameter decoders subject
to their existing checks.

The Rust fixture uses an actual `&mut` helper and an independently extracted
public observation function. The latter owns its receiver locally and returns
an ordinary nominal record. It uses the existing private product support and
runs through the normal native, Core and Oxc paths. A second Rust fixture path
writes a field and then traps on checked addition. The native observer still
sees the write. Lean checks that the extracted result is `Result.fail` with
no returned receiver. A mutable public entry would need a shared effect
representation that preserves the write before propagating the failure.

The unchanged TodoMVC `add` retains its ordinary public product refusal.
With the split extraction, the private adapter reaches the existing
source-module ownership refusal for records from `Todo.Types`. The combined
extraction with the checked borrowed-text definitions keeps Rust types and
functions in one module. Its first additional refusal is
`functional vector parameters require a separate decoder`. A separate enum
fixture reaches the corresponding enum-parameter refusal. Neither of those
refusals creates an interchange document or a certificate.

## Focused replay

```sh
node tools/aeneas_private_product.mjs STAGE BUNDLE LEAN EMITTER CHECKER
```

The tool records the fresh source and artifact hashes, Lean kernel output,
public rejection of the private envelope, and native/Core/Oxc observations.
A typed mutation that returns the old snapshot first passes the byte check
alone and then fails the source proof.

## Private vector and enum inputs

On closed-call exports, append `--private-vector-parameters` or
`--private-enum-parameters` after `--private-product-results`. To use
both decoders, put the vector flag first. These switches use the same private
envelope and keep the ordinary export signature checks in effect.

The vector decoder checks the exact element layout, the shape and type of each
element, and the decoded length against the pinned Aeneas `Usize` bound.
The closed fieldless enum decoder checks the nominal layout and the exact `U32`
tag observed on each source constructor. The Rust enum fixture includes tags
above the signed 32-bit maximum. Lean checks the decoder roundtrips and
soundness, the source and callee equations, and the exact JSON bytes.

    node tools/aeneas_private_decoders.mjs STAGE BUNDLE LEAN EMITTER CHECKER

The replay extracts both Rust fixtures and the unchanged TodoMVC `add`. It
checks malformed values and mismatched decoder evidence, and checks that
the normal emitter and checker refuse both private artifacts.

With both decoders enabled, the combined TodoMVC extraction reaches the source
equality check. The vector append in the emitted program fails at
`U32.max`, while Aeneas `Vec.push` can succeed there when `Usize.max`
is wider. The replay retains the failed unconditional source equation and
separately verifies the callee and JSON equations. A separate theorem checks
the source equality for the actual program under the explicit premise
`model.tasks.val.length < U32.max`. The vector-limit fixture proves the
append agreement below the cap and the disagreement possible at the cap.
The TodoMVC proof also checks the disagreeing append branch for a full model
when `Usize.max` is wider. Public `add` still fails product-signature admission.
