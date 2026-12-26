# TodoMVC vector append in the Aeneas path

The opt-in `--closed-calls --vector-append` source mode recognizes the pinned
`Aeneas.Std.alloc.vec.Vec.push` definition at its concrete element type. It
checks the vector, the item, and the result against the same vector layout.
The functional IR evaluates a fresh vector with the existing prefix and the
new item. Its Lean model bounds the result by `U32.max`, the dense-vector limit
in the candidate Core/Oxc operation.

`proof/AeneasVectorAppend.lean` relates the pinned source operation to an
append under that bound. The generated fixture certificates prove source
and callee equalities and the exact interchange bytes. They cover two
sequential appends, booleans, and nominal records. A coherent mutation that
repeats the first operand passes the byte check and fails the source check.
Public vector inputs still hit the existing decoder refusal. The mode
composes with `--borrowed-text` to probe the unchanged TodoMVC function.

## Opt-in shared compiler

The current compiler accepts a checked subset of functional append
documents through an explicit mode. Use the pinned exporter and check the
entire generated certificate before attributing a document to Rust.
The compiler validates the document independently of its provenance.

```sh
scalar-unit-emit aeneas unit.json selection.json output.mjs --fresh-vectors
scalar-unit-check --fresh-vectors aeneas unit.json selection.json
```

* With `checked_rust_scalars`, select closed functions taking Boolean and u32
  arguments. The first receiver must be empty. Every subsequent push must
  consume the previous result. Items are scalar parameters or flat nominal
  records built from them. Core validates the field layout and argument types.
* With `checked_rust_text`, export with `--closed-calls --borrowed-text --vector-append`.
  An authenticated `String::from(&str)` definition replaces the pinned Aeneas
  external during verification. A sequence may reuse a pure string copy.
  Each vector receiver must still be current. This uses the same Core producer
  and public string guard as the LLBC collection path.
* This mode excludes vector inputs, mutable state, branches, loops, private
  callees, hosts and pointer-dependent elements. It cannot replace the
  standalone public mutable Todo model. Unflagged compiler selection is
  unchanged.

For public fresh primitive and flat-record producers the backend recovers the parameter
indices of a linear append sequence. It follows direct copies and simultaneous
edge arguments. Only closed exports with no internal caller qualify. A fresh
array must consult its current push method at each call, discard the method
return value and return the receiver. The browser and Node controls cover
receiver identity and errors. Each flat row must be built from validated scalar formals and consumed once.
The public row object passed to the push method retains its identity.

The [fresh vector check](../tools/aeneas_vector_append.mjs) runs during the full
build with the staged Lean modules and existing compiler binaries. The
[ordered string checks](../tools/aeneas_fresh_text.mjs) reuse the existing Rust
sequence fixture. Both check source, callee and exact document certificates,
stale bytes, coherent false source claims, native results, Core execution,
repeat JS and declarations and strict TypeScript. The [records browser page](../browser/aeneas-records-test.html)
loads the resulting modules. The Lean lemmas cover bounded append and an
abstract sequence of observable pushes. Proofs of the Rust validator, JS
emission and native method behavior remain open.

## Historical runtime overlay

The shared `VectorAppend` operation from `8ff84d2` has a separate acceptance
receipt on the LLBC candidate branch. The historical Aeneas checkout refused the vector-append IR. The test-only overlay
copies the candidate's append rules and Oxc helper from that exact revision
into a temporary directory and connects them to the typed Aeneas node.
The overlay keeps the comparison isolated from the main LLBC worktree.

The unchanged `TodoCoreModel.add` gets through the text operations and
`Vec.push` in the source reifier. It next refuses the public
`Result (Bool × Model)` signature and produces no interchange or certificate.
The model's vector and enum parameters still require their own input codecs.
The fixture only establishes the bounded append case.

### Bounded replay

Build the candidate runtime in the temporary directory printed by the overlay
tool. Use a separate Cargo target directory, the pinned Charon/Aeneas bundle,
and a Lean stage built from this revision including `AeneasVectorAppend.olean`.

```sh
candidate=$(python3 tools/aeneas_vector_append_candidate.py)
cargo build --locked --manifest-path "$candidate/emitter/Cargo.toml" \
  --bin scalar-unit-emit --bin scalar-unit-check
node tools/aeneas_vector_append.mjs STAGE BUNDLE LEAN BASE_EMITTER \
  CANDIDATE_EMITTER CANDIDATE_CHECKER "$candidate/vector-append-candidate.json"
```

The replay records both runtime identities, the fresh source hashes, the
native/Core/Oxc rows, the proof and refusal logs, and the next unchanged
TodoMVC refusal.
