# Compiler roadmap

Keep Charon LLBC as the compiler input, emit JavaScript ES modules directly, and
retain Charon → Aeneas → Lean for properties of Rust programs. Work through the
following milestones in small PRs, starting with the first unfinished one. Every
PR records the Rust constructs accepted, behavior proved in Lean, behavior tested,
and rejected cases; `.github/PULL_REQUEST_TEMPLATE.md` supplies those fields.

## Delivery order and landed baseline

The current baseline includes verified scalar expression emission, Aeneas counter
bounds proofs, and JavaScript translation validation of the shipped counter and
scanner modules. Each checks one complete AST under an abstract target semantics;
neither proves the generic LLBC operation-to-JavaScript mapping. Lean also proves
TodoMVC model invariants (unique, never-reused task IDs) over the Aeneas
translation of `src/todo.rs`.

| Milestone | Status and scope | Acceptance check |
| --- | --- | --- |
| **1. Reproducible CI** | Landed. The pinned Linux workflow runs the full suite from a clean checkout. See [ci.md](ci.md). | Clean checkout installs pinned toolchains, runs every existing proof/test including translation-validation mutations, and reproduces tracked proof artifacts. |
| **2. Verify the real compiler mapping** | The checked `u32` addition case uses Lean-generated bindings verified during the build. See [emission-proof.md](emission-proof.md). | Routing addition to subtraction fails the Lean proof. The standalone fixture exercises the mapping through Charon, the Rust emitter, and JavaScript. |
| **3. Scalars and branching** | The first slice covers `bool`/`u32` equality, short-circuit Booleans, and `u32` matches. Define evaluation order, integer width, overflow, and panic behavior before further arithmetic. | Lean checks modeled equality, short-circuit behavior, and arm selection. Native/JS fixtures compare branching and panic behavior. |
| **4. Streaming Markdown scanner** | The first [scanner slice](scanner.md) counts line-start single-hash heading markers. It drives loops, `break`, `continue`, borrowed bytes, and checked indexing. Add enum state, `Option`, and `Result` when the scanner requires them. | Check native and JS parity across chunk boundaries, prove the phase invariant through Aeneas, and track generated output size against handwritten JS. |
| **5. Text, collections, and browser bindings** | The [TodoMVC slice](todo-demo.md) compiles the model, view and controller from Rust and uses a small typed DOM crate with nullable lookups and listener cleanup. General UTF-8 offsets, richer DOM APIs and compiler-wide type preservation remain open. | Native/JS parity, Chromium TodoMVC and npm interop, and Lean-generated host guards matched against the actual LLBC signatures. |

## Syntax progression within the later milestones

Rust already parses and type-checks the source. The table below records the
current subset and the planned constructs and tests.

| Milestone | Rust examples | Behaviour to implement | Acceptance check |
| --- | --- | --- | --- |
| **Current subset** | `if n < 10 { n + 1 } else { n }`, `Counter { count }`, `counter.update(true)`, `x == y`, `a && b`, `match mode { 0 => 1, _ => 2 }` | Boolean branches and short-circuiting, `bool`/`u32` equality, `u32` matches, checked `u32` arithmetic and remainder, `u32`/`i32` bitwise operators and shifts (panicking on oversized amounts), `wrapping_*` and `checked_*` add/sub/mul/neg/shifts/div/rem on `u32`/`i32` (private `Option` results), `i32` arithmetic that panics like Rust with overflow checks, IEEE `f64` arithmetic, `<`/`<=`/`>`/`>=` on `u8`/`u32`/`usize`, `!` on `bool`, `as u8` truncation, `i32`/`f64` comparisons, matches and casts (saturating float-to-int), scalar fields, scalar `const` items (literals inlined), `for` loops over `a..b` and `a..=b` (`u32`/`i32`/`usize`) with `.rev()`, `.step_by(n)` and `.enumerate()`, `for` over arrays and slices of scalars, 32-bit (wasm32) `usize` arithmetic, private `Option` of scalars and scalar tuples with `if let`/`_`/guarded arms, automatic owned-collection subset for crates using `String`/`Vec`/`&str`/`&[T]` (`push_str`/`+=`/`clear`, `==`, `contains`, `to_string`, `pop`, `for x in &v`), `unwrap`/`expect`/`unwrap_or` on those and on `Result`, closures (called directly, through `F: Fn*` generics, or as `Option::map`/`and_then`/`filter`/`is_some_and`/`is_none_or`/`map_or`/`unwrap_or_else`/`or_else` arguments), `&mut` borrows of scalar locals and fields (JS get/set cells), direct calls, a local mutable record borrow, fixed `u32` array indexing, literal panics and mapped host calls. | Counter proof, native/JS counter and branching comparisons, browser DOM and npm test, panic recovery, native/JS `i32` and `f64` comparison (`tools/signed_float.mjs`), native/JS remainder, bitwise and shift comparison (`tools/bit_ops.mjs`, model `proof/ScalarBitOps.lean`), native/JS wrapping and checked comparison (`tools/wrapping_checked.mjs`, model `proof/ScalarWrapping.lean`), native/JS ordering and negation comparison (`tools/compare_not.mjs`, model `proof/ScalarCompare.lean`), native/JS const item comparison (`tools/const_items.mjs`), native/JS range loop comparison (`tools/ranges.mjs`, model `proof/ScalarRanges.lean`), native/JS iterator and Option-arm comparison (`tools/iterators.mjs`, model `proof/ScalarIterators.lean`), native/JS String and Vec boundary comparison (`tools/collections.mjs`, no Lean model), native/JS unwrap comparison (`tools/unwrap.mjs`, model `proof/ScalarUnwrap.lean`), native/JS closure and Option combinator comparison (`tools/closures.mjs`, no Lean model), unsupported `rotate_left` and `i64` match rejection. |
| **1. Further scalar operations** | `x.rotate_left(3)`, `u8`/`u64` arithmetic | Bit operations and arithmetic with explicit width and overflow mode. Preserve evaluation order. | Table-driven native/JS comparisons for divide by zero, signed limits, shifts, and overflow. |
| **2. Loops and borrowed input** | `while i < bytes.len()`, `break`, `continue`, `bytes[i]`, `&bytes[start..end]` | Emit structured LLBC loops, labelled jumps, lengths, checked indexing and borrowed byte slices. Preserve aliasing for every accepted operation. | Port a streaming Markdown scanner that walks byte chunks. Replay whole inputs and varied chunk boundaries against native Rust. |
| **3. Domain state and error handling** | `enum Phase { Text, Fence(u32) }`, `if let Some(x) = token`, `input.parse_result()?` | Concrete `Option` uses a Lean-checked mapping for nullable DOM lookups. Fieldless `#[repr(u32)]` enums support typed action codes, including local `TryFrom<u32>` implementations with `Error = ()`. The default emitter lowers local non-generic enums with `u32`, `bool`, record or enum payloads to `{ $tag, ...fields }` objects with a Lean-checked layout, including nested and tuple patterns, fallback arms and guarded public inputs. General `Result<T, E>` lowers to `{ ok } | { err }` and `?` to a property test with no allocation, converting errors through the reflexive or a local `From`, with Lean-checked semantics. `unwrap`, `expect` and `unwrap_or` lower to small checked helpers; other `Result` methods (`map`, …) remain. | Compile a parser state transition with several variants, compare native and browser output, and prove a real invariant on the extracted state. |
| **4. Text and allocation** | `&str`, `String::push_str`, `Vec::push`, `text.as_bytes()` | Specify UTF-8 byte positions and string boundaries. Add the collection operations the parser uses, then define clone, move and drop behaviour for supported values. | Unicode, split UTF-8 sequences, end-of-input flushing, overlapping borrows and alias-sensitive differential fixtures. |
| **5. Browser and npm interfaces** | `element.set_text_content(text)`, listener registration, an imported library call returning a structured value | Typed host signatures, nullable values, receiver calls, callback lifetime and generated bindings for selected Web IDL interfaces. | Use generated bindings with a real DOM element and npm library. Test missing elements, event removal and thrown JS errors. |
| **Generics and traits** | `fn f<T: Trait>(...)`, `struct Pair<T>`, default and supertrait methods | Landing in the default emitter: [monomorphisation with static dispatch](../emitter/GENERICS.md) over the LLBC Aeneas also extracts. `dyn Trait` is next. | `tools/generics.mjs` native/JS parity, refusal fixtures, and `proof/GenericsDispatch.lean` over the Aeneas extraction. |
| **Later, once workloads need them** | stored or returned closures, `async fn` | Decide captures and async scheduling based on concrete code. Named `fn` items already cross the checked host boundary as DOM listener and timer callbacks that take the application state as `&mut`. | A representative workload for each feature with native/JS parity, plus compiler errors for unsupported cases. |

Prefer the next feature the Markdown slice actually needs. Borrowed byte scanning
can precede the full text model. Until their semantics are defined and tested,
keep general raw pointers, Rust unwinding, threads, and broad `std` support outside
the accepted subset. Broader trait, async, and standard-library support must be
justified by a concrete workload.

## Shared Core/Oxc conformance target

The target is the existing emitter at PR 6's base, including its accepted Rust
constructs, public admission/error behavior, TypeScript declarations and browser
integrations. It is not all Rust, byte-identical JS text, or completed formal
verification. Existing deliberate rejections stay rejected unless separately
approved as language extensions. Fixture parity alone does not prove universal
compiler preservation.

| Existing-emitter capability | Shared LLBC frontend | Shared Aeneas frontend | Shared Core/Oxc work still required |
| --- | --- | --- | --- |
| Primitive u32/Boolean parameters/results, aliases and declarations | Implemented | Implemented | Retain boundary, signed-zero and exception ordering regressions |
| Checked u32 add/sub and comparisons | Implemented | Implemented, including shared bind continuations | General environment/Core preservation proofs remain open |
| Boolean equality/not and short-circuit control | Implemented for call-free scalar expressions | Implemented with source certificates | Retain effectful short-circuit and unused-overflow regression tests |
| Literal u32 matches with evaluated-once subjects | Implemented for call-free scalar subjects | Implemented for literal matchers with an exhaustive fallback | Helper calls require closed-unit mode; borrowed subjects require reference lowering; resource limits remain |
| Unit values and unit-returning functions | Implemented | Implemented with source certificates | Public Unit arguments stay rejected, matching legacy; general environment/representation proofs remain open |
| Direct calls and unit-returning helpers | Implemented for local nongeneric scalar helpers, including self/mutual recursion; cleanup effects refuse | Implemented for closed monomorphic scalar declarations, including partial_fixpoint recursion, with compositional body/callee certificates | General recursive module/source-to-Core preservation and resource equivalence remain open |
| Scalar records, projections and local mutable borrows | By-value nongeneric named/nested records, including nominal empty records, implemented; mutable references refuse | Named/nested immutable record values and private calls implemented with actual-source certificates, including nominal empty records | Public record inputs still refuse; shared mutable storage and alias-preserving reference lowering remain. Public results are fresh snapshots |
| Fixed arrays, borrowed bytes/slices, u8 and bounded usize uses | Missing | Missing | Types, indexing/bounds, casts, lengths and alias/slice lifetime semantics |
| Structured loops, break and continue | Structured scalar/record loops, nested break/continue targets and definite initialization implemented | Named scalar/Unit loop headers now exported with automatic whole-source/byte certificates; fresh tests cover swaps, captured unused overflow, Boolean state/results, matches, private calls, conditional panics and nested loops | Cyclic Core dispatch and simultaneous transfers implemented. Product/record-valued Aeneas loop results and reference-backed source cases remain; actual graph/SSA/Core/Oxc preservation remains open |
| Owned strings/vectors and supported clone/drop operations | Missing | Missing | Text/collection operations and ownership/alias contracts used by TodoMVC |
| Concrete Option, repr(u32) enums and supported TryFrom results | Core has a general `Option<T>` with the legacy `null \| { value }` layout. LLBC lowers `Option<u32>`/`Option<bool>` construction, copies and matches; record payloads keep the private optional-record carrier. Aeneas exports `Option<u8/u32/bool>` results, constructors and matches with kernel-checked source certificates (`tools/aeneas_options.mjs`) | Missing | `Option<String>` needs source move/drop analysis; Aeneas option parameters, record fields and loop states are refused; public Option inputs, enums with payloads and TryFrom remain |
| Strings, host imports, receivers, callbacks and DOM handles | Missing | Missing | Core/Oxc has checked host capabilities lowered to authorized named ESM imports, which own their result checks; the LLBC frontend reaches them for checked primitive DOM members. `Result<T, DomError>` contracts and callbacks with their lifetime remain |
| Scanner and TodoMVC through the shared backend | Missing | Missing | Replay all existing native/browser fixtures, then opt-in application builds |
| Production defaults use shared code generation | The no-flag build selects the shared counter. `JS_BACKEND=shared` also selects shared TodoMVC. The scanner remains on the legacy emitter. | Not enabled | Measured in [benchmarks.md](benchmarks.md): TodoMVC is 1.5× larger after minifying and gzip (1.32× with compact-control, which now matches its interactive speed), and the default profile's scanner is 27× slower. Close the size gap, and get capability/admission/error parity and review, before switching |
| Resource/admission limits | Narrower than legacy | Narrower than legacy | Remove demonstration limits or define compatible, tested resource policies |

The compiler implementation is Rust/Lean/Oxc. Python remains in 13 verification,
proof-preparation, mutation and reporting scripts as of PR 6; the supported full
build still needs Python. Removing that tooling dependency is separate from
behavioral compiler conformance and must not be described as already complete.

## Deferred tooling

**Parallel Lean proof workers.** Closed PR #74 (branch
`feature/shared-backend-proof-workers-unsigned`, `tools/proof-workers/`)
prototyped running the proof gate's Lean drivers in a bounded worker pool,
with dependency barriers, per-invocation identity and resource accounting, and
a comparison against a complete serial reference run. A nine-run cohort on one
machine matched the serial artifacts with two workers. It was never wired into
CI and is about 700 commits behind main. Revisit it if proof CI time becomes
the bottleneck; the measured policy is machine-specific and would need
re-measuring.
