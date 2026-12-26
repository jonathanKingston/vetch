# What to reuse from the Topcoat spike

The spike at [commit f325bc9](https://github.com/GoldStrikeArch/topcoat/commit/f325bc9343a6d3c0804dcbecd880a3ec6fda4054) is [MIT licensed](https://github.com/GoldStrikeArch/topcoat/blob/f325bc9343a6d3c0804dcbecd880a3ec6fda4054/LICENSE). For this emitter, its most transferable assets are the examples and expected behaviour.

| Candidate | How to use it |
| --- | --- |
| **Rust behavioural fixtures** | Adapt small cases from `06_num` for fixed-width arithmetic, `04_iter_range` and `05_slice_index` for loops and slices, `01_option` and `02_result` for enums, and `14_str` for UTF-8. Preserve attribution when copying. Use native Rust output or the fixture's documented target-specific expectation as the oracle. |
| **Host interop checks** | Reuse cases for receiving a real object, calling a method with the correct JS receiver, distinguishing missing values, importing named and default exports, and emitting useful TypeScript. The Topcoat proc macro's transport is specific to its backend. Our LLBC emitter can use the same behavioural cases with explicit host imports. |
| **JavaScript AST and printer** | `backend/src/jsast.rs` is mostly self-contained. Its precedence, escaping and printer fixtures are useful references as our expressions become more complex. The Rust port still emits strings for its narrow subset. |
| **Control-flow structurizer** | The independent `structurizer` crate converts basic-block graphs into nested loops and branches. Revisit it if we choose unstructured LLBC or raw MIR. Charon already returns structured LLBC for the current pipeline. |

The Rust port adds no Topcoat build dependency. None of these components were copied into it.

![Topcoat fixture counts](topcoat-fixture-coverage.png)

## How coverage was measured

The plot counts direct `.rs` fixtures in the seven checked-in `examples/` test directories, excluding the two shared `prelude.rs` files and including expected-rejection cases. It is an inventory of test inputs. The suites overlap in the features they exercise, so the 107 fixtures do not form a denominator for Rust or MIR feature coverage.

I ran the spike's scripts on our Linux checkout using Rust `nightly-2026-07-28` and its default panic-handler mode. The original branch pins 27 July.

| Suite | Run result |
| --- | --- |
| Core/alloc and mini-core | **52/52** passed, including documented aborts and expected rejections. |
| Async and procedures | **6/6** compiled, and all **44** behaviour checks passed. |
| JS extern | All **67** behaviour checks passed across module and global bindings. The two generated JS snapshots differed from the checked-in files, including symbol hashes. |
| TypeScript declarations | All **29** structural checks passed. The byte-for-byte declaration snapshot differed. |
| Generated JS | **1/21** matched the expected generated snapshots on this checkout. |
| DOM/rendering | **0/25** completed the runtime check. The runner was missing the vendored `dom-expressions/src/constants.js` runtime module. |

These run results separate executable checks from exact output snapshots and from an unavailable DOM runtime dependency.
