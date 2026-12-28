# Checked lookup in a private u32 array

The shared LLBC scalar unit admits the expression in [indexed_value](../src/host.rs)
and [palette](../tools/llbc_fixed_array_fixture.rs). For example, the former
returns 7 for index 0 and 11 for index 1. Input 2 is a valid u32 and raises
`Error("Rust panic")` at the bounds check. Input -1 fails earlier with
`RangeError("Expected a Rust u32")` at the public boundary.

[The leaf checker](src/llbc_unit/fixed_array.rs) requires a safe, public,
nongeneric `fn(u32) -> u32` and the full pinned Charon schedule for a private
array of 1 through 256 canonical u32 literals. It checks the array extent,
copies, cast to usize, shared loan, call and immediate dereference, including
the original local identities and unwind shape.
[The target resolver](src/scalar_core/vectors/index/fixed_array.rs) checks the
standard array and slice `Index` declarations, implementations and nested
witnesses, reusing the checked `SliceIndex` intrinsic. Neither the export
name nor the literal payload selects this path.

For this inline form Core constructs the literal
array, widens the checked input to usize, then uses the existing checked
`ArrayGet`. Index failure stops before the read. There is no new array ABI,
mutable access, escaping reference, arbitrary user-defined indexing, or
host authority. Other LLBC schedules require separate review.

## Immutable local bindings

[The local checker](src/scalar_core/private_arrays.rs) also handles safe,
nongeneric public functions with u32 or bool arguments and a u32 result.
A private immutable table can contain canonical u32 literals and moved
scalar temporaries. Each use must have a checked receiver, standard index
target, unique loan locals, a silent unwind and an immediate copy. Source
occurrence counts include unreachable paths. The array and borrow markers
never cross the public boundary.

Construction and indexing use Core `Array` and `ArrayGet`. Scalar control and
expressions use the ordinary LLBC pass, which keeps conditional reads on the
selected branch and checks overflow before the next effect. For example,
`table[(i + 1) as usize]` first checks the addition. At `u32::MAX` Core
reports overflow. At 2 with a three-element table it reports an out-of-bounds
index. Both are `Error("Rust panic")` in the public API. Mutable arrays,
escaping loans, loops and unrelated calls remain outside this local pass.

## Reproduce

From the checkout root, use the pinned Rust toolchain with the wasm32 target,
the staged host LLBC, and pinned Charon. Set `bin` to the directory containing
the built `scalar-unit-emit` and `scalar-unit-check` binaries. Once the existing
`CoreScalar.olean` and `CoreArrays.olean` are in `$staged`, run

```sh
node tools/llbc_fixed_array.mjs "$bin/scalar-unit-emit" \
  "$bin/scalar-unit-check" "$staged/host.llbc" "$aeneas/charon"
node tools/verify_llbc_local_arrays.mjs "$bin" "$aeneas/charon" dist \
  node_modules/typescript/bin/tsc "$staged"
LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" lean -j1 -DwarningAsError=true \
  --root=proof proof/LlbcFixedArray.lean
```

[The executable checks](../tools/llbc_fixed_array.mjs) compare native Rust,
Core and generated JavaScript for the original host input and the four-element
fixture extracted at both widths. They check repeated module and declaration
bytes, signed zero, invalid JS values, and 21 mutated LLBC inputs. Each mutation
must exit normally with status 1 and its expected diagnostic, leaving both
output files absent. A timeout or signal fails the test.

[The local tests](../tools/verify_llbc_local_arrays.mjs) extract ten local
array functions and five temporary array functions on each target. For
each width, 201 local and 160 temporary cases compare native Rust,
the reference pinned to `3769bd9c`, the Core interpreter, the no-flag
compiler and the compatibility adapter with canonical output. They
check failure order, strict TypeScript in both directions and repeated
bytes. Both CLI policies reject 16 malformed local and 15 malformed
temporary array inputs with exact diagnostics and no files.

[The Lean model](../proof/LlbcFixedArray.lean) proves lookup agreement for
u32 inputs, agreement between 32- and 64-bit profiles and stopping on
out-of-bounds access. It also covers prior arithmetic failure and sequencing
two checked reads. The Rust matcher, LLBC extraction, JavaScript runtime
and printed bytes remain outside these theorems.
