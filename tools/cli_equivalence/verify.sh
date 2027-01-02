#!/usr/bin/env bash
# Reuse only the fresh inputs and completed strict adapter comparison.
set -euo pipefail
if [[ $# != 4 && ( $# != 5 || ! -d ${5-} ) ]]; then
    echo 'usage: bash tools/cli_equivalence/verify.sh BUNDLE ISOLATED_TARGET CLI_ROOT COMPACT_REPLAY [CHECK_TARGET]' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
mkdir -p "$2"
package_target=$(cd "$2" && pwd)
# Only the default checker and lib tests can use the main emitter target.
# Cargo still validates the locked inputs and runs every requested test.
target=$(cd -- "${5-$package_target}" && pwd)
work=$(cd "$3" && pwd)
compact=$(cd "$4" && pwd)
cd "$(dirname "$0")/../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=1
test -s "$work/audit/report.json"
bash tools/cli_equivalence/build.sh "$package_target" "$work/build" --audit
bash tools/cli_equivalence/reference.sh "$bundle" "$work"
node tools/cli_equivalence/check.mjs "$work" "$work/build" "$work/build/package" "$work/equivalence" "$work/audit"
bash tools/cli_equivalence/callbacks/run.sh "$bundle" "$package_target" "$work/callbacks" "$work" "$work/build"
node tools/cli_equivalence/callbacks/join.mjs "$work/equivalence" "$work/callbacks/audit"
bash tools/cli_equivalence/scalar_options/run.sh "$bundle" "$target" "$work" "$work/build" "$work/scalar-options"
bash tools/cli_equivalence/aggregate.sh record_options "$bundle" "$work" "$work/build" "$work/record-options"
bash tools/cli_equivalence/owned_outputs/run.sh "$bundle" "$work" "$work/build" "$work/owned-outputs"
node tools/cli_equivalence/plain_values.mjs "$bundle" "$work" "$work/build" "$work/plain-values"
bash tools/cli_equivalence/indexed/run.sh "$bundle" "$work" "$work/build" "$work/indexed"
node tools/cli_equivalence/returned_vectors.mjs "$bundle" "$work" "$work/build" "$work/returned-vectors" "$target/debug/scalar-unit-check"
node tools/cli_equivalence/fresh_numbers.mjs "$bundle" "$work" "$work/build" "$work/fresh-numbers" "$target/debug/scalar-unit-check"
node tools/cli_equivalence/private_rows.mjs "$bundle" "$work" "$work/build" "$work/private-rows"
node tools/cli_equivalence/scalar_dispatch.mjs "$bundle" "$work" "$work/build" "$work/scalar-dispatch"
node tools/cli_equivalence/consumed_records.mjs "$bundle" "$work" "$work/build" "$work/consumed-records"
node tools/cli_equivalence/standalone.mjs "$work" "$work/build" "$work/equivalence" "$work/plain-values" \
    "$work/owned-outputs" "$work/indexed" "$work/scalar-dispatch" "$work/consumed-records" "$work/standalone"
node tools/cli_equivalence/reviewed.mjs "$work" "$work/build" "$work/equivalence" "$work/standalone" "$work/reviewed"
node tools/cli_equivalence/inventory/check.mjs "$bundle" "$work" "$work/build" "$work/equivalence" "$work/reviewed" "$work/inventory"
node tools/cli_equivalence/module_link/combinations.mjs "$work/inventory" "$work/inputs/scalar.mjs" "$work/build/package/llbc-emit-js-reviewed"
node tools/cli_equivalence/inventory/scenarios.mjs "$work/inventory" "$work/inputs/scalar.mjs"
node tools/cli_equivalence/inventory/runtime.mjs "$work/inventory" "$work/inputs/scalar.mjs"
node tools/cli_equivalence/inventory/observations.mjs "$work/inventory" "$work/inputs/scalar.mjs"
bash tools/cli_equivalence/aggregate.sh module_link "$bundle" "$work" "$work/build" "$work/module-link"
node tools/cli_equivalence/live_products.mjs "$bundle" "$work" "$work/build" "$work/live-products"
product_case=compilation::payloads::live::product_observations_bind_each_receiver_and_field
for width in host wasm32; do
    LLBC_LIVE_PRODUCT="$work/live-products/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$product_case" -- --exact --ignored \
        | tee "$work/live-products/$width-core.log"
    grep -Fx "test $product_case ... ok" "$work/live-products/$width-core.log"
done
node tools/cli_equivalence/numeric_products.mjs "$bundle" "$work" "$work/build" "$work/numeric-products"
product_case=compilation::payloads::live::tests::numeric_fields
for width in host wasm32; do
    LLBC_NUMERIC_PRODUCTS="$work/numeric-products/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$product_case" -- --exact --ignored \
        | tee "$work/numeric-products/$width-core.log"
    grep -Fx "test $product_case ... ok" "$work/numeric-products/$width-core.log"
done
node tools/cli_equivalence/product_operators.mjs "$bundle" "$work" "$work/build" "$work/product-operators"
product_case=compilation::payloads::live::tests::product_operators
for width in host wasm32; do
    LLBC_PRODUCT_OPERATORS="$work/product-operators/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$product_case" -- --exact --ignored \
        | tee "$work/product-operators/$width-core.log"
    grep -Fx "test $product_case ... ok" "$work/product-operators/$width-core.log"
done
node tools/cli_equivalence/result_inputs.mjs "$bundle" "$work" "$work/build" "$work/result-inputs"
result_case=compilation::payloads::result_inputs::tests::owned_and_live
for width in host wasm32; do
    LLBC_RESULT_INPUTS="$work/result-inputs/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/result-inputs/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/result-inputs/$width-core.log"
done
node tools/cli_equivalence/result_records.mjs "$bundle" "$work" "$work/build" "$work/result-records"
result_case=compilation::payloads::result_inputs::tests::record_arms
for width in host wasm32; do
    LLBC_RESULT_RECORDS="$work/result-records/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/result-records/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/result-records/$width-core.log"
done
result_case=compilation::payloads::result_inputs::tests::signed_record_arms
for width in host wasm32; do
    LLBC_RESULT_RECORDS="$work/result-records/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/result-records/$width-signed-core.log"
    grep -Fx "test $result_case ... ok" "$work/result-records/$width-signed-core.log"
done
node tools/cli_equivalence/result_text_input.mjs "$bundle" "$work" "$work/build" "$work/result-text-input"
result_case=compilation::payloads::result_inputs::tests::text_receiver_arms
for width in host wasm32; do
    LLBC_RESULT_TEXT="$work/result-text-input/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/result-text-input/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/result-text-input/$width-core.log"
done
node tools/cli_equivalence/float_results.mjs "$bundle" "$work" "$work/build" "$work/float-results"
result_case=compilation::payloads::result_inputs::tests::float_arms
for width in host wasm32; do
    LLBC_FLOAT_RESULTS="$work/float-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/float-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/float-results/$width-core.log"
done
node tools/cli_equivalence/string_results.mjs "$bundle" "$work" "$work/build" "$work/string-results"
result_case=compilation::string_arguments::results::tests::text_arms
for width in host wasm32; do
    LLBC_STRING_RESULTS="$work/string-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/string-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/string-results/$width-core.log"
done
node tools/cli_equivalence/text_result_flow.mjs "$bundle" "$work" "$work/build" "$work/text-result-flow"
result_case=compilation::string_arguments::results::tests::argument_order
for width in host wasm32; do
    LLBC_TEXT_RESULT_FLOW="$work/text-result-flow/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/text-result-flow/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/text-result-flow/$width-core.log"
done
node tools/cli_equivalence/text_packing.mjs "$bundle" "$work" "$work/build" "$work/text-packing"
result_case=compilation::string_arguments::results::tests::ownership_and_tags
for width in host wasm32; do
    LLBC_TEXT_PACKING="$work/text-packing/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/text-packing/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/text-packing/$width-core.log"
done
node tools/cli_equivalence/fresh_vector.mjs "$bundle" "$work" "$work/build" "$work/fresh-vector"
fresh_case=compilation::string_arguments::fresh_vector::tests::owned_singleton
for width in host wasm32; do
    LLBC_FRESH_TEXT_VECTOR="$work/fresh-vector/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$fresh_case" -- --exact --ignored \
        | tee "$work/fresh-vector/$width-core.log"
    grep -Fx "test $fresh_case ... ok" "$work/fresh-vector/$width-core.log"
done
node tools/cli_equivalence/fresh_vector.mjs "$bundle" "$work" "$work/build" "$work/owned-text-vector" --owned
fresh_case=compilation::string_arguments::fresh_vector::tests::direct_producers
for width in host wasm32; do
    LLBC_OWNED_TEXT_VECTOR="$work/owned-text-vector/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$fresh_case" -- --exact --ignored \
        | tee "$work/owned-text-vector/$width-core.log"
    grep -Fx "test $fresh_case ... ok" "$work/owned-text-vector/$width-core.log"
done
node tools/cli_equivalence/text_sequence.mjs "$bundle" "$work" "$work/build" "$work/text-sequence"
sequence_case=compilation::string_arguments::fresh_vector::tests::ordered_copies
for width in host wasm32; do
    LLBC_TEXT_SEQUENCE="$work/text-sequence/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$sequence_case" -- --exact --ignored \
        | tee "$work/text-sequence/$width-core.log"
    grep -Fx "test $sequence_case ... ok" "$work/text-sequence/$width-core.log"
done
node tools/cli_equivalence/text_vector_move.mjs "$bundle" "$work" "$work/build" "$work/text-vector-move"
sequence_case=compilation::string_arguments::fresh_vector::tests::identity
for width in host wasm32; do
    LLBC_TEXT_VECTOR_MOVE="$work/text-vector-move/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$sequence_case" -- --exact --ignored \
        | tee "$work/text-vector-move/$width-core.log"
    grep -Fx "test $sequence_case ... ok" "$work/text-vector-move/$width-core.log"
done
node tools/cli_equivalence/text_sequence.mjs "$bundle" "$work" "$work/build" "$work/text-forward" --forward
sequence_case=compilation::string_arguments::tests::checked_tail_return
for width in host wasm32; do
    LLBC_TEXT_FORWARD="$work/text-forward/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$sequence_case" -- --exact --ignored \
        | tee "$work/text-forward/$width-core.log"
    grep -Fx "test $sequence_case ... ok" "$work/text-forward/$width-core.log"
done
node tools/cli_equivalence/signed_results.mjs "$bundle" "$work" "$work/build" "$work/signed-results"
result_case=compilation::payloads::result_inputs::tests::signed_arms
for width in host wasm32; do
    LLBC_SIGNED_RESULTS="$work/signed-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/signed-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/signed-results/$width-core.log"
done
node tools/cli_equivalence/returned_results.mjs "$bundle" "$work" "$work/build" "$work/returned-results"
result_case=compilation::payloads::result_inputs::tests::private_return_slots
for width in host wasm32; do
    LLBC_RETURNED_RESULTS="$work/returned-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/returned-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/returned-results/$width-core.log"
done
node tools/cli_equivalence/option_results.mjs "$bundle" "$work" "$work/build" "$work/option-results"
result_case=compilation::payloads::option_results::tests::live_option_returns
for width in host wasm32; do
    LLBC_OPTION_RESULTS="$work/option-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/option-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/option-results/$width-core.log"
done
node tools/cli_equivalence/unit_results.mjs "$bundle" "$work" "$work/build" "$work/unit-results"
result_case=compilation::payloads::result_inputs::tests::unit_arms_and_scalar_edges
for width in host wasm32; do
    LLBC_UNIT_RESULTS="$work/unit-results/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$result_case" -- --exact --ignored \
        | tee "$work/unit-results/$width-core.log"
    grep -Fx "test $result_case ... ok" "$work/unit-results/$width-core.log"
done
bash tools/cli_equivalence/aggregate.sh nested_vectors "$bundle" "$work" "$work/build" "$work/nested-vectors"
vector_case=compilation::word_vectors::tests::nested_receiver
for width in host wasm32; do
    LLBC_NESTED_VECTORS="$work/nested-vectors/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/nested-vectors/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/nested-vectors/$width-core.log"
done
bash tools/cli_equivalence/aggregate.sh record_vectors "$bundle" "$work" "$work/build" "$work/record-vectors"
vector_case=compilation::word_vectors::tests::checked_row_effects
for width in host wasm32; do
    LLBC_RECORD_VECTORS="$work/record-vectors/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/record-vectors/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/record-vectors/$width-core.log"
done
node tools/cli_equivalence/word_vectors.mjs "$bundle" "$work" "$work/build" "$work/word-vectors"
vector_case=compilation::word_vectors::tests::live_vector_operations
for width in host wasm32; do
    LLBC_WORD_VECTORS="$work/word-vectors/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/word-vectors/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/word-vectors/$width-core.log"
done
node tools/cli_equivalence/vector_index.mjs "$bundle" "$work" "$work/build" "$work/vector-index"
vector_case=compilation::word_vectors::tests::checked_word_indices
for width in host wasm32; do
    LLBC_VECTOR_INDEX="$work/vector-index/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/vector-index/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/vector-index/$width-core.log"
done
node tools/cli_equivalence/vector_offsets.mjs "$bundle" "$work" "$work/build" "$work/vector-offsets"
vector_case=compilation::word_vectors::tests::checked_vector_offsets
for width in host wasm32; do
    LLBC_VECTOR_OFFSETS="$work/vector-offsets/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/vector-offsets/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/vector-offsets/$width-core.log"
done
node tools/cli_equivalence/paired_reads.mjs "$bundle" "$work" "$work/build" "$work/paired-reads"
vector_case=compilation::word_vectors::tests::paired_reads
for width in host wasm32; do
    LLBC_PAIRED_READS="$work/paired-reads/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/paired-reads/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/paired-reads/$width-core.log"
done
node tools/cli_equivalence/numeric_pairs.mjs "$bundle" "$work" "$work/build" "$work/numeric-pairs"
vector_case=compilation::word_vectors::tests::numeric_pairs
for width in host wasm32; do
    LLBC_NUMERIC_PAIRS="$work/numeric-pairs/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/numeric-pairs/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/numeric-pairs/$width-core.log"
done
node tools/cli_equivalence/paired_arguments.mjs "$bundle" "$work" "$work/build" "$work/paired-arguments"
vector_case=compilation::word_vectors::tests::paired_arguments
for width in host wasm32; do
    LLBC_PAIRED_ARGUMENTS="$work/paired-arguments/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/paired-arguments/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/paired-arguments/$width-core.log"
done
node tools/cli_equivalence/bool_vectors.mjs "$bundle" "$work" "$work/build" "$work/bool-vectors"
vector_case=compilation::word_vectors::tests::boolean_elements_and_word_indices
for width in host wasm32; do
    LLBC_BOOL_VECTORS="$work/bool-vectors/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/bool-vectors/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/bool-vectors/$width-core.log"
done
node tools/cli_equivalence/numeric_vectors.mjs "$bundle" "$work" "$work/build" "$work/numeric-vectors"
vector_case=compilation::word_vectors::tests::numeric_elements_keep_word_indices
for width in host wasm32; do
    LLBC_NUMERIC_VECTORS="$work/numeric-vectors/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/numeric-vectors/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/numeric-vectors/$width-core.log"
done
node tools/cli_equivalence/ordered_pushes.mjs "$bundle" "$work" "$work/build" "$work/ordered-pushes"
vector_case=compilation::word_vectors::tests::ordered_pushes
for width in host wasm32; do
    LLBC_ORDERED_PUSHES="$work/ordered-pushes/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/ordered-pushes/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/ordered-pushes/$width-core.log"
done
node tools/cli_equivalence/push_remove.mjs "$bundle" "$work" "$work/build" "$work/push-remove"
vector_case=compilation::word_vectors::tests::push_remove
for width in host wasm32; do
    LLBC_PUSH_REMOVE="$work/push-remove/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/push-remove/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/push-remove/$width-core.log"
done
node tools/cli_equivalence/word_removal.mjs "$bundle" "$work" "$work/build" "$work/word-removal"
vector_case=compilation::word_vectors::tests::word_removal_and_move
for width in host wasm32; do
    LLBC_WORD_REMOVAL="$work/word-removal/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/word-removal/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/word-removal/$width-core.log"
done
node tools/cli_equivalence/word_fields.mjs "$bundle" "$work" "$work/build" "$work/word-fields"
node tools/cli_equivalence/scalar_fields.mjs "$bundle" "$work" "$work/build" "$work/scalar-fields"
node tools/cli_equivalence/numeric_fields.mjs "$bundle" "$work" "$work/build" "$work/numeric-fields"
field_case=llbc_unit::external::word_fields::numeric_tests::checked_live_writes
for width in host wasm32; do
    LLBC_NUMERIC_FIELDS="$work/numeric-fields/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$field_case" -- --exact --ignored \
        | tee "$work/numeric-fields/$width-core.log"
    grep -Fx "test $field_case ... ok" "$work/numeric-fields/$width-core.log"
done
node tools/cli_equivalence/paired_fields.mjs "$bundle" "$work" "$work/build" "$work/paired-fields"
field_case=llbc_unit::external::word_fields::transfer_tests::checked_transfer
for width in host wasm32; do
    LLBC_PAIRED_FIELDS="$work/paired-fields/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$field_case" -- --exact --ignored \
        | tee "$work/paired-fields/$width-core.log"
    grep -Fx "test $field_case ... ok" "$work/paired-fields/$width-core.log"
done
node tools/cli_equivalence/nested_fields.mjs "$bundle" "$work" "$work/build" "$work/nested-fields"
field_case=llbc_unit::external::nested_store::tests::checked_nested_store
for width in host wasm32; do
    LLBC_NESTED_FIELDS="$work/nested-fields/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$field_case" -- --exact --ignored \
        | tee "$work/nested-fields/$width-core.log"
    grep -Fx "test $field_case ... ok" "$work/nested-fields/$width-core.log"
done
node tools/cli_equivalence/text_replacement.mjs "$bundle" "$work" "$work/build" "$work/text-replacement"
field_case=llbc_unit::external::text_store_tests::replace_checked_text
for width in host wasm32; do
    LLBC_TEXT_REPLACEMENT="$work/text-replacement/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$field_case" -- --exact --ignored \
        | tee "$work/text-replacement/$width-core.log"
    grep -Fx "test $field_case ... ok" "$work/text-replacement/$width-core.log"
done
node tools/cli_equivalence/string_arguments.mjs "$bundle" "$work" "$work/build" "$work/text-arguments"
text_case=compilation::string_arguments::tests::unary_text_calls_and_move
for width in host wasm32; do
    LLBC_TEXT_ARGUMENTS="$work/text-arguments/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/text-arguments/$width-core.log"
    grep -Fx "test $text_case ... ok" "$work/text-arguments/$width-core.log"
done
node tools/cli_equivalence/returned_views.mjs "$bundle" "$work" "$work/build" "$work/returned-views"
text_case=compilation::string_arguments::tests::immutable_return_and_literal_order
for width in host wasm32; do
    LLBC_RETURNED_VIEWS="$work/returned-views/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/returned-views/$width-core.log"
    grep -Fx "test $text_case ... ok" "$work/returned-views/$width-core.log"
done
text_case=compilation::string_arguments::tests::trim_consumers
for width in host wasm32; do
    LLBC_TRIM_CONSUMERS="$work/returned-views/$width-trim.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/returned-views/$width-trim-core.log"
    grep -Fx "test $text_case ... ok" "$work/returned-views/$width-trim-core.log"
done
text_case=compilation::string_arguments::tests::private_predicates
for width in host wasm32; do
    LLBC_PRIVATE_PREDICATES="$work/returned-views/$width-forward.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/returned-views/$width-forward-core.log"
    grep -Fx "test $text_case ... ok" "$work/returned-views/$width-forward-core.log"
done
node tools/cli_equivalence/string_choice.mjs "$bundle" "$work" "$work/build" "$work/string-choice"
text_case=compilation::string_arguments::choice::tests::choices
for width in host wasm32; do
    LLBC_STRING_CHOICE="$work/string-choice/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/string-choice/$width-core.log"
    grep -Fx "test $text_case ... ok" "$work/string-choice/$width-core.log"
done
node tools/cli_equivalence/optional_text.mjs "$bundle" "$work" "$work/build" "$work/optional-text"
text_case=compilation::string_arguments::optional::tests::both_orders
for width in host wasm32; do
    LLBC_OPTIONAL_TEXT="$work/optional-text/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/optional-text/$width-core.log"
    grep -Fx "test $text_case ... ok" "$work/optional-text/$width-core.log"
done
node tools/cli_equivalence/option_fields.mjs "$bundle" "$work" "$work/build" "$work/option-fields"
text_case=compilation::record_options::field_tests::optional_outputs
for width in host wasm32; do
    LLBC_OPTION_FIELDS="$work/option-fields/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$text_case" -- --exact --ignored \
        | tee "$work/option-fields/$width-core.log"
    grep -Fx "test $text_case ... ok" "$work/option-fields/$width-core.log"
done
node tools/cli_equivalence/row_removal.mjs "$bundle" "$work" "$work/build" "$work/row-removal"
vector_case=compilation::word_vectors::tests::row_removal
for width in host wasm32; do
    LLBC_ROW_REMOVAL="$work/row-removal/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/row-removal/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/row-removal/$width-core.log"
done
node tools/cli_equivalence/vector_field.mjs "$bundle" "$work" "$work/build" "$work/vector-field"
vector_case=compilation::word_vectors::tests::borrowed_vector_field
for width in host wasm32; do
    LLBC_VECTOR_FIELD="$work/vector-field/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/vector-field/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/vector-field/$width-core.log"
done
node tools/cli_equivalence/optional_vector.mjs "$bundle" "$work" "$work/build" "$work/optional-vector"
vector_case=compilation::word_vectors::tests::optional_vector
for width in host wasm32; do
    LLBC_OPTIONAL_VECTOR="$work/optional-vector/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/optional-vector/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/optional-vector/$width-core.log"
done
node tools/cli_equivalence/optional_vector.mjs "$bundle" "$work" "$work/build" "$work/optional-bool-vector" --bool
vector_case=compilation::word_vectors::tests::optional_bool_vector
for width in host wasm32; do
    LLBC_OPTIONAL_BOOL_VECTOR="$work/optional-bool-vector/$width.llbc" cargo test --offline --locked \
        --manifest-path emitter/Cargo.toml --target-dir "$target" --lib "$vector_case" -- --exact --ignored \
        | tee "$work/optional-bool-vector/$width-core.log"
    grep -Fx "test $vector_case ... ok" "$work/optional-bool-vector/$width-core.log"
done
node tools/cli_equivalence/stage.mjs "$work/equivalence" "$work/site"
for ext in mjs d.mts; do
    cmp "$compact/scanner-llbc.$ext" "$work/site/dist/scanner.$ext"
    cmp "$compact/scanner-llbc.$ext" "$work/equivalence/scanner/dist/scanner.$ext"
done
node tools/cli_equivalence/proof.mjs "$work/equivalence" "$compact/scanner-aeneas.mjs" "$work/package-proof"
