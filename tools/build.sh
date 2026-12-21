#!/usr/bin/env bash
set -euo pipefail

app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
node --test "$app/tools/aeneas_staged_replay.test.mjs" "$app/tools/aeneas_store_pairs.test.mjs" "$app/tools/aeneas_functional_fixture.test.mjs"
node --test "$app/tools/scanner_unit_freshness.test.mjs" "$app/tools/aeneas_byte_matches.test.mjs" "$app/tools/llbc_u8_switch_tools.test.mjs" "$app/tools/aeneas_unsigned_controls.test.mjs" "$app/tools/aeneas_vector_checks.test.mjs" "$app/tools/aeneas_enum_checks.test.mjs" "$app/tools/aeneas_return_checks.test.mjs" "$app/tools/aeneas_completion.test.mjs" "$app/tools/lean_rejection.test.mjs" "$app/tools/record_rejection_checks.test.mjs" "$app/tools/aeneas_certificate.test.mjs" "$app/tools/loop_rejection_checks.test.mjs" "$app/tools/closed_call_certificate.test.mjs" "$app/tools/aeneas_loop_rejections.test.mjs" "$app/tools/loop_certificate.test.mjs" "$app/tools/product_certificate.test.mjs" "$app/tools/product_alias_checks.test.mjs" "$app/tools/exporter_reuse.test.mjs" "$app/tools/llbc_unsigned_tools.test.mjs" "$app/tools/llbc_unsigned_outputs.test.mjs"
node "$app/tools/scanner_slice_refusals.mjs" --self-test
node --test "$app/tools/todo_shared_browser_fixture.test.mjs"
node --test "$app/tools/js_core_mutant_evidence.test.mjs"
node --test "$app/tools/aeneas_scanner_certificate.test.mjs" "$app/tools/aeneas_scanner_controls.test.mjs"
python3 "$app/tools/test_scanner_unit_freshness.py"
python3 "$app/tools/test_verify_refusals.py"
python3 "$app/tools/test_refusal_timings.py"
python3 "$app/tools/test_pr28_rejections.py"
python3 "$app/tools/test_ready_batch_rejections.py"
python3 "$app/tools/test_closed_call_rejections.py"
python3 "$app/tools/test_record_refusals.py"
python3 "$app/tools/test_install_backend.py"
if [[ $# != 1 ]]; then
    echo "usage: $0 /path/to/Aeneas-release-bundle" >&2
    exit 2
fi
aeneas=$(cd -- "$1" && pwd)
case ${VETCH_BUILD_SHARD:-all} in
    all | main | certs) ;;
    *) echo "VETCH_BUILD_SHARD must be all, main or certs" >&2; exit 2 ;;
esac
case ${JS_BACKEND:-counter} in
    default | counter | shared) ;;
    *) echo "JS_BACKEND must be default, counter or shared" >&2; exit 2 ;;
esac
toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$app/rust-toolchain.toml")
lean_version=$(cat "$app/lean-toolchain")

if [[ $("$aeneas/charon" toolchain-version) != "$toolchain" ||
      $("$aeneas/charon" version) != *e24d723784bbaf54f33165d3b50ef1fe056de168* ||
      $("$aeneas/aeneas" -version) != "aeneas nightly-2026.12.06-7d2dc39" ||
      $(cat "$aeneas/backends/lean/lean-toolchain") != "$lean_version" ]]; then
    echo "The bundle does not match the pinned Charon/Aeneas/Lean versions." >&2
    exit 1
fi

staged=$(mktemp -d)
original_todo="$staged/original-todo"
trap 'rm -rf -- "$staged"' EXIT
artifacts=(counter-aeneas.mjs counter-aeneas.d.mts counter-aeneas.json counter-unit-llbc.mjs counter-unit-llbc.d.mts
    counter-shared-llbc.mjs counter-shared-llbc.d.mts counter-core.mjs counter-core.d.mts counter.mjs counter.d.mts host.mjs host.d.mts scalar.mjs scalar-add.mjs
    scanner.mjs scanner.d.mts todo.mjs todo.d.mts todo-dom.mjs todo-dom.d.mts
    dom-checked.mjs dom-idl.mjs todo-entry.mjs todo-app.mjs)
echo "[validation] start build core models and runtime"
TIMEFORMAT="[validation] build core models and runtime: %3R s"
time (
    cd "$app"
    RUSTUP_TOOLCHAIN="$toolchain" cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter"
    # The opt-in compact-control emitter, kept in its own target directory (as in verify_compact_scanner.py);
    # its Aeneas-route scanner is certified by the generic checker below.
    RUSTUP_TOOLCHAIN="$toolchain" cargo build --locked --manifest-path emitter/Cargo.toml \
        --features backend-js/compact-control --target-dir "$app/target/compact-scanner" --bin scalar-unit-emit
    target/emitter/debug/webidl-dom-bindgen node_modules/@webref/idl "$staged"
    diff -u browser-rust/js-dom/src/webidl.rs "$staged/webidl.rs"
    python3 tools/websys_parity.py "$staged/dom-idl-members.json"
    diff -u emitter/CORE-DOM-HOSTS.json "$staged/core-dom-hosts.json"
    python3 tools/gen_todo_snapshot.py schemas/todo_snapshot.json "$staged"
    diff -u src/todo_snapshot.rs "$staged/todo_snapshot.rs"
    diff -u proof/TodoSnapshot.lean "$staged/TodoSnapshot.lean"
    lean -DwarningAsError=true --root=proof -o "$staged/CoreScalar.olean" proof/CoreScalar.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/ScalarBitOps.olean" proof/ScalarBitOps.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof proof/ScalarWrapping.lean
    lean -DwarningAsError=true --root=proof proof/ScalarRanges.lean
    lean -DwarningAsError=true --root=proof proof/ScalarIterators.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof proof/ScalarCompare.lean
    lean -DwarningAsError=true --root=proof proof/ScalarUnwrap.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreUnsignedValues.olean" proof/CoreUnsignedValues.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/LlbcUnsigned.olean" proof/LlbcUnsigned.lean
    lean -DwarningAsError=true --root=proof proof/CorePromotedStr.lean
    lean -DwarningAsError=true --root=proof proof/CoreOwnedText.lean
    lean -DwarningAsError=true --root=proof proof/CoreStrTrim.lean
    lean -DwarningAsError=true --root=proof proof/CoreVectorEmpty.lean
    lean -DwarningAsError=true --root=proof proof/CoreVectorLength.lean
    lean -DwarningAsError=true --root=proof proof/CoreVectorIndex.lean
    lean -DwarningAsError=true --root=proof proof/CorePrivateVectorDomain.lean
    lean -DwarningAsError=true --root=proof proof/LlbcBoundedVecTraversal.lean
    lean -DwarningAsError=true --root=proof proof/LlbcConditionalVectorTraversal.lean
    lean -DwarningAsError=true --root=proof proof/LlbcReadonlyFieldText.lean
    lean -DwarningAsError=true --root=proof proof/CoreVectorAppend.lean
    lean -DwarningAsError=true --root=proof proof/LlbcProjectedVectorAppend.lean
    lean -DwarningAsError=true --root=proof proof/CoreFieldlessEnum.lean
    lean -DwarningAsError=true --root=proof proof/CoreMovedVector.lean
    lean -DwarningAsError=true --root=proof proof/CoreOwnedReturn.lean
    lean -DwarningAsError=true --root=proof proof/CoreOptionalRecord.lean
    lean -DwarningAsError=true --root=proof proof/CoreOptionalU32.lean
    lean -DwarningAsError=true --root=proof proof/LlbcReadonlyOption.lean
    lean -DwarningAsError=true --root=proof proof/LlbcReadonlyConditional.lean
    lean -DwarningAsError=true --root=proof proof/LlbcReadonlyOptionalHost.lean
    lean -DwarningAsError=true --root=proof proof/LlbcFreshHostRecord.lean
    lean -DwarningAsError=true --root=proof proof/LlbcHostedEnumSetter.lean
    lean -DwarningAsError=true --root=proof proof/CoreKnownEmptyOption.lean
    lean -DwarningAsError=true --root=proof proof/CoreVacantSlots.lean
    lean -DwarningAsError=true --root=proof proof/CoreHostCall.lean
    lean -DwarningAsError=true --root=proof proof/CoreExternalRemove.lean
    lean -DwarningAsError=true --root=proof proof/CoreExternalRecordCapture.lean
    lean -DwarningAsError=true --root=proof proof/CoreExternalAppend.lean
    lean -DwarningAsError=true --root=proof proof/CoreExternalVectorIndex.lean
    lean -DwarningAsError=true --root=proof proof/CoreDispatchPrefix.lean
    lean -DwarningAsError=true --root=proof proof/CoreWireRecord.lean
    lean -DwarningAsError=true --root=proof proof/CoreWireLoan.lean
    lean -DwarningAsError=true --root=proof proof/CoreWireDrop.lean
    lean -DwarningAsError=true --root=proof proof/CoreWireVector.lean
    lean -DwarningAsError=true --root=proof proof/LlbcOwnerLiveness.lean
    lean -DwarningAsError=true --root=proof proof/LlbcMixedStorage.lean
    lean -j1 -DwarningAsError=true --root=proof proof/LlbcPublicCollections.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcStandaloneCollections.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/SharedPayloads.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcObservableViews.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcLivePayloads.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveWordVectors.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveRecordVectors.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/NestedVectorRead.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/ClosedSections.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveResultInputs.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/TextResultFlow.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/ProductOperators.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/FreshTextVector.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/TextVectorTransfer.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcPublicRoots.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcOptionalEffects.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/IndexedByteRead.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/ScalarOptionReads.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/OptionalRecordBoundary.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof -o "$staged/LiveWordFields.olean" proof/LiveWordFields.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveRecordUpdates.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveScalarFields.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LiveFunctionalFields.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/IndexedForward.lean
    lean -DwarningAsError=true --root=proof proof/LlbcClosedTextCall.lean
    lean -DwarningAsError=true --root=proof proof/LlbcLiteralPanic.lean
    lean -j1 -DwarningAsError=true --root=proof proof/LlbcWords.lean
    lean -j1 -DwarningAsError=true --root=proof proof/LlbcMethods.lean
    lean -j1 -DwarningAsError=true --root=proof proof/PrivateScalarExits.lean
    lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcSignedFloat.lean
    lean -DwarningAsError=true --root=proof proof/LlbcOwnedStorageReturn.lean
    lean -DwarningAsError=true --root=proof -o "$staged/CoreByteSlices.olean" proof/CoreByteSlices.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreByteBoundsReuse.olean" proof/CoreByteBoundsReuse.lean
    lean -DwarningAsError=true --root=proof -o "$staged/CoreInitialization.olean" proof/CoreInitialization.lean
    lean -DwarningAsError=true --root=proof -o "$staged/CoreArrays.olean" proof/CoreArrays.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -j1 -DwarningAsError=true --root=proof proof/LlbcFixedArray.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        node tools/llbc_temporary_proof.mjs "$staged"
    lean -DwarningAsError=true --root=proof -o "$staged/CoreRecords.olean" proof/CoreRecords.lean
    lean -DwarningAsError=true --root=proof -o "$staged/CoreRecordStorage.olean" proof/CoreRecordStorage.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof proof/LlbcProjectedRecord.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreStorageEffects.olean" proof/CoreStorageEffects.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreRecordPaths.olean" proof/CoreRecordPaths.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreCalls.olean" proof/CoreCalls.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreControl.olean" proof/CoreControl.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/ScalarCallLinking.olean" proof/ScalarCallLinking.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof -o "$staged/CoreAddJs.olean" proof/CoreAddJs.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof proof/CoreScalarJs.lean
    lean -DwarningAsError=true --root=proof -o "$staged/ScalarEmitter.olean" proof/ScalarEmitter.lean
    export LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}"
    lean -DwarningAsError=true --root=proof -o "$staged/LlbcCheckedAdd.olean" proof/LlbcCheckedAdd.lean
    lean -DwarningAsError=true --root=proof -o "$staged/ScalarBranching.olean" proof/ScalarBranching.lean
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$staged/scalar.mjs"
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean --add-only > "$staged/scalar-add.mjs"
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean --rust > "$staged/scalar_bindings.rs"
    if ! diff -u emitter/src/scalar_bindings.rs "$staged/scalar_bindings.rs"; then
        echo "Emitter bindings differ from the Lean-checked mapping." >&2
        exit 1
    fi
    python3 tools/test_checked_add_mapping.py proof/LlbcCheckedAdd.lean
    lean -DwarningAsError=true --run proof/LlbcOption.lean > "$staged/option_bindings.rs"
    if ! diff -u emitter/src/option_bindings.rs "$staged/option_bindings.rs"; then
        echo "Emitter Option bindings differ from the Lean-checked mapping." >&2
        exit 1
    fi
    python3 tools/test_option_mapping.py proof/LlbcOption.lean
    lean -DwarningAsError=true --run proof/LlbcEnum.lean > "$staged/enum_bindings.rs"
    if ! diff -u emitter/src/enum_bindings.rs "$staged/enum_bindings.rs"; then
        echo "Emitter enum bindings differ from the Lean-checked mapping." >&2
        exit 1
    fi
    python3 tools/test_enum_mapping.py proof/LlbcEnum.lean
    lean -DwarningAsError=true proof/LlbcResult.lean
    python3 tools/test_result_mapping.py proof/LlbcResult.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserPlatform.olean" proof/BrowserPlatform.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserWire.olean" proof/BrowserWire.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserGuards.olean" proof/BrowserGuards.lean
    lean -DwarningAsError=true --root=proof -o "$staged/TodoSnapshot.olean" proof/TodoSnapshot.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserJson.olean" proof/BrowserJson.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserBoundary.olean" proof/BrowserBoundary.lean
    lean -DwarningAsError=true --root=proof -o "$staged/CoreHostResult.olean" proof/CoreHostResult.lean
    lean -DwarningAsError=true --root=proof proof/CoreRenderer.lean
    lean -DwarningAsError=true --root=proof proof/CoreOrderedRemoval.lean
    lean -DwarningAsError=true --root=proof proof/LlbcOwnedRead.lean
    lean -DwarningAsError=true --root=proof proof/LlbcCallbackTargets.lean
    lean -DwarningAsError=true --root=proof proof/CoreEventRegistration.lean
    lean -DwarningAsError=true --root=proof proof/LlbcOrderedRegistration.lean
    lean -DwarningAsError=true --root=proof proof/LlbcCheckedSelection.lean
    lean -DwarningAsError=true --root=proof proof/CoreStringPatterns.lean
    lean -DwarningAsError=true --root=proof proof/LlbcPrivateAccumulator.lean
    lean -DwarningAsError=true --root=proof -o "$staged/LlbcDelegatedSave.olean" proof/LlbcDelegatedSave.lean
    lean -DwarningAsError=true --root=proof proof/CoreInitialObservation.lean
    lean -DwarningAsError=true --root=proof proof/LlbcTextFold.lean
    lean -DwarningAsError=true --root=proof proof/LlbcCheckedWriter.lean
    lean -DwarningAsError=true --root=proof proof/CoreDetachedRecord.lean
    lean -DwarningAsError=true --root=proof proof/LlbcCheckedSelector.lean
    lean -j1 -DwarningAsError=true --root=proof proof/LlbcStaticTextHost.lean
    lean -DwarningAsError=true --root=proof proof/LlbcKeyboardReceiver.lean
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean bindings > "$staged/dom-bindings.json"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean js > "$staged/dom-checked.mjs"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean entry > "$staged/todo-entry.mjs"
    # Browser runtime, guard and storage proofs (a proof area: tools/ci_areas.py).
    bash tools/proof_areas/browser-proofs.sh check "$staged"
)
echo "[validation] start build extraction and JavaScript"
TIMEFORMAT="[validation] build extraction and JavaScript: %3R s"
time (
    cd "$app"
    export RUSTUP_TOOLCHAIN="$toolchain"
    extraction=(--preset=aeneas --sysroot=default --no-dedup-serialized-ast)
    "$aeneas/charon" cargo "${extraction[@]}" --dest-file="$staged/counter.llbc"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/host.llbc" \
        -- --crate-name=counter_host --crate-type=lib --edition=2024 src/host.rs
    node tools/llbc_fixed_array.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/host.llbc" "$aeneas/charon"
    # Keep the exact production extractions for the later shared CLI comparison.
    if [[ -n ${LLBC_RETIREMENT_INPUTS:-} ]]; then
        cp "$staged/counter.llbc" "$staged/host.llbc" "$LLBC_RETIREMENT_INPUTS/"
    fi
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/scanner.llbc" \
        -- --crate-name=scanner --crate-type=lib --edition=2024 -C overflow-checks=on src/scanner.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/generics.llbc" \
        -- --crate-name=generics --crate-type=lib --edition=2024 -C overflow-checks=on tools/generics.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/todo.llbc" \
        -- --crate-name=todo --crate-type=lib --edition=2024 -C overflow-checks=on src/todo.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/promoted-str.llbc" \
        -- --crate-name=promoted_str_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_promoted_str_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/owned-text.llbc" \
        -- --crate-name=owned_text_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_owned_text_fixture.rs
    rustc --edition=2024 tools/llbc_owned_text_native.rs -o "$staged/owned-text-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/string-view-host.llbc" \
        -- --crate-name=llbc_string_view --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_string_view_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/string-view-wasm.llbc" \
        -- --crate-name=llbc_string_view --crate-type=lib --edition=2024 --target wasm32-unknown-unknown \
        -C overflow-checks=on tools/llbc_string_view_fixture.rs
    rustc --edition=2024 tools/llbc_string_view_native.rs -o "$staged/string-view-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/indexed-text-host.llbc" \
        -- --crate-name=indexed_wire_text --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_wire_indexed_text_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/indexed-text-wasm.llbc" \
        -- --crate-name=indexed_wire_text --crate-type=lib --edition=2024 --target wasm32-unknown-unknown \
        -C overflow-checks=on tools/llbc_wire_indexed_text_fixture.rs
    rustc --edition=2024 --cfg native_oracle tools/llbc_wire_indexed_text_fixture.rs -o "$staged/indexed-text-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/route-text-host.llbc" \
        -- --crate-name=llbc_route_owned_text --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_route_owned_text_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/route-text-wasm.llbc" \
        -- --crate-name=llbc_route_owned_text --crate-type=lib --edition=2024 --target wasm32-unknown-unknown \
        -C overflow-checks=on tools/llbc_route_owned_text_fixture.rs
    rustc --edition=2024 --cfg native_oracle tools/llbc_route_owned_text_fixture.rs -o "$staged/route-text-native"
    for profile in host wasm32; do
        route_target=()
        if [[ "$profile" == wasm32 ]]; then route_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/route-storage-$profile.llbc" \
            -- --crate-name=llbc_route_storage --crate-type=lib --edition=2024 -C overflow-checks=on \
            "${route_target[@]}" tools/llbc_route_storage_fixture.rs
    done
    rustc --edition=2024 --cfg native_oracle -C overflow-checks=on tools/llbc_route_storage_fixture.rs \
        -o "$staged/route-storage-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/vector-new.llbc" \
        -- --crate-name=vector_new_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_vector_new_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/vec-ctor-owned.llbc" \
        -- --crate-name=vec_ctor_owned_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_vec_ctor_owned_fixture.rs
    rustc --edition=2024 tools/llbc_vec_ctor_owned_native.rs -o "$staged/vec-ctor-owned-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/fieldless-enum.llbc" \
        -- --crate-name=fieldless_enum_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_fieldless_enum_fixture.rs
    rustc --edition=2024 tools/llbc_fieldless_enum_native.rs -o "$staged/fieldless-enum-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/moved-vector.llbc" \
        -- --crate-name=moved_vector_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_moved_vector_fixture.rs
    rustc --edition=2024 tools/llbc_moved_vector_native.rs -o "$staged/moved-vector-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/vector-length-host.llbc" \
        -- --crate-name=vector_length_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_vector_length_fixture.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/vector-length-wasm.llbc" \
        -- --crate-name=vector_length_fixture --crate-type=lib --edition=2024 --target wasm32-unknown-unknown \
        -C overflow-checks=on tools/llbc_vector_length_fixture.rs
    rustc --edition=2024 tools/llbc_vector_length_native.rs -o "$staged/vector-length-native"
    rustc --edition=2024 --crate-type cdylib --target wasm32-unknown-unknown \
        tools/llbc_vector_length_wasm.rs -o "$staged/vector-length-control.wasm"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/optional-record.llbc" \
        -- --crate-name=optional_record_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_optional_record_fixture.rs
    rustc --edition=2024 tools/llbc_optional_record_native.rs -o "$staged/optional-record-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/optional-scalar.llbc" \
        -- --crate-name=optional_scalar_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_optional_scalar_fixture.rs
    rustc --edition=2024 tools/llbc_optional_scalar_native.rs -o "$staged/optional-scalar-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/optional-u32.llbc" \
        -- --crate-name=optional_u32_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_optional_u32_fixture.rs
    rustc --edition=2024 tools/llbc_optional_u32_native.rs -o "$staged/optional-u32-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/primitive-host.llbc" \
        -- --crate-name=primitive_host_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_primitive_host_fixture.rs
    rustc --edition=2024 tools/llbc_primitive_host_native.rs -o "$staged/primitive-host-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/known-none.llbc" \
        -- --crate-name=known_none_cleanup --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_known_none_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_known_none_native.rs -o "$staged/known-none-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/moved-slots.llbc" \
        -- --crate-name=moved_slots_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_moved_slots_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_moved_slots_native.rs -o "$staged/moved-slots-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/wire-view.llbc" \
        -- --crate-name=wire_loan_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_wire_view_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_wire_view_native.rs -o "$staged/wire-view-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/mixed-storage.llbc" \
        -- --crate-name=wire_mixed_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_mixed_storage_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_mixed_storage_native.rs -o "$staged/mixed-storage-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/wire-drop.llbc" \
        -- --crate-name=wire_drop_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_wire_drop_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_wire_drop_native.rs -o "$staged/wire-drop-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/private-reborrow.llbc" \
        -- --crate-name=private_reborrow_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_private_reborrow_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_private_reborrow_native.rs -o "$staged/private-reborrow-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/disjoint-loans.llbc" \
        -- --crate-name=llbc_disjoint_loans_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_disjoint_loans_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_disjoint_loans_native.rs -o "$staged/disjoint-loans-native"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/nested-loans.llbc" \
        -- --crate-name=llbc_nested_loans_fixture --crate-type=lib --edition=2024 -C overflow-checks=on tools/llbc_nested_loans_fixture.rs
    rustc --edition=2024 -C overflow-checks=on tools/llbc_nested_loans_native.rs -o "$staged/nested-loans-native"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter"
    node tools/verify_llbc_vector_length.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/vector-length-host.llbc" "$staged/vector-length-native" "$staged"
    node tools/verify_llbc_vector_length.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/vector-length-wasm.llbc" "$staged/vector-length-native" \
        "$staged" "$staged/vector-length-control.wasm"
    node tools/verify_llbc_known_none.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/known-none.llbc" "$staged/known-none-native" "$staged"
    node tools/verify_llbc_moved_slots.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/moved-slots.llbc" "$staged/moved-slots-native" "$staged"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example private-reborrow-reference
    node tools/verify_llbc_private_reborrow.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/private-reborrow-reference" "$staged/private-reborrow.llbc" \
        "$staged/private-reborrow-native" "$staged"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example disjoint-loans-reference
    node tools/verify_llbc_disjoint_loans.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/disjoint-loans-reference" "$staged/disjoint-loans.llbc" \
        "$staged/disjoint-loans-native" "$staged"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example nested-loans-reference
    node tools/verify_llbc_nested_loans.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/nested-loans-reference" "$staged/nested-loans.llbc" \
        "$staged/nested-loans-native" "$staged"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example primitive-host-reference --example counter-host-reference
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example wire-view-reference
    node tools/verify_llbc_wire_views.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/wire-view-reference" "$staged/wire-view.llbc" \
        "$staged/wire-view-native" "$staged"
    node tools/verify_llbc_wire_views.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/wire-view-reference" "$staged/wire-view.llbc" \
        "$staged/wire-view-native" "$staged" call
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example wire-drop-reference
    node tools/verify_llbc_wire_drop.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/wire-drop-reference" "$staged/wire-drop.llbc" \
        "$staged/wire-drop-native" "$staged"
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example mixed-storage-reference
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged"
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_owned
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_release
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_text_helper
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_vec_append
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_snapshot "$app/node_modules/typescript/bin/tsc"
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_snapshot_vec "$app/node_modules/typescript/bin/tsc"
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_readonly
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_readonly_host
    node tools/verify_llbc_mixed_storage.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/mixed-storage-reference" "$staged/mixed-storage.llbc" \
        "$staged/mixed-storage-native" "$staged" observe_static_host
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/mixed-storage-wasm.llbc" \
        -- --crate-name=wire_mixed_fixture --crate-type=lib --edition=2024 -C overflow-checks=on \
        --target=wasm32-unknown-unknown tools/llbc_mixed_storage_fixture.rs
    for source in "$staged/mixed-storage.llbc" "$staged/mixed-storage-wasm.llbc"; do
        node tools/verify_llbc_readonly_flow.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$app/target/emitter/debug/examples/mixed-storage-reference" "$source" \
            "$staged/mixed-storage-native" "$staged"
    done
    cp tools/wire_target_companion.mjs "$staged/wire-target-companion.mjs"
    wire_specifier=$(node -p 'require("node:url").pathToFileURL(process.argv[1]).href' "$staged/wire-target-companion.mjs")
    for route in forward dispatcher; do
        cargo run --quiet --locked --manifest-path crates/backend-js/Cargo.toml \
            --target-dir "$app/target/lint" --example wire-observation -- "$wire_specifier" "$route" \
            > "$staged/wire-$route.mjs"
    done
    node --experimental-webstorage --localstorage-file="$staged/wire-storage.json" tools/wire_target_checks.mjs \
        "$staged/wire-forward.mjs" "$staged/wire-dispatcher.mjs" "$staged/wire-target-companion.mjs" \
        "$staged/dom-checked.mjs" "$staged/dom-bindings.json" "$staged/wire-checks.json"
    node tools/verify_shared_counter_host.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/counter-host-reference" "$staged/host.llbc" "$staged"
    node tools/verify_llbc_primitive_host.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/examples/primitive-host-reference" "$staged/primitive-host.llbc" \
        "$staged/primitive-host-native" "$staged/dom-bindings.json" "$staged/dom-checked.mjs" "$staged"
    node tools/verify_llbc_optional_record.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/optional-record.llbc" "$staged/optional-record-native" "$staged"
    node tools/verify_llbc_optional_scalar.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/optional-scalar.llbc" "$staged/optional-scalar-native" "$staged"
    node tools/verify_llbc_optional_u32.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/optional-u32.llbc" "$staged/optional-u32-native" "$staged" "$app/node_modules/typescript/bin/tsc"
    node tools/verify_llbc_moved_vector.mjs "$app/target/emitter/debug/scalar-unit-check" \
        "$app/target/emitter/debug/scalar-unit-emit" "$staged/moved-vector.llbc" "$staged/todo.llbc" \
        "$staged/moved-vector-native" "$staged" "$app/node_modules/typescript/bin/tsc"
    node tools/verify_llbc_promoted_str.mjs "$app/target/emitter/debug/scalar-unit-emit" "$staged/promoted-str.llbc" "$staged"
    node tools/verify_llbc_owned_text.mjs "$app/target/emitter/debug/scalar-unit-emit" "$staged/owned-text.llbc" "$staged/owned-text-native" "$staged"
    LLBC_RETURNED_TEXT="$staged/owned-text.llbc" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib returned_string_requires_explicit_ownership -- --ignored
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" --example string-view-reference
    for profile in host wasm; do
        node tools/verify_llbc_string_view.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$app/target/emitter/debug/examples/string-view-reference" "$staged/string-view-$profile.llbc" \
            "$staged/string-view-native" "$staged"
        node tools/verify_llbc_indexed_text.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$staged/indexed-text-$profile.llbc" "$staged/indexed-text-native" "$staged"
        node tools/verify_llbc_route_owned_text.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$staged/route-text-$profile.llbc" "$staged/route-text-native" "$staged"
    done
    for profile in host wasm32; do
        node tools/verify_llbc_route_owned_text.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$staged/route-storage-$profile.llbc" "$staged/route-storage-native" "$staged" storage "$app/node_modules/typescript/bin/tsc"
    done
    LLBC_ROUTE_STORAGE_FIXTURES="$staged" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib extracted_hosted_route_preserves_mutable_suffix -- --ignored
    node tools/verify_llbc_vector_new.mjs "$app/target/emitter/debug/scalar-unit-emit" "$staged/vector-new.llbc" "$staged"
    node tools/verify_llbc_vec_ctor_owned.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/vec-ctor-owned.llbc" \
        "$staged/vec-ctor-owned-native" "$staged"
    node tools/verify_llbc_fieldless_enums.mjs "$app/target/emitter/debug/scalar-unit-emit" "$staged/fieldless-enum.llbc" "$staged/fieldless-enum-native" "$staged"
    node tools/verify_llbc_owned_fieldless_enum.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$app/target/emitter/debug/scalar-unit-check" "$staged/fieldless-enum.llbc" "$staged/fieldless-enum-native" "$staged" "$app/node_modules/typescript/bin/tsc"
    mkdir -p "$app/target/browser-fixtures"
    CORE_EVENT_MODULE="$app/target/browser-fixtures/core-events.mjs" \
        cargo test --locked --manifest-path crates/backend-js/Cargo.toml --target-dir "$app/target/lint" \
        --test event_registration chrome_event_module -- --ignored
    cargo run --quiet --locked --manifest-path crates/backend-js/Cargo.toml \
        --target-dir "$app/target/lint" --example cycles > "$app/target/browser-fixtures/core-cycles.mjs"
    for unsigned_profile in 32 64; do
        cargo run --quiet --locked --manifest-path crates/backend-js/Cargo.toml \
            --target-dir "$app/target/lint" --example unsigned-values -- "$unsigned_profile" \
            > "$app/target/browser-fixtures/core-unsigned${unsigned_profile}.mjs"
    done
    for storage_lane in u8 u32 usize32 usize64; do
        cargo run --quiet --locked --manifest-path crates/backend-js/Cargo.toml \
            --target-dir "$app/target/lint" --example record-storage -- "$storage_lane" \
            > "$app/target/browser-fixtures/core-storage-${storage_lane}.mjs"
    done
    for array_lane in u8 u32 usize32 usize64; do
        cargo run --quiet --locked --manifest-path crates/backend-js/Cargo.toml \
            --target-dir "$app/target/lint" --example immutable-arrays -- "$array_lane" \
            > "$app/target/browser-fixtures/core-arrays-${array_lane}.mjs"
    done
    emitter="$app/target/emitter/debug/llbc-emit-js"
    "$emitter" "$staged/counter.llbc" "$staged/counter.mjs" bindings.json
    "$emitter" "$staged/counter.llbc" "$staged/counter-core.mjs" core-counter-bindings.json
    "$app/target/emitter/debug/scalar-unit-emit" llbc "$staged/counter.llbc" scalar-counter-unit.json "$staged/counter-unit-llbc.mjs"
    # Independent public roots, including the record mutation. The earlier
    # single-root alias fixture remains covered separately.
    for destination in counter-shared-llbc repeated-shared-llbc; do
        "$app/target/emitter/debug/scalar-unit-emit" llbc "$staged/counter.llbc" shared-llbc-counter.json "$staged/$destination.mjs"
    done
    for suffix in mjs d.mts; do
        cmp "$staged/counter-shared-llbc.$suffix" "$staged/repeated-shared-llbc.$suffix"
    done
    "$emitter" "$staged/host.llbc" "$staged/host.mjs" bindings.json
    "$emitter" "$staged/scanner.llbc" "$staged/scanner.mjs" scanner-bindings.json
    # Keep the checked dispatch artifact out of production packaging.
    "$app/target/emitter/debug/scalar-unit-emit" llbc "$staged/scanner.llbc" \
        scanner-scalar-unit.json "$staged/scanner-unit-llbc.mjs"
    rustc --edition=2024 -C overflow-checks=on tools/scanner_native.rs -o "$staged/scanner-native"
    "$emitter" "$staged/todo.llbc" "$staged/todo.mjs" todo-bindings.json
    (
        cd browser-rust
        export CARGO_TARGET_DIR="$app/target/browser-rust"
        export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true
        "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc "${extraction[@]}" \
            --dest-file="$staged/todo-dom.llbc" -- --locked --workspace
        # Aeneas visits unrelated function bodies even with --start-from.
        # The independent ordered witness rejects any opaque JSON dependency.
        mkdir "$staged/revised-teardown-source"
        CARGO_TARGET_DIR="$app/target/browser-rust-ordered" \
            "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc "${extraction[@]}" \
            --start-from todomvc::unmount --opaque todomvc::json \
            --dest-file="$staged/revised-teardown-source/todo-dom.llbc" -- --locked --workspace
        # This role checks named callbacks and registration, not the JSON imports.
        mkdir "$staged/revised-named-source"
        CARGO_TARGET_DIR="$app/target/browser-rust-named" \
            "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc "${extraction[@]}" \
            --start-from todomvc::mount --opaque todomvc::json \
            --dest-file="$staged/revised-named-source/todo-dom.llbc" -- --locked --workspace
        # Both genuine exports with their full JSON and callback dependencies.
        mkdir "$staged/revised-full-source"
        CARGO_TARGET_DIR="$app/target/browser-rust-revised" \
            "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc "${extraction[@]}" \
            --start-from todomvc::mount --start-from todomvc::unmount \
            --dest-file="$staged/revised-full-source/todo-dom.llbc" -- --locked --workspace
    )
    LLBC_REVISED_TODO="$staged/todo-dom.llbc" LLBC_REVISED_TODO_HOSTS="$staged/dom-bindings.json" \
        RENDER_BUILD="$staged" LLBC_REVISED_TODO_STORAGE_FIXTURE="$app/target/browser-fixtures/live-writer" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
        --lib revised_todo_ -- --ignored
    LLBC_REVISED_TODO="$staged/todo-dom.llbc" LLBC_REVISED_TODO_HOSTS="$staged/dom-bindings.json" JSON_BUILD="$staged" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
        --lib string_patterns_fixture:: -- --ignored
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/host-callbacks.llbc" \
        -- --crate-name=host_callbacks --crate-type=lib --edition=2024 --out-dir="$staged" tools/host_callbacks.rs
    LLBC_REVISED_TODO="$staged/todo-dom.llbc" LLBC_REVISED_TODO_HOSTS="$staged/dom-bindings.json" \
        LLBC_HOST_CALLBACKS="$staged/host-callbacks.llbc" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
        --lib llbc_callback_targets:: -- --ignored --test-threads=1
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/checked-result.llbc" \
        -- --crate-name=checked_result_control --crate-type=lib --edition=2024 tools/fixtures/llbc-result.rs
    rustc --edition=2024 --cfg native_oracle tools/fixtures/llbc-result.rs -o "$staged/checked-result-native"
    node tools/verify_llbc_result.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$staged/checked-result.llbc" "$staged/checked-result-native" "$staged/checked-result-output"
    bash tools/stage_original_todo.sh "$app" "$aeneas" "$original_todo"
    model_cleanup_fixture="$staged/wire-model-cleanup-fixture"
    mkdir "$model_cleanup_fixture"
    rustc --edition=2024 --cfg native_oracle -C overflow-checks=on \
        tools/llbc_wire_model_cleanup_fixture.rs -o "$model_cleanup_fixture/native"
    for profile in host wasm32; do
        model_cleanup_target=()
        if [[ "$profile" == wasm32 ]]; then model_cleanup_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$model_cleanup_fixture/$profile.llbc" \
            -- --crate-name=model_cleanup --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${model_cleanup_target[@]}" tools/llbc_wire_model_cleanup_fixture.rs
    done
    LLBC_MODEL_CLEANUP_FIXTURE="$model_cleanup_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib closed_wire_observations_retire_an_unborrowed_occupied_model -- --ignored
    restore_replay="$staged/wire-restore-replay"
    mkdir "$restore_replay"
    rustc --edition=2024 --cfg native_oracle -C overflow-checks=on \
        tools/llbc_wire_restore_integration_fixture.rs -o "$restore_replay/native"
    for profile in host wasm32; do
        restore_target=()
        if [[ "$profile" == wasm32 ]]; then restore_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$restore_replay/$profile.llbc" \
            -- --crate-name=restore_integration --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${restore_target[@]}" tools/llbc_wire_restore_integration_fixture.rs
        node tools/verify_llbc_wire_restore.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$restore_replay/$profile.llbc" "$restore_replay/native" "$restore_replay" \
            "$app/node_modules/typescript/bin/tsc"
    done
    app_drop_fixture="$staged/app-drop-fixture"
    mkdir "$app_drop_fixture"
    rustc --edition=2024 --cfg native_oracle tools/llbc_app_drop_witness_fixture.rs \
        -o "$app_drop_fixture/native"
    for profile in host wasm32; do
        drop_target=()
        if [[ "$profile" == wasm32 ]]; then
            drop_target+=(--target=wasm32-unknown-unknown)
        fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$app_drop_fixture/$profile.llbc" \
            -- --crate-name=app_drop_witness --crate-type=lib --edition=2024 "${drop_target[@]}" \
            tools/llbc_app_drop_witness_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$app_drop_fixture/$profile-custom.llbc" \
            -- --crate-name=app_drop_witness --crate-type=lib --edition=2024 "${drop_target[@]}" \
            --cfg user_listener_drop tools/llbc_app_drop_witness_fixture.rs
    done
    for todo_source in "$staged/todo-dom.llbc" "$original_todo/todo-dom.llbc"; do
        LLBC_APP_DROP_ACTUAL="$todo_source" LLBC_APP_DROP_FIXTURE="$app_drop_fixture" \
            cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
                --lib scalar_core::wire_drop::app_fixture:: -- --ignored
    done
    append_fixture="$staged/projected-append-fixture"
    mkdir "$append_fixture"
    for profile in host wasm32; do
        append_target=()
        if [[ "$profile" == wasm32 ]]; then
            append_target+=(--target=wasm32-unknown-unknown)
        fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$append_fixture/$profile.llbc" \
            -- --crate-name=projected_vec_push_fixture --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${append_target[@]}" tools/llbc_projected_vec_push_fixture.rs
    done
    LLBC_PROJECTED_PUSH_FIXTURE="$append_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::vectors::projected_push::tests::fresh_charon_projected_push_source_guards -- --ignored
    LLBC_PROJECTED_PUSH_FIXTURE="$append_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::vectors::projected_push::capacity::tests::fresh_source_capacity_and_exact_refusals -- --ignored
    bounded_fixture="$staged/bounded-vec-fixture"
    mkdir "$bounded_fixture"
    for profile in host wasm32; do
        bounded_target=()
        if [[ "$profile" == wasm32 ]]; then bounded_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$bounded_fixture/$profile.llbc" \
            -- --crate-name=bounded_vec_traversal --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${bounded_target[@]}" tools/llbc_bounded_vec_traversal_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$bounded_fixture/$profile-drop.llbc" \
            -- --crate-name=bounded_vec_traversal --crate-type=lib --edition=2024 \
            --cfg external_snapshot_custom_drop -C overflow-checks=on "${bounded_target[@]}" \
            tools/llbc_bounded_vec_traversal_fixture.rs
    done
    LLBC_LIVE_SNAPSHOT_ACTUAL="$original_todo/todo-dom.llbc" LLBC_LIVE_SNAPSHOT_FIXTURE="$bounded_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::vectors::bounded_map::live_snapshot::tests:: -- --ignored
    LLBC_BOUNDED_VEC_ACTUAL="$original_todo/todo-dom.llbc" LLBC_BOUNDED_VEC_FIXTURE="$bounded_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib checked_direct_append_builds_ordered_rows_through_core_and_oxc -- --ignored
    LLBC_BOUNDED_VEC_FIXTURE="$bounded_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib fresh_traversal_roles -- --ignored
    conditional_vector_fixture="$staged/conditional-vector-fixture"
    mkdir "$conditional_vector_fixture"
    for profile in host wasm32; do
        conditional_target=()
        if [[ "$profile" == wasm32 ]]; then conditional_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$conditional_vector_fixture/$profile.llbc" \
            -- --crate-name=filtered --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${conditional_target[@]}" tools/llbc_conditional_vector_traversal_fixture.rs
    done
    LLBC_FILTERED_VEC_FIXTURE="$conditional_vector_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib fresh_conditional_producer_has_closed_source_witness -- --ignored
    render_vector_fixture="$staged/private-render-vector"
    mkdir "$render_vector_fixture"
    for profile in host wasm32; do
        observe_target=()
        if [[ "$profile" == wasm32 ]]; then observe_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$render_vector_fixture/$profile.llbc" \
            -- --crate-name=owned_vector_observation --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${observe_target[@]}" tools/llbc_private_vector_observation_fixture.rs
    done
    LLBC_RENDER_VECTOR_FIXTURE="$render_vector_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib fresh_local_vector_observer_binds_private_roles -- --ignored
    readonly_fixture="$staged/readonly-host-leaf-fixture"
    mkdir "$readonly_fixture"
    rustc --edition=2024 -C overflow-checks=on tools/llbc_readonly_optional_caller_native.rs \
        -o "$readonly_fixture/optional-caller-native"
    for profile in host wasm32; do
        leaf_target=()
        if [[ "$profile" == wasm32 ]]; then
            leaf_target+=(--target=wasm32-unknown-unknown)
        fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$readonly_fixture/$profile.llbc" \
            -- --crate-name=readonly_host_leaf_fixture --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${leaf_target[@]}" tools/llbc_readonly_host_leaf_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$readonly_fixture/caller-$profile.llbc" \
            -- --crate-name=readonly_optional_caller --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${leaf_target[@]}" tools/llbc_readonly_optional_caller_fixture.rs
        node tools/verify_llbc_readonly_optional_caller.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$readonly_fixture/caller-$profile.llbc" "$readonly_fixture" \
            "$app/node_modules/typescript/bin/tsc" "$readonly_fixture/optional-caller-native"
    done
    LLBC_READONLY_LEAF_FIXTURE="$readonly_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::readonly_host_leaf::tests::fresh_readonly_leaf_identity_and_nonescape -- --ignored
    LLBC_READONLY_LEAF_ACTUAL="$original_todo/todo-dom.llbc" LLBC_READONLY_LEAF_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib actual_readonly_optional_element_leaves -- --ignored
    LLBC_READONLY_FRAME_ACTUAL="$original_todo/todo-dom.llbc" LLBC_READONLY_FRAME_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib actual_readonly_frame_and_consumed_loan_refusal -- --ignored
    readonly_title_fixture="$staged/readonly-title-fixture"
    mkdir "$readonly_title_fixture"
    for profile in host wasm32; do
        title_target=()
        if [[ "$profile" == wasm32 ]]; then title_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$readonly_title_fixture/$profile.llbc" \
            -- --crate-name=readonly_title_scope --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${title_target[@]}" tools/llbc_readonly_title_scope_fixture.rs
    done
    LLBC_TITLE_FIXTURE="$readonly_title_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib fresh_readonly_title_scope -- --ignored
    readonly_option_fixture="$staged/readonly-option-fixture"
    mkdir "$readonly_option_fixture"
    for profile in host wasm32; do
        option_target=()
        if [[ "$profile" == wasm32 ]]; then
            option_target+=(--target=wasm32-unknown-unknown)
        fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$readonly_option_fixture/$profile.llbc" \
            -- --crate-name=readonly_option_fixture --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${option_target[@]}" tools/llbc_readonly_option_fixture.rs
    done
    LLBC_READONLY_OPTION_FIXTURE="$readonly_option_fixture" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::readonly_option::tests::scoped_readonly_option_identity_and_refusal -- --ignored
    fresh_record="$staged/fresh-host-record"
    mkdir "$fresh_record"
    rustc --edition=2024 -C overflow-checks=on tools/llbc_fresh_host_record_native.rs \
        -o "$fresh_record/native"
    rustc --edition=2024 -C overflow-checks=on --cfg retain_saved_task_release --cfg save_arm_fixture \
        tools/llbc_readonly_save_native.rs -o "$fresh_record/save-native"
    for profile in host wasm32; do
        record_target=()
        if [[ "$profile" == wasm32 ]]; then record_target+=(--target=wasm32-unknown-unknown); fi
        for variant in positive without-row-release custom-drop; do
            record_cfg=()
            suffix=""
            if [[ "$variant" != without-row-release ]]; then record_cfg+=(--cfg retain_saved_task_release); fi
            if [[ "$variant" == custom-drop ]]; then record_cfg+=(--cfg custom_saved_task_drop); fi
            if [[ "$variant" != positive ]]; then suffix="-$variant"; fi
            "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$fresh_record/$profile$suffix.llbc" \
                -- --crate-name=todofreshhost --crate-type=lib --edition=2024 -C overflow-checks=on \
                "${record_target[@]}" "${record_cfg[@]}" tools/llbc_fresh_host_record_fixture.rs
        done
        node tools/verify_llbc_fresh_host_record.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$fresh_record/$profile" "$fresh_record/native" "$fresh_record"
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$fresh_record/save-$profile.llbc" \
            -- --crate-name=todo_save_arm --crate-type=lib --edition=2024 -C overflow-checks=on \
            --cfg retain_saved_task_release --cfg save_arm_fixture "${record_target[@]}" \
            tools/llbc_fresh_host_record_fixture.rs
        node tools/verify_llbc_save_arm.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$fresh_record/save-$profile.llbc" "$fresh_record/save-native" "$fresh_record"
    done
    LLBC_SAVE_ARM_FIXTURE="$fresh_record" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib compiled_readonly_save_arm -- --ignored
    LLBC_FRESH_RECORD_FIXTURE="$fresh_record" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib fresh_nominal_write_observes_original_lifetimes_and_cleanup -- --ignored
    LLBC_FRESH_RECORD_FIXTURE="$fresh_record" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib compiled_owned_snapshot_call -- --ignored
    LLBC_FRESH_RECORD_ACTUAL="$original_todo/todo-dom.llbc" LLBC_FRESH_RECORD_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib llbc_host_capabilities::fresh_record::tests::actual_ -- --ignored
    value_branch="$staged/readonly-value-branch"
    mkdir "$value_branch"
    rustc --edition=2024 -C overflow-checks=on tools/llbc_readonly_value_branch_native.rs \
        -o "$value_branch/native"
    for profile in host wasm32; do
        value_target=()
        if [[ "$profile" == wasm32 ]]; then value_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$value_branch/$profile.llbc" \
            -- --crate-name=readonly_value_branch --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${value_target[@]}" tools/llbc_readonly_value_branch_fixture.rs
        node tools/verify_llbc_readonly_value_branch.mjs "$app/target/emitter/debug/scalar-unit-emit" \
            "$value_branch/$profile.llbc" "$value_branch/native" "$value_branch" \
            "$app/node_modules/typescript/bin/tsc"
    done
    LLBC_READONLY_VALUE_BRANCH_FIXTURE="$value_branch" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --test llbc_readonly_value_branch -- --ignored
    cat > "$staged/todo-shared-mount.json" <<'JSON'
{"roots":["mount"],"exports":[{"name":"mount","function":0}],"boundary":"checked_rust_scalars"}
JSON
    for file in todo-shared-mount todo-shared-mount-repeat; do
        "$app/target/emitter/debug/scalar-unit-emit" llbc "$original_todo/todo-dom.llbc" \
            "$staged/todo-shared-mount.json" "$staged/$file.mjs" \
            --host-bindings "$original_todo/dom-bindings.json" --wire-views
    done
    cmp "$staged/todo-shared-mount.mjs" "$staged/todo-shared-mount-repeat.mjs"
    cmp "$staged/todo-shared-mount.d.mts" "$staged/todo-shared-mount-repeat.d.mts"
    cat > "$staged/todo-shared-mount-consumer.mts" <<'TS'
import {mount} from './todo-shared-mount.mjs';
const app = mount();
const value: null | {value: number} = app.editing;
const filter: 0 | 1 | 2 = app.model.filter;
const title: string | undefined = app.model.tasks[0]?.title;
const raw: number | undefined = app.listeners[0]?.raw;
void [value, filter, title, raw];
// @ts-expect-error the shared mount preserves the original arity
mount(1);
TS
    node "$app/node_modules/typescript/bin/tsc" --strict --noEmit --target es2024 \
        --module NodeNext "$staged/todo-shared-mount-consumer.mts"

    external_unmount="$staged/external-unmount"
    mkdir "$external_unmount"
    rustc --edition=2024 -C overflow-checks=on tools/llbc_external_unmount_native.rs \
        -o "$external_unmount/native"
    for profile in host wasm32; do
        external_target=()
        if [[ "$profile" == wasm32 ]]; then external_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$external_unmount/$profile.llbc" \
            -- --crate-name=external_unmount_fixture --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${external_target[@]}" tools/llbc_external_unmount_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$external_unmount/$profile-custom-drop.llbc" \
            -- --crate-name=external_unmount_fixture --crate-type=lib --edition=2024 \
            --cfg custom_entry_drop -C overflow-checks=on "${external_target[@]}" tools/llbc_external_unmount_fixture.rs
    done
    LLBC_EXTERNAL_REMOVE_FIXTURE="$external_unmount" LLBC_EXTERNAL_REMOVE_ACTUAL="$original_todo/todo-dom.llbc" \
        LLBC_EXTERNAL_REMOVE_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::vectors::external_remove::tests -- --ignored
    LLBC_EXTERNAL_REMOVE_ACTUAL="$original_todo/todo-dom.llbc" LLBC_EXTERNAL_REMOVE_BINDINGS="$original_todo/dom-bindings.json" \
        LLBC_EXTERNAL_REMOVE_NATIVE="$external_unmount/host.llbc" LLBC_EXTERNAL_REMOVE_WASM="$external_unmount/wasm32.llbc" \
        LLBC_EXTERNAL_REMOVE_CUSTOM_DROP="$external_unmount/host-custom-drop.llbc" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --test llbc_external_unmount -- --ignored
    node tools/verify_llbc_external_unmount.mjs "$app/target/emitter/debug/scalar-unit-emit" "$external_unmount" \
        "$external_unmount/native" "$original_todo/todo-dom.llbc" "$original_todo/dom-bindings.json" \
        "$original_todo/dist/dom-checked.mjs" "$app/node_modules/typescript/bin/tsc"
    dispatch_prefix="$staged/dispatch-prefix"
    mkdir "$dispatch_prefix"
    for profile in host wasm32; do
        dispatch_target=()
        if [[ "$profile" == wasm32 ]]; then dispatch_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$dispatch_prefix/$profile.llbc" \
            -- --crate-name=dispatch_prefix_fixture --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${dispatch_target[@]}" tools/llbc_dispatch_prefix_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$dispatch_prefix/$profile-drop.llbc" \
            -- --crate-name=dispatch_prefix_fixture --crate-type=lib --edition=2024 --cfg drop_pulse \
            -C overflow-checks=on "${dispatch_target[@]}" tools/llbc_dispatch_prefix_fixture.rs
    done
    LLBC_DISPATCH_PREFIX_ACTUAL="$original_todo/todo-dom.llbc" LLBC_DISPATCH_PREFIX_FIXTURE="$dispatch_prefix" \
        LLBC_DISPATCH_PREFIX_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::dispatch_prefix:: -- --ignored
    todo_llbc_ignored() {
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib -- --ignored "$@"
    }

    event_helpers="$staged/event-helpers"
    mkdir "$event_helpers" "$event_helpers/"{closest,submit,view,edit-begin,edit-finish,edit-keyboard,model-title}
    edit_sources=(edit-begin edit-finish edit-keyboard model-title)
    for fixture in "${edit_sources[@]}"; do
        rustc --test --edition=2024 -C overflow-checks=on \
            "tools/llbc_${fixture//-/_}_fixture.rs" -o "$event_helpers/$fixture/native"
        "$event_helpers/$fixture/native"
    done
    for profile in host wasm32; do
        helper_target=()
        if [[ "$profile" == wasm32 ]]; then helper_target+=(--target=wasm32-unknown-unknown); fi
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/$profile.llbc" \
            -- --crate-name=direct_dom_getters --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_readonly_dom_getters_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/hash-$profile.llbc" \
            -- --crate-name=hash_dispatch_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_hashchange_source_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/closest/$profile.llbc" \
            -- --crate-name=event_closest --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_event_closest_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/apply-$profile.llbc" \
            -- --crate-name=conditional_apply --crate-type=lib --edition=2024 \
            --cfg retain_saved_task_release -C overflow-checks=on "${helper_target[@]}" tools/llbc_apply_source_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/submit/$profile.llbc" \
            -- --crate-name=submit_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_submit_source_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/set-all-$profile.llbc" \
            -- --crate-name=set_all_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_set_all_source_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/view/$profile.llbc" \
            -- --crate-name=live_view_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_live_view_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/view/$profile-drop.llbc" \
            -- --crate-name=live_view_source --crate-type=lib --edition=2024 \
            --cfg live_view_custom_drop -C overflow-checks=on "${helper_target[@]}" tools/llbc_live_view_fixture.rs
        for fixture in "${edit_sources[@]}"; do
            crate_name=${fixture//-/_}
            "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/$fixture/$profile.llbc" \
                -- --crate-name="$crate_name" --crate-type=lib --edition=2024 \
                -C overflow-checks=on "${helper_target[@]}" "tools/llbc_${crate_name}_fixture.rs"
        done
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/indexed-removal-$profile.llbc" \
            -- --crate-name=indexed_removal_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_indexed_removal_source_fixture.rs
        "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$event_helpers/change-click-$profile.llbc" \
            -- --crate-name=change_click_source --crate-type=lib --edition=2024 \
            -C overflow-checks=on "${helper_target[@]}" tools/llbc_change_click_source_fixture.rs
        LLBC_INDEXED_REMOVAL_FIXTURE="$event_helpers/indexed-removal-$profile.llbc" \
        LLBC_CHANGE_CLICK_FIXTURE="$event_helpers/change-click-$profile.llbc" \
            todo_llbc_ignored \
                fresh_removal_and_toggle_have_the_same_source_effect_dependencies \
                fresh_indexed_removal_matches_native_histories \
                fresh_change_click_keeps_the_same_qualified_branch_dependencies
        LLBC_SET_ALL_FIXTURE="$event_helpers/set-all-$profile.llbc" \
            cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
                --lib fresh_set_all -- --ignored
        LLBC_APPLY_WINDOW_FIXTURE="$event_helpers/apply-$profile.llbc" \
            cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
                --lib fresh_apply_recipe_does_not_depend_on_nominal_or_statement_ids -- --ignored
        LLBC_HASHCHANGE_FIXTURE="$event_helpers/hash-$profile.llbc" \
            cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
                --lib fresh_hashchange_window_is_independent_of_nominal_ids -- --ignored
    done
    LLBC_GETTER_ACTUAL="$original_todo/todo-dom.llbc" LLBC_GETTER_BINDINGS="$original_todo/dom-bindings.json" \
        LLBC_GETTER_FIXTURE="$event_helpers" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::readonly_host_leaf::tests::direct_results:: -- --ignored
    LLBC_HASHCHANGE_ACTUAL="$original_todo/todo-dom.llbc" LLBC_HASHCHANGE_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib original_hashchange_checks_clear_capture_order_comparisons_and_setter -- --ignored
    LLBC_CLOSEST_FIXTURE="$event_helpers/closest" LLBC_READONLY_LEAF_ACTUAL="$original_todo/todo-dom.llbc" \
        LLBC_READONLY_LEAF_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib actual_and_fresh_event_closest_observers -- --ignored
    LLBC_APPLY_WINDOW_ACTUAL="$original_todo/todo-dom.llbc" \
        LLBC_APPLY_WINDOW_BINDINGS="$original_todo/dom-bindings.json" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib unchanged_apply_separates_save_model_from_fresh_render_model_and_editing -- --ignored
    LLBC_SUBMIT_RESERVATION_ACTUAL="$original_todo/todo-dom.llbc" \
        LLBC_SUBMIT_BINDINGS_ACTUAL="$original_todo/dom-bindings.json" \
        LLBC_SUBMIT_WITNESS_FIXTURE="$event_helpers/submit" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib unchanged_and_fresh_submit_source_schedule -- --ignored
    LLBC_LIVE_VIEW_ACTUAL="$original_todo/todo-dom.llbc" LLBC_LIVE_VIEW_FIXTURE="$event_helpers/view" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib scalar_core::vectors::bounded_map::live_view::tests -- --ignored
    LLBC_EDIT_SOURCE_ACTUAL="$original_todo/todo-dom.llbc" LLBC_EDIT_SOURCE_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_EDIT_SOURCE_FIXTURES="$event_helpers/edit-begin" LLBC_EDIT_FINISH_FIXTURES="$event_helpers/edit-finish" \
    LLBC_EDIT_KEY_FIXTURES="$event_helpers/edit-keyboard" LLBC_EDIT_MODEL_FIXTURES="$event_helpers/model-title" \
        todo_llbc_ignored scalar_core::owned_text::projected_mut::edits::
    cat > "$staged/todo-shared-lifecycle.json" <<'JSON'
{"roots":["mount","unmount"],"exports":[{"name":"mount","function":0},{"name":"unmount","function":1}],"boundary":"checked_rust_scalars"}
JSON
    "$app/target/emitter/debug/scalar-unit-emit" llbc "$original_todo/todo-dom.llbc" \
        "$staged/todo-shared-lifecycle.json" "$staged/todo-shared-lifecycle.mjs" \
        --host-bindings "$original_todo/dom-bindings.json" --wire-views --external-views
    cat > "$staged/todo-shared-lifecycle-consumer.mts" <<'TS'
import {mount, unmount} from './todo-shared-lifecycle.mjs';
const app = mount();
unmount(app);
// @ts-expect-error the shared unmount requires the full structural App
unmount({listeners: []});
TS
    node "$app/node_modules/typescript/bin/tsc" --strict --noEmit --target es2024 \
        --module NodeNext "$staged/todo-shared-lifecycle-consumer.mts"
    cp "$staged/scalar.mjs" "$original_todo/dist/scalar.mjs"
    "$emitter" "$original_todo/todo-dom.llbc" "$original_todo/dist/todo-dom-legacy.mjs" "$original_todo/dom-bindings.json"
    cp "$original_todo/dist/todo-dom-legacy.mjs" "$original_todo/dist/scoped-todo-view.mjs"
    cat >> "$original_todo/dist/scoped-todo-view.mjs" <<'JS'
export { $rust_view as scoped_view };
JS
    LLBC_LIVE_VIEW_ACTUAL="$original_todo/todo-dom.llbc" LLBC_LIVE_VIEW_TEST_LEGACY="$original_todo/dist/scoped-todo-view.mjs" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib view_exact_source_lowering_agrees_with_unchanged_legacy -- --ignored
    LLBC_SET_ALL_ACTUAL="$original_todo/todo-dom.llbc" LLBC_SET_ALL_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
        cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter" \
            --lib unchanged_set_all -- --ignored
    node tools/scoped_todo_render_reference.mjs "$original_todo/dist/todo-dom-legacy.mjs" "$original_todo/dist/scoped-todo-render.mjs"
    # These private source and target fixtures share the exact full extraction.
    # Keep the test filters scoped to these cohorts as whole-app tests evolve.
    LLBC_RENDER_HEADER_ACTUAL="$original_todo/todo-dom.llbc" LLBC_RENDER_HEADER_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_RENDER_HEADER_LEGACY="$original_todo/dist/scoped-todo-render.mjs" LLBC_RENDER_ACTUAL_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
    LLBC_LIVE_SNAPSHOT_ACTUAL="$original_todo/todo-dom.llbc" LLBC_APPLY_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_HASHCHANGE_ACTUAL="$original_todo/todo-dom.llbc" LLBC_HASHCHANGE_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_DISPATCH_PREFIX_ACTUAL="$original_todo/todo-dom.llbc" \
    LLBC_SUBMIT_RESERVATION_ACTUAL="$original_todo/todo-dom.llbc" LLBC_SUBMIT_BINDINGS_ACTUAL="$original_todo/dom-bindings.json" \
    LLBC_INDEXED_REMOVAL_ACTUAL="$original_todo/todo-dom.llbc" LLBC_INDEXED_REMOVAL_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
    LLBC_CHANGE_CLICK_ACTUAL="$original_todo/todo-dom.llbc" LLBC_CHANGE_CLICK_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_CHANGE_CLICK_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
    LLBC_EDITS_ACTUAL="$original_todo/todo-dom.llbc" LLBC_EDITS_BINDINGS="$original_todo/dom-bindings.json" \
    LLBC_EDITS_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
    LLBC_MODEL_EDIT_ACTUAL="$original_todo/todo-dom.llbc" LLBC_MODEL_EDIT_LEGACY="$original_todo/dist/todo-dom-legacy.mjs" \
    LLBC_MODEL_EDIT_LEGACY_SYMBOL='$rust_edit' \
        todo_llbc_ignored \
            scalar_core::render_header:: \
            llbc_unit::external::apply:: llbc_unit::external::dispatch:: \
            llbc_unit::external::event_source::tests:: llbc_unit::external::event_source::arms::tests:: \
            llbc_unit::external::model_append:: llbc_unit::external::render:: llbc_unit::external::render_header:: \
            llbc_unit::external::route:: llbc_unit::external::snapshot:: llbc_unit::external::submit:: \
            llbc_unit::external::change_click:: llbc_unit::external::edits:: \
            external_core::model_edit:: \
            original_indexed_removal_matches_standalone_legacy_traces \
            actual_removal_at_a_live_cursor_binds_all_three_captures_and_both_cursor_paths \
            original_change_and_click_preserve_selector_priority_and_live_capture_order
    "$emitter" "$staged/todo-dom.llbc" "$staged/todo-dom.mjs" "$staged/dom-bindings.json"
    node emitter/src/llbc_unit/external/revised_renderer/oracle.mjs \
        "$staged" "$staged/render.mjs" "$staged/revised-renderer"
    node tools/verify_revised_app.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$staged/todo-dom.llbc" "$staged/dom-bindings.json" "$staged" \
        "${LLBC_REVISED_BROWSER_OUTPUT:-$staged/revised-app}" "$app/node_modules" "$staged/render.mjs"
    node tools/verify_revised_removal.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$staged/todo-dom.llbc" "$staged/dom-bindings.json" "$staged" \
        "$staged/revised-ordered-removal" "$app/node_modules/typescript/bin/tsc"
    node tools/verify_revised_load.mjs "$app/target/emitter/debug/scalar-unit-emit" \
        "$staged/todo-dom.llbc" "$staged/dom-bindings.json" "$staged" \
        "$staged/revised-storage-load" "$app/node_modules/typescript/bin/tsc"
    node tools/verify_revised_live_save.mjs "$app/target/browser-fixtures/live-writer" "$staged" \
        "$staged/revised-live-save" "$app/node_modules/typescript/bin/tsc"
    python3 tools/test_dom_signature.py "$emitter" "$staged/todo-dom.llbc" \
        "$staged/dom-bindings.json" "$staged/dom-idl-signatures.json"
    (
        cd "$staged"
        "$app/node_modules/.bin/esbuild" todo-entry.mjs \
            --bundle --format=esm --target=es2024 --log-level=error \
            --banner:js='// Generated from Rust LLBC and Lean browser bindings.' \
            --outfile=todo-app.mjs
    )

    shared_todo="$original_todo/todo-shared-llbc"
    mkdir -p "$shared_todo/"{first,repeat}
    cat > "$shared_todo/roots.json" <<'JSON'
{"roots":["mount","on_event","unmount"],"exports":[{"name":"mount","function":0},{"name":"on_event","function":1},{"name":"unmount","function":2}],"boundary":"checked_rust_scalars"}
JSON
    for generation in first repeat; do
        "$app/target/emitter/debug/scalar-unit-emit" llbc "$original_todo/todo-dom.llbc" \
            "$shared_todo/roots.json" "$shared_todo/$generation/todo-dom.mjs" \
            --host-bindings "$original_todo/dom-bindings.json" --wire-views --external-views
    done
    cmp "$shared_todo/first/todo-dom.mjs" "$shared_todo/repeat/todo-dom.mjs"
    cmp "$shared_todo/first/todo-dom.d.mts" "$shared_todo/repeat/todo-dom.d.mts"
    cat > "$shared_todo/first/consumer.mts" <<'TS'
import { mount, on_event, unmount } from './todo-dom.mjs';

const app = mount();
const filter: 0 | 1 | 2 = app.model.filter;
const editing: null | { value: number } = app.editing;
const raw = app.listeners[0]?.raw ?? 0;
const title: string | undefined = app.model.tasks[0]?.title;
const eventResult: void = on_event(app, 0, raw);
const unmountResult: void = unmount(app);
void [filter, editing, title, eventResult, unmountResult];

// @ts-expect-error mount has no input
mount(0);
// @ts-expect-error on_event takes a numeric action
on_event(app, "submit", raw);
// @ts-expect-error on_event takes a numeric event handle
on_event(app, 0, "event");
// @ts-expect-error on_event requires a complete App
on_event({ listeners: [] }, 0, raw);
// @ts-expect-error unmount requires a complete App
unmount({ listeners: [] });
TS
    node "$app/node_modules/typescript/bin/tsc" --strict --noEmit --target es2024 \
        --module NodeNext "$shared_todo/first/consumer.mts"
)
"$aeneas/aeneas" -backend lean "$staged/counter.llbc" -dest "$staged" -namespace CounterModel
"$aeneas/aeneas" -backend lean "$staged/scanner.llbc" -dest "$staged" -namespace MarkdownModel
"$aeneas/aeneas" -backend lean "$staged/generics.llbc" -dest "$staged" -namespace GenericsModel
"$aeneas/aeneas" -backend lean "$staged/todo.llbc" -dest "$staged/Todo" -namespace TodoModel -split-files
# The filled-in externals must declare exactly what Aeneas left open.
diff -u <(sed -n 's/^axiom \([^ ]*\).*/\1/p' "$staged/Todo/FunsExternal_Template.lean") \
    <(sed -n -E 's/^(opaque|def) ([^ ]*).*/\2/p' "$app/proof/TodoFunsExternal.lean")
cp "$app/proof/TodoFunsExternal.lean" "$staged/Todo/FunsExternal.lean"
mkdir -p "$staged/proof/generated" "$staged/dist"
for artifact in "${artifacts[@]}"; do
    if [[ $artifact != counter-aeneas.* ]]; then mv "$staged/$artifact" "$staged/dist/"; fi
done
echo "[validation] start build source certificates and fixtures"
TIMEFORMAT="[validation] build source certificates and fixtures: %3R s"
time (
    cd "$aeneas/backends/lean"
    lake env bash -c '
        set -euo pipefail
        validation_app=$2
        # On macOS Lake prepends its own LLVM to the dyld search path.
        # Inside this mixed Lean/Rust subshell allow each tool to use its
        # linked library paths. Keep Lean module search and all checks intact.
        if [[ $OSTYPE == darwin* ]]; then
            unset DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH
        fi
        check() { python3 "$validation_app/tools/validation_timing.py" -- "$@"; }
        # VETCH_BUILD_SHARD splits this block across two CI runners (CI.md):
        # "main" skips the certificate mutation tests and fixture certificates,
        # "certs" runs only those plus their prerequisites, "all" runs both.
        on_main() { [[ ${VETCH_BUILD_SHARD:-all} != certs ]]; }
        on_certs() { [[ ${VETCH_BUILD_SHARD:-all} != main ]]; }
        export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
        check lean -DwarningAsError=true --root="$1" -o "$1/Counter.olean" "$1/Counter.lean"
        check lean -DwarningAsError=true --root="$1" -o "$1/Scanner.olean" "$1/Scanner.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ScannerBounds.olean" "$2/proof/ScannerBounds.lean"
        check lean -DwarningAsError=true --root="$1" -o "$1/Generics.olean" "$1/Generics.lean"
        check lean -DwarningAsError=true --root="$2/proof" "$2/proof/GenericsDispatch.lean"
        check lean -j1 -DwarningAsError=true --root="$2/proof" "$2/proof/SharedGenerics.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/Bounded.olean" "$2/proof/Bounded.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsLoops.olean" "$2/proof/JsLoops.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ScannerJs.olean" "$2/proof/ScannerJs.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ScannerSpec.olean" "$2/proof/ScannerSpec.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ScannerValidation.olean" "$2/proof/ScannerValidation.lean"
        if on_main; then
            check node "$2/tools/test_shared_scanner.mjs" "$1/scanner-native" \
                "$1/scanner-unit-llbc.mjs" "$1/dist/scanner.mjs" "$1/checked-scanner"
            if [[ -n ${LLBC_RETIREMENT_INPUTS:-} ]]; then
                cp "$1/scanner-unit-llbc.mjs" "$1/scanner-unit-llbc.d.mts" "$LLBC_RETIREMENT_INPUTS/"
                check bash "$2/tools/cli_equivalence/historical_scanner.sh" "$1" "$LLBC_RETIREMENT_INPUTS/historical-scanner"
            fi
        fi
        # One JavaScript specification for every validator, checked against Node
        # on random programs and on the shipped counter and scanner modules.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCore.olean" "$2/proof/JsCore.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreText.olean" "$2/proof/JsCoreText.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreParse.olean" "$2/proof/JsCoreParse.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRun.olean" "$2/proof/JsCoreRun.lean"
        check lean -j1 -DwarningAsError=true --root="$2/tools/fixtures" "$2/tools/fixtures/JsCoreScopeProbe.lean"
        # The symbolic executor for emitted exports and its soundness proof.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreMono.olean" "$2/proof/JsCoreMono.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/TextParse.olean" "$2/proof/TextParse.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreScalar.olean" "$2/proof/JsCoreScalar.lean"
        # `$parse_decimal` and `$parsed_or`, proved once against JsCore.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreParseHelper.olean" "$2/proof/JsCoreParseHelper.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreSym.olean" "$2/proof/JsCoreSym.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreSymMaps.olean" "$2/proof/JsCoreSymMaps.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreSymSound.olean" "$2/proof/JsCoreSymSound.lean"
        check lean -j1 -DwarningAsError=true --root="$2/proof" "$2/proof/JsCoreDenseTests.lean"
        check node "$2/tools/js_core_fuzz.mjs" --cases 0 --seed 1 --scalar "$1/dist/scalar.mjs" \
            --counter "$1/dist/counter-shared-llbc.mjs" -- lean --run "$2/proof/JsCoreRun.lean"
        check node "$2/tools/js_core_fuzz.mjs" --cases 3000 --seed 1 --scalar "$1/dist/scalar.mjs" \
            --counter "$1/dist/counter.mjs" --scanner "$1/dist/scanner.mjs" --scalar-add "$1/dist/scalar-add.mjs" \
            -- lean --run "$2/proof/JsCoreRun.lean"
        check lean -DwarningAsError=true --root="$1" -o "$1/Todo/Types.olean" "$1/Todo/Types.lean"
        check lean -DwarningAsError=true --root="$1" -o "$1/Todo/FunsExternal.olean" "$1/Todo/FunsExternal.lean"
        check lean -DwarningAsError=true --root="$1" -o "$1/Todo/Funs.olean" "$1/Todo/Funs.lean"
        check lean -DwarningAsError=true --root="$2/proof" "$2/proof/TodoInvariants.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasNominal.olean" "$2/proof/AeneasNominal.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasSourceTarget.olean" "$2/proof/AeneasSourceTarget.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasBorrowedText.olean" "$2/proof/AeneasBorrowedText.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/CoreStringPatterns.olean" "$2/proof/CoreStringPatterns.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasTextPrimitives.olean" "$2/proof/AeneasTextPrimitives.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasDecimal.olean" "$2/proof/AeneasDecimal.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasTextMap.olean" "$2/proof/AeneasTextMap.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasFormat.olean" "$2/proof/AeneasFormat.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasParse.olean" "$2/proof/AeneasParse.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasScalar.olean" "$2/proof/AeneasScalar.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreScalar.olean" "$2/proof/AeneasJsCoreScalar.lean"
        # Proved once: the Lean reading of any Aeneas scalar tree evaluates like the tree.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreSound.olean" "$2/proof/AeneasJsCoreSound.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordSyntax.olean" "$2/proof/JsCoreRecordSyntax.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordGuard.olean" "$2/proof/JsCoreRecordGuard.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordWorker.olean" "$2/proof/JsCoreRecordWorker.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordEntry.olean" "$2/proof/JsCoreRecordEntry.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreStoreGuard.olean" "$2/proof/JsCoreStoreGuard.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreStoreEntry.olean" "$2/proof/JsCoreStoreEntry.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreStoreWorker.olean" "$2/proof/JsCoreStoreWorker.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreStoreStable.olean" "$2/proof/JsCoreStoreStable.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreFlagged.olean" "$2/proof/JsCoreFlagged.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordReturn.olean" "$2/proof/JsCoreRecordReturn.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreFields.olean" "$2/proof/AeneasJsCoreFields.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCorePathGuard.olean" "$2/proof/JsCorePathGuard.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordPaths.olean" "$2/proof/JsCoreRecordPaths.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreRecordChoice.olean" "$2/proof/JsCoreRecordChoice.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCorePaths.olean" "$2/proof/AeneasJsCorePaths.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreRead.olean" "$2/proof/AeneasJsCoreRead.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasPrivateDecoders.olean" "$2/proof/AeneasPrivateDecoders.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasVectorRemove.olean" "$2/proof/AeneasVectorRemove.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasWrappingNeg.olean" "$2/proof/AeneasWrappingNeg.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasCheckedNeg.olean" "$2/proof/AeneasCheckedNeg.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasVectorAppend.olean" "$2/proof/AeneasVectorAppend.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasFrontRemoval.olean" "$2/proof/AeneasFrontRemoval.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasVectorEmpty.olean" "$2/proof/AeneasVectorEmpty.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasByteSlices.olean" "$2/proof/AeneasByteSlices.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasEncoding.olean" "$2/proof/AeneasEncoding.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasUnsigned.olean" "$2/proof/AeneasUnsigned.lean"
        # Both shards: this also compiles AeneasScalarMatcher, which ExportAeneasScalar imports.
        check node "$2/tools/aeneas_matcher_checks.mjs" "$1" "$2"
        if on_main; then
            check node "$2/tools/aeneas_encoding.mjs" "$1" "$2"
        fi
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasLoopState.olean" "$2/proof/AeneasLoopState.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasLoopResult.olean" "$2/proof/AeneasLoopResult.lean"
        if on_main; then
            check node "$2/tools/aeneas_loop_state.mjs" "$1" "$2" "$3"
        fi
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasCalls.olean" "$2/proof/AeneasCalls.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreCalls.olean" "$2/proof/AeneasJsCoreCalls.lean"
        # Proved once: the checker that relates JsCore trees to Aeneas trees with
        # loops, records, byte reads and inlined loop callees is sound.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasLoop.olean" "$2/proof/AeneasLoop.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreScalarFuel.olean" "$2/proof/JsCoreScalarFuel.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreCheck.olean" "$2/proof/AeneasJsCoreCheck.lean"
        # Proved once: the checker for functions taking a BTreeMap<String, u32> token is sound.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasJsCoreMaps.olean" "$2/proof/AeneasJsCoreMaps.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/JsCoreDecide.olean" "$2/proof/JsCoreDecide.lean"
        check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasFunctionalLoops.olean" "$2/proof/AeneasFunctionalLoops.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/AeneasScalarTactics.olean" "$2/proof/AeneasScalarTactics.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ExportAeneasScalar.olean" "$2/proof/ExportAeneasScalar.lean"
        if on_main; then
            if [[ -n ${AENEAS_TODO_SHARED_BROWSER_OUTPUT:-} ]]; then
                check node "$2/tools/verify_aeneas_todo_clean.mjs" "$1" "$1/original-todo" "$3" \
                    "$(command -v lean)" "$2/target/emitter" "$AENEAS_TODO_PROOF_OUTPUT"
            fi
            check node "$2/tools/verify_aeneas_ordered.mjs" "$1" "$3" \
                "$(command -v lean)" "$2/target/emitter"
            check node "$2/tools/verify_aeneas_named.mjs" "$1" "$3" \
                "$(command -v lean)" "$2/target/emitter"
            check node "$2/tools/verify_aeneas_revised_source.mjs" "$1" "$3" \
                "$(command -v lean)" "$2/target/emitter"
            if [[ -n ${AENEAS_REVISED_FULL_OUTPUT:-} ]]; then
                check node "$2/tools/verify_aeneas_revised_source.mjs" --full-input "$1" "$3" \
                    "$(command -v lean)" "$2/target/emitter"
            fi
            check node "$2/tools/aeneas_return_checks.mjs" "$1" "$2"
            check node "$2/tools/aeneas_single_checks.mjs" "$1" "$2"
            check node "$2/tools/aeneas_loop_export.mjs" "$1" "$2"
        fi
        check lean -DwarningAsError=true --run "$2/proof/RunAeneasScalar.lean" Counter CounterModel.update_count \
            "$1/dist/counter-aeneas.json" "$1/proof/generated/AeneasScalarArtifact.lean" ../../dist/counter-aeneas.json
        check node "$2/tools/aeneas_completion.mjs" --single "$1/proof/generated/AeneasScalarArtifact.lean"
        "$2/target/emitter/debug/scalar-unit-emit" aeneas "$1/dist/counter-aeneas.json" "$2/aeneas-counter-unit.json" "$1/dist/counter-aeneas.mjs"
        # Every counter build is checked against the tree Aeneas exported for the
        # Rust source: source_eq proves the tree computes the model, AeneasJsCoreSound
        # carries that to JavaScript for every tree, and each certificate kernel-checks that the symbolic executor computes that tree
        # from the exact bytes of the build.
        check lean -DwarningAsError=true --root="$1/proof/generated" -o "$1/AeneasScalarArtifact.olean" \
            "$1/proof/generated/AeneasScalarArtifact.lean"
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/CounterSpec.olean" "$2/proof/CounterSpec.lean"
        # Bind the oracle to the files it will occupy after backend selection.
        counter_dir=dist
        if [[ ${JS_BACKEND:-counter} != default ]]; then
            counter_dir=dist/default
            mkdir "$1/$counter_dir"
            cp "$1/dist/counter.mjs" "$1/dist/scalar.mjs" "$1/$counter_dir/"
        fi
        check lean -DwarningAsError=true --run "$2/proof/ValidateCounterJsMain.lean" CounterArtifact \
            "$1/proof/generated/CounterArtifact.lean" counter.mjs \
            counter.mjs "$1/$counter_dir/counter.mjs" "../../$counter_dir/counter.mjs" \
            ./scalar.mjs "$1/$counter_dir/scalar.mjs" "../../$counter_dir/scalar.mjs"
        check lean -DwarningAsError=true --run "$2/proof/ValidateCounterJsMain.lean" CoreCounterArtifact \
            "$1/proof/generated/CoreCounterArtifact.lean" counter-core.mjs \
            counter-core.mjs "$1/dist/counter-core.mjs" ../../dist/counter-core.mjs
        check lean -DwarningAsError=true --run "$2/proof/ValidateCounterJsMain.lean" AeneasCounterArtifact \
            "$1/proof/generated/AeneasCounterArtifact.lean" counter-aeneas.mjs \
            counter-aeneas.mjs "$1/dist/counter-aeneas.mjs" ../../dist/counter-aeneas.mjs
        check lean -DwarningAsError=true --run "$2/proof/ValidateCounterJsMain.lean" SharedLlbcCounterArtifact \
            "$1/proof/generated/SharedLlbcCounterArtifact.lean" counter-shared-llbc.mjs \
            counter-shared-llbc.mjs "$1/dist/counter-shared-llbc.mjs" ../../dist/counter-shared-llbc.mjs
        check lean -j1 -M8192 -DElab.async=false -DwarningAsError=true --root="$1/proof/generated" \
            "$1/proof/generated/SharedLlbcCounterArtifact.lean"
        check lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/CounterArtifact.lean"
        check lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/CoreCounterArtifact.lean"
        check lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/AeneasCounterArtifact.lean"
        if on_certs; then
            check python3 "$2/tools/test_counter_validation.py" llbc "$1/dist" "$2/proof/ValidateCounterJsMain.lean"
            check python3 "$2/tools/test_counter_validation.py" core "$1/dist" "$2/proof/ValidateCounterJsMain.lean"
            check python3 "$2/tools/test_counter_validation.py" aeneas "$1/dist" "$2/proof/ValidateCounterJsMain.lean"
        fi
        # The generic driver certifies every export of an Aeneas unit that the proved
        # reading covers, with no proof specific to the program.
        check lean -DwarningAsError=true --run "$2/proof/ValidateAeneasJsMain.lean" GenericAeneasCounter \
            "$1/proof/generated/GenericAeneasCounter.lean" AeneasScalarArtifact \
            "$1/proof/generated/AeneasScalarArtifact.lean" "$1/dist/counter-aeneas.json" \
            "$2/aeneas-counter-unit.json" counter-aeneas.mjs \
            counter-aeneas.mjs "$1/dist/counter-aeneas.mjs" ../../dist/counter-aeneas.mjs
        check lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/GenericAeneasCounter.lean"
        if on_certs; then
            check python3 "$2/tools/test_aeneas_generic.py" "$1/dist" "$2/proof/ValidateAeneasJsMain.lean" \
                "$1/proof/generated/AeneasScalarArtifact.lean" "$1/dist/counter-aeneas.json" "$2/aeneas-counter-unit.json"
            check python3 "$2/tools/test_counter_validation.py" shared-llbc "$1/dist" "$2/proof/ValidateCounterJsMain.lean"
        fi
        # The scanner build is checked the same way: ScannerCheck proves the loop
        # tree implements the Aeneas scanner model, and the certificate kernel-checks
        # that the symbolic executor computes that tree from the exact bytes.
        check lean -DwarningAsError=true --root="$2/proof" -o "$1/ScannerCheck.olean" "$2/proof/ScannerCheck.lean"
        check lean -DwarningAsError=true --run "$2/proof/ValidateScannerJsMain.lean" ScannerArtifact \
            "$1/proof/generated/ScannerArtifact.lean" scanner.mjs \
            scanner.mjs "$1/dist/scanner.mjs" ../../dist/scanner.mjs \
            ./scalar-add.mjs "$1/dist/scalar-add.mjs" ../../dist/scalar-add.mjs
        check lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/ScannerArtifact.lean"
        if on_certs; then
            check python3 "$2/tools/test_counter_validation.py" scanner "$1/dist" "$2/proof/ValidateScannerJsMain.lean"
        fi
        # The same generic driver certifies the shipped scanner against the tree
        # Aeneas exports for the Rust scanner (a loop called from scan, byte reads,
        # records), with no proof specific to the scanner.
        mkdir -p "$1/scanner-generic"
        check node "$2/tools/source_target_header.mjs" Scanner "$1/scanner.llbc" "$1/Scanner.lean" \
            "$1/scanner-generic/source-target.json"
        check lean -DwarningAsError=true --run "$2/proof/RunAeneasScalar.lean" Scanner MarkdownModel.scan \
            "$1/scanner-generic/unit.json" "$1/scanner-generic/ScannerAeneasArtifact.lean" unit.json --closed-calls \
            --source-target64 "$1/scanner-generic/source-target.json" "$1/scanner.llbc" "$1/Scanner.lean"
        check lean -j1 -M6144 -DElab.async=false -DwarningAsError=true --root="$1/scanner-generic" \
            -o "$1/ScannerAeneasArtifact.olean" "$1/scanner-generic/ScannerAeneasArtifact.lean"
        check lean -DwarningAsError=true --run "$2/proof/ValidateAeneasJsMain.lean" GenericAeneasScanner \
            "$1/scanner-generic/GenericAeneasScanner.lean" ScannerAeneasArtifact \
            "$1/scanner-generic/ScannerAeneasArtifact.lean" "$1/scanner-generic/unit.json" \
            "$2/scanner-scalar-unit.json" scanner.mjs \
            scanner.mjs "$1/dist/scanner.mjs" ../dist/scanner.mjs \
            ./scalar-add.mjs "$1/dist/scalar-add.mjs" ../dist/scalar-add.mjs
        if ! grep -q "theorem e0_scan_agrees" "$1/scanner-generic/GenericAeneasScanner.lean"; then
            echo "The generic driver did not certify the shipped scanner." >&2
            exit 1
        fi
        check lean -DwarningAsError=true --root="$1/scanner-generic" "$1/scanner-generic/GenericAeneasScanner.lean"
        # The certificate claims heading-count overflow throws: an unchecked add must be refused.
        if on_certs; then
            check python3 "$2/tools/test_scanner_overflow_claim.py" "$1/dist" "$2/proof/ValidateAeneasJsMain.lean" \
                ScannerAeneasArtifact "$1/scanner-generic/ScannerAeneasArtifact.lean" "$1/scanner-generic/unit.json" \
                "$2/scanner-scalar-unit.json"
        fi
        # The compact-control Aeneas-route scanner (a while (true) loop with an index
        # guard, a checked add helper and records as arrays) gets the same certificate
        # from the same unit, with no proof specific to that emitter or the scanner.
        check node "$2/tools/compact_scanner_manifest.mjs" MarkdownModel "$1/scanner.llbc" "$1/Scanner.lean" \
            "$1/scanner-generic/compact-manifest.json"
        check "$2/target/compact-scanner/debug/scalar-unit-emit" aeneas "$1/scanner-generic/unit.json" \
            "$1/scanner-generic/compact-manifest.json" "$1/scanner-generic/scanner-compact.mjs"
        check lean -DwarningAsError=true --run "$2/proof/ValidateAeneasJsMain.lean" GenericCompactScanner \
            "$1/scanner-generic/GenericCompactScanner.lean" ScannerAeneasArtifact \
            "$1/scanner-generic/ScannerAeneasArtifact.lean" "$1/scanner-generic/unit.json" \
            "$1/scanner-generic/compact-manifest.json" scanner.mjs \
            scanner.mjs "$1/scanner-generic/scanner-compact.mjs" scanner-compact.mjs
        if ! grep -q "theorem e0_scan_agrees" "$1/scanner-generic/GenericCompactScanner.lean"; then
            echo "The generic driver did not certify the compact-control scanner." >&2
            exit 1
        fi
        check lean -DwarningAsError=true --root="$1/scanner-generic" "$1/scanner-generic/GenericCompactScanner.lean"
        if on_certs; then
            check python3 "$2/tools/test_compact_scanner_certificate.py" "$1/scanner-generic/scanner-compact.mjs" \
                "$2/proof/ValidateAeneasJsMain.lean" ScannerAeneasArtifact "$1/scanner-generic/ScannerAeneasArtifact.lean" \
                "$1/scanner-generic/unit.json" "$1/scanner-generic/compact-manifest.json"
        fi
        if on_main; then
            check node "$2/tools/aeneas_bounded_bytes.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/compact-scanner/debug/scalar-unit-emit" "$1/dist" \
                "$1/scanner-generic/scanner-compact.mjs" "${LLBC_RETIREMENT_INPUTS:-$1}/aeneas-bounded-bytes"
            check node "$2/tools/aeneas_literal_bytes.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/compact-scanner/debug/scalar-unit-emit" "${LLBC_RETIREMENT_INPUTS:-$1}/aeneas-bounded-bytes/literal64"
        fi
        # Aeneas fixture units through the compact-control emitter, and fixture crates
        # through the default emitter (as compile_crate.sh compiles them): each listed
        # export must get a kernel-checked certificate, and edited modules must be refused.
        if on_certs; then
            check python3 "$2/tools/certify_aeneas_units.py" "$2" "$3" "$1/aeneas-units" \
                "$2/target/compact-scanner/debug/scalar-unit-emit" \
                "$2/target/emitter/debug/llbc-emit-js" "$1/dist/scalar.mjs"
            if [[ ${VETCH_BUILD_SHARD:-all} == certs ]]; then
                check node "$2/tools/aeneas_store_pairs.mjs" "$1/aeneas-units/Stores"
            fi
        fi
        if on_main; then
            check python3 "$2/tools/verify_compilation_unit.py" "$1" "$2" "$3"
            check node "$2/tools/aeneas_unsigned.mjs" "$1" "$2" "$3"
            check node "$2/tools/aeneas_vector_empty.mjs" "$1" "$2" "$3" "$2/target/emitter/debug/scalar-unit-emit" "$2/target/emitter/debug/scalar-unit-check"
            check node "$2/tools/aeneas_todo_constructor.mjs" "$1" "$2" "$3" "$2/target/emitter/debug/scalar-unit-emit" "$2/target/emitter/debug/scalar-unit-check"
            check node "$2/tools/aeneas_byte_matches.mjs" "$1" "$2" "$3"
            check node "$2/tools/export_names.mjs" "$1" "$2"
            check node "$2/tools/aeneas_records.mjs" "$1" "$2" "$3"
            check node "$2/tools/aeneas_owned_literals.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-owned-literals" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_finite_vector_check.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-finite-vector" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_promoted_choices.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-promoted-choices" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_field_arithmetic.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-field-arithmetic" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_field_paths.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-field-paths" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_consumed.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-consumed"
            check node "$2/tools/aeneas_owned_projection.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-owned-projection"
            check node "$2/tools/aeneas_vector_module.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-vector-module"
            check node "$2/tools/aeneas_record_module.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-record-module" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_u8.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-u8" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-word-bits"
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-negation" --negate
            check node "$2/tools/aeneas_copy_choices.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-copy-choices" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_signed_matches.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-signed-matches" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_signed_matches.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-signed-classification" "$1/dist/scalar.mjs" --unsigned-result
            check node "$2/tools/aeneas_signed_operations.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-signed-operations" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_signed_operations.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-signed-casts" "$1/dist/scalar.mjs" --casts
            check node "$2/tools/aeneas_guarded_rem.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/compact-scanner/debug/scalar-unit-emit" "$2/target/browser-fixtures/aeneas-selected-remainder" --selected-i32
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-wrapping-neg" --wrapping-neg
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-checked-neg" --checked-neg
            check node "$2/tools/aeneas_option_inputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-option-inputs"
            check node "$2/tools/aeneas_option_inputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-nested-options" --nested
            check node "$2/tools/aeneas_option_inputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-option-arithmetic" --arithmetic "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_enum_results.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-enum-results" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_scalar_results.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-direct-results" "$1/dist/scalar.mjs" --direct
            check node "$2/tools/aeneas_scalar_results.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-scalar-results" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_tagged_results.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-tagged-results" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_word_outputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-word-outputs" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_word_outputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-pick-outputs" "$1/dist/scalar.mjs" --pick
            check node "$2/tools/aeneas_tagged_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-tagged-reads" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_tagged_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-direct-reads" "$1/dist/scalar.mjs" --pick
            check node "$2/tools/aeneas_tagged_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-mapped-reads" "$1/dist/scalar.mjs" --map
            check node "$2/tools/aeneas_tagged_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-paired-reads" "$1/dist/scalar.mjs" --pairs
            check node "$2/tools/aeneas_copy_projections.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-copy-projections" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_instances.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-instances" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_generic_module.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-generic-module" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_selected_loops.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-selected-loops" "$1/dist/scalar.mjs"
            check node "$2/tools/verify_aeneas_outer_break.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-outer-break" "$1/dist/scalar.mjs" "$2/target/browser-fixtures/aeneas-selected-loops/Full.llbc"
            check node "$2/tools/verify_aeneas_loop_module.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-loop-module" "$1/dist/scalar.mjs" "$2/target/browser-fixtures/aeneas-selected-loops/Full.llbc"
            check node "$2/tools/aeneas_enum_helpers.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-enum-helpers" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_option_field_sums.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-option-field-sums" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_word_methods.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-word-methods"
            check node "$2/tools/aeneas_sections.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-sections" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_mixed_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-mixed-reads" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_mixed_result_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-mixed-result-reads" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_mixed_text_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-mixed-text-reads" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_mixed_borrowed_writes.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-mixed-borrowed-writes" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_payload_records.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-payload-records" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_nested_outputs.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-nested-outputs" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_nested_reads.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-nested-reads" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_payload_records.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-payload-observers" "$1/dist/scalar.mjs" --observe
            check node "$2/tools/aeneas_payload_module.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-payload-module" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_scalar_dispatch.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-scalar-dispatch" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_boolean_map.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-boolean-map" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_indexed_edits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-indexed-edits" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_live_copy.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-live-copy" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_live_copy.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-live-selection" "$1/dist/scalar.mjs" --filtered
            check node "$2/tools/aeneas_live_copy.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-live-selection-second" "$1/dist/scalar.mjs" --second-source
            check node "$2/tools/aeneas_signed_copy_records.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-signed-copy-records" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_companions.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_companions.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures" "$1/dist/scalar.mjs" --live
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-wrapping-words" --wrapping
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-checked-words" --checked
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-checked-chain" --chain
            check node "$2/tools/aeneas_word_bits.mjs" "$1" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-checked-returns" --returns "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_field_stores.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-field-stores" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_live_index.mjs" "$3" "$2/target/emitter/debug" "$2/target/browser-fixtures/aeneas-records/live-index"
            check node "$2/tools/aeneas_vector_append.mjs" "$1" "$3" "$(command -v lean)" "$2/target/emitter/debug" --fresh-vectors
            check node "$2/tools/aeneas_text_moves.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-text-moves" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_literal_replacement.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-text-replacement" "$1/dist/scalar.mjs"
            check node "$2/tools/verify_aeneas_named_factories.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/compact-scanner/debug/scalar-unit-emit" "$2/target/browser-fixtures/aeneas-named-factories" "$1/dist/scalar.mjs"
            check node "$2/tools/verify_aeneas_standalone_json.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-standalone-json" "$1/dist/scalar.mjs"
            check node "$2/tools/verify_aeneas_collection_actions.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures" "$1/dist/scalar.mjs"
            check node "$2/tools/verify_aeneas_collection_text.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_text_projections.mjs" "$1" "$3" "$2/target/emitter/debug" \
                "$2/target/browser-fixtures/aeneas-text-projections" "$1/dist/scalar.mjs"
            check node "$2/tools/aeneas_text_values.mjs" "$1" "$3" "$(command -v lean)" "$2/target/emitter/debug"
            check node "$2/tools/aeneas_options.mjs" "$1" "$2" "$3"
            check node "$2/tools/empty_records.mjs" "$1" "$2" "$3"
            check node "$2/tools/llbc_loops.mjs" "$1" "$2" "$3"
            scanner_report="$2/target/browser-fixtures/aeneas-scanner/report.json"
            if [[ -f "$scanner_report" ]]; then
                cp "$scanner_report" "$1/prior-aeneas-scanner-report.json"
            fi
            check node "$2/tools/aeneas_scanner.mjs" "$1" "$2" "$1/scanner.llbc" \
                "$1/Scanner.lean" MarkdownModel "$1/dist/scanner.mjs"
            if [[ ! -s "$scanner_report" ]] || cmp -s "$scanner_report" "$1/prior-aeneas-scanner-report.json"; then
                echo "Aeneas scanner verification did not publish a fresh receipt." >&2
                exit 1
            fi
        fi

    ' _ "$staged" "$app" "$aeneas"
)
if [[ ${VETCH_BUILD_SHARD:-all} == certs ]]; then
    echo "Certificate shard finished; the main shard builds fixtures and installs outputs."
    exit 0
fi
if [[ -n ${LLBC_RETIREMENT_INPUTS:-} ]]; then
    bash "$app/tools/cli_equivalence/aeneas_features/retain_stage.sh" "$staged" "$LLBC_RETIREMENT_INPUTS/functional-stage"
fi
todo_shared_browser_output=${LLBC_TODO_SHARED_BROWSER_OUTPUT:-}
if [[ -z $todo_shared_browser_output ]]; then
    mkdir -p "$app/target/browser-fixtures/todo-shared-llbc"
    todo_shared_browser_output=$(mktemp -d "$app/target/browser-fixtures/todo-shared-llbc/run-XXXXXXXX")
fi
node "$app/tools/todo_shared_browser_fixture.mjs" "$app" "$original_todo" "$todo_shared_browser_output"
echo "Shared TodoMVC browser fixture: $todo_shared_browser_output"
if [[ -n ${AENEAS_TODO_SHARED_BROWSER_OUTPUT:-} ]]; then
    node "$app/tools/todo_shared_browser_fixture.mjs" "$app" "$original_todo" \
        "$AENEAS_TODO_SHARED_BROWSER_OUTPUT" aeneas
fi

# Preserve the JS_BACKEND=default inputs before installing the selected pair.
# Verification uses a fresh retirement directory for each run.
backend=${JS_BACKEND:-counter}
if [[ -n ${LLBC_RETIREMENT_INPUTS:-} ]]; then
    baseline="$LLBC_RETIREMENT_INPUTS/benchmark-default"
    mkdir "$baseline"
    cp "$staged/dist/"{todo-app,scanner,scalar-add,counter,scalar}.mjs "$baseline/"
    printf '%s\n' "$backend" > "$baseline/selected-backend"
fi

python3 "$app/tools/install_backend.py" "$backend" "$app" "$staged" \
    "${LLBC_REVISED_BROWSER_OUTPUT:-$staged/revised-app}" "${artifacts[@]}"
