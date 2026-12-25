//! Compile either scalar frontend into a complete AST-built ES module.
#[path = "../unit_output.rs"]
mod unit_output;
use std::{env, fs, path::Path};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage = "usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs [--host-bindings BINDINGS.json [--wire-views [--external-views]]] or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --host-bindings BINDINGS.json --host-optional-text|--hosted-values|--static-text-host or scalar-unit-emit llbc INPUT MANIFEST.json OUTPUT.mjs --owned-payloads or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --live-products|--mixed-products|--fresh-vectors|--fresh-records|--word-methods|--signed-remainder|--text-values|--vector-module|--record-module|--live-vector-reads|--mixed-vector-reads|--mixed-result-reads|--mixed-text-reads|--live-f64-reads|--live-front-removal|--live-vector-updates|--mixed-vector-updates|--mixed-borrowed-writes|--signed-casts|--generic-module|--signed-copy-records|--word-bits|--fixed-decisions32|--byte-controls32|--byte-controls64|--checked-words|--enum-results|--option-values|--option-inputs|--owned-projections|--live-scalar-dispatch|--live-boolean-map|--live-copy|--live-indexed-edits|--live-record-updates|--live-pair-updates|--record-options|--option-results|--result-inputs|--scalar-results|--tagged-results|--result-module|--payload-outputs|--nested-payload-outputs|--nested-payload-reads|--payload-module|--payload-records|--payload-reads|--payload-maps|--payload-pairs|--text-results or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --bounded-byte-slices32|--bounded-byte-slices64 [--reuse-byte-guards]";
    let [frontend, input, manifest, output, options @ ..] = args.as_slice() else {
        return Err(usage.into());
    };
    let input = fs::read(input)?;
    let manifest = fs::read(manifest)?;
    use llbc_emit_js::compilation::{self, HostTargets};
    if frontend == "aeneas"
        && matches!(options,[flag] if flag == "--record-options" || flag == "--option-results" || flag=="--result-inputs" || flag=="--text-results" || flag=="--scalar-results" || flag=="--tagged-results" || flag=="--result-module" || flag=="--mixed-products" || flag=="--payload-module" || flag=="--nested-payload-reads" || flag=="--nested-payload-outputs" || flag=="--payload-outputs" || flag=="--payload-records" || flag=="--payload-reads" || flag=="--payload-maps" || flag=="--payload-pairs")
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let (js, types) = if options[0] == "--mixed-products" {
            compilation::payloads::emit_mixed_products(&input, &manifest)?
        } else if options[0] == "--text-results" {
            compilation::compile_aeneas_text_results(&input, &manifest)?.emit()?
        } else if options[0] == "--record-options" {
            compilation::record_options::emit_aeneas(&input, &manifest)?
        } else if options[0] == "--payload-pairs" {
            let unit = compilation::payloads::compile_tagged_pairs(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--payload-maps" {
            let unit = compilation::payloads::compile_tagged_maps(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--payload-reads" {
            let unit = compilation::payloads::compile_tagged_reads(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--payload-records" {
            let unit = compilation::payloads::word_outputs::compile_record(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--payload-module" {
            compilation::payloads::emit_group(&input, &manifest)?
        } else if options[0] == "--nested-payload-reads" {
            let unit = compilation::payloads::compile_nested_reads(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--nested-payload-outputs" {
            let unit = compilation::payloads::nested_outputs::compile_aeneas(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--payload-outputs" {
            let unit = compilation::payloads::word_outputs::compile_aeneas(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--result-module" {
            compilation::payloads::emit_result_group(&input, &manifest)?
        } else if options[0] == "--tagged-results" {
            let unit = compilation::payloads::tagged_results::compile_aeneas(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--scalar-results" {
            let unit = compilation::payloads::scalar_results::compile_aeneas(&input, &manifest)?;
            (unit.emit()?, unit.declarations()?)
        } else if options[0] == "--result-inputs" {
            compilation::payloads::result_inputs::compile_aeneas(&input, &manifest)?.emit()?
        } else {
            compilation::payloads::option_results::compile_aeneas(&input, &manifest)?.emit()?
        };
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if let [flag, policy, mode] = options
        && frontend == "aeneas"
        && flag == "--host-bindings"
        && matches!(
            mode.as_str(),
            "--host-optional-text" | "--hosted-values" | "--static-text-host"
        )
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let compile = match mode.as_str() {
            "--hosted-values" => compilation::compile_hosted_values,
            "--static-text-host" => compilation::compile_static_text_host,
            _ => compilation::compile_optional_query,
        };
        let (unit, targets) = compile(&input, &manifest, &fs::read(policy)?)?;
        let (js, types) = unit_output::emit(unit, targets, false)?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if let [flag, policy, mode] = options
        && flag == "--host-bindings"
        && matches!(
            (frontend.as_str(), mode.as_str()),
            ("llbc", "--named-callbacks") | ("aeneas", "--functional-callbacks")
        )
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let compile = if frontend == "aeneas" {
            compilation::named_callbacks::functional::compile
        } else {
            compilation::named_callbacks::compile
        };
        let (js, types) = compile(&input, &manifest, &fs::read(policy)?)?.emit()?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas"
        && let [flag] = options
        && matches!(
            flag.as_str(),
            "--fresh-vectors"
                | "--fresh-records"
                | "--word-methods"
                | "--signed-remainder"
                | "--text-values"
                | "--word-bits"
                | "--fixed-decisions32"
                | "--byte-controls32"
                | "--byte-controls64"
                | "--checked-words"
                | "--signed-casts"
                | "--generic-module"
                | "--signed-copy-records"
                | "--enum-results"
                | "--option-values"
                | "--option-inputs"
        )
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let unit = if flag == "--word-methods" {
            compilation::compile_word_methods(&input, &manifest)?
        } else if flag == "--signed-remainder" {
            compilation::compile_guarded_remainder(&input, &manifest)?
        } else if flag == "--fresh-records" {
            compilation::compile_fresh_records(&input, &manifest)?
        } else if flag == "--option-inputs" {
            compilation::compile_option_inputs(&input, &manifest)?
        } else if flag == "--enum-results" {
            compilation::compile_enum_results(&input, &manifest)?
        } else if flag == "--option-values" {
            compilation::compile_option_values(&input, &manifest)?
        } else if flag == "--checked-words" {
            compilation::compile_checked_words(&input, &manifest)?
        } else if flag == "--byte-controls32" || flag == "--byte-controls64" {
            let width = if flag == "--byte-controls32" {
                core_ir::PointerWidth::Bits32
            } else {
                core_ir::PointerWidth::Bits64
            };
            compilation::compile_byte_controls(&input, &manifest, width)?
        } else if flag == "--fixed-decisions32" {
            compilation::compile_fixed_decisions32(&input, &manifest)?
        } else if flag == "--word-bits" {
            compilation::compile_word_bits(&input, &manifest)?
        } else if flag == "--generic-module" {
            compilation::compile_generic_module(&input, &manifest)?
        } else if flag == "--signed-copy-records" {
            compilation::compile_signed_copy_record(&input, &manifest)?
        } else if flag == "--signed-casts" {
            compilation::compile_signed_casts(&input, &manifest)?
        } else if flag == "--text-values" {
            compilation::compile_text_values(&input, &manifest)?
        } else {
            compilation::compile_fresh_aeneas(&input, &manifest)?
        };
        let (js, types) = if flag == "--generic-module" {
            unit_output::emit_closed_calls(&unit)?
        } else {
            unit_output::emit(unit, HostTargets::default(), false)?
        };
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas"
        && let [flag] = options
        && matches!(
            flag.as_str(),
            "--vector-module"
                | "--record-module"
                | "--live-vector-reads"
                | "--live-f64-reads"
                | "--live-front-removal"
                | "--live-vector-updates"
                | "--mixed-vector-reads"
                | "--mixed-result-reads"
                | "--mixed-text-reads"
                | "--mixed-vector-updates"
                | "--mixed-borrowed-writes"
        )
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let (js, types) = if flag == "--vector-module" {
            compilation::word_vectors::emit_group(&input, &manifest)?
        } else if flag == "--record-module" {
            compilation::record_module::emit(&input, &manifest)?
        } else if flag == "--mixed-vector-reads" {
            compilation::word_vectors::emit_mixed_aeneas(&input, &manifest)?
        } else if flag == "--mixed-text-reads" {
            compilation::emit_mixed_text_reads(&input, &manifest)?
        } else if flag == "--mixed-result-reads" {
            compilation::payloads::result_inputs::emit_mixed_reads(&input, &manifest)?
        } else if flag == "--mixed-borrowed-writes" {
            compilation::word_vectors::emit_borrowed_writes(&input, &manifest)?
        } else if flag == "--mixed-vector-updates" {
            compilation::word_vectors::emit_mixed_updates(&input, &manifest)?
        } else if flag == "--live-front-removal" {
            compilation::word_vectors::emit_front_removal(&input, &manifest)?
        } else if flag == "--live-f64-reads" {
            compilation::word_vectors::compile_f64_reads(&input, &manifest)?.emit()?
        } else if flag == "--live-vector-reads" {
            compilation::word_vectors::compile_live_aeneas(&input, &manifest)?.emit()?
        } else {
            compilation::word_vectors::compile_live_updates(&input, &manifest)?.emit()?
        };
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas"
        && matches!(options, [flag] if flag == "--collection-actions" || flag == "--owned-projections" || flag == "--live-scalar-dispatch" || flag == "--live-boolean-map" || flag == "--live-copy" || flag == "--live-indexed-edits" || flag == "--live-record-updates" || flag == "--live-pair-updates")
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let (unit, targets) = if options[0] == "--collection-actions" {
            compilation::compile_collection_actions(&input, &manifest)?
        } else if options[0] == "--owned-projections" {
            compilation::compile_owned_projections(&input, &manifest)?
        } else if options[0] == "--live-scalar-dispatch" {
            compilation::compile_scalar_dispatch(&input, &manifest)?
        } else if options[0] == "--live-boolean-map" {
            compilation::compile_boolean_map(&input, &manifest)?
        } else if options[0] == "--live-copy" {
            compilation::compile_live_copy(&input, &manifest)?
        } else if options[0] == "--live-indexed-edits" {
            compilation::compile_indexed_updates(&input, &manifest)?
        } else if options[0] == "--live-pair-updates" {
            compilation::compile_pair_updates(&input, &manifest)?
        } else {
            compilation::compile_record_updates(&input, &manifest)?
        };
        let (js, types) = unit_output::emit(unit, targets, true)?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas" && matches!(options, [flag] if flag == "--live-products") {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let live = compilation::payloads::compile_live_aeneas(&input, &manifest)?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), live.declarations()?),
            (path.to_owned(), live.emit()?),
        ])?;
        return Ok(());
    }
    // An owned public sum is not the private Core sum layout. Keep the
    // selected codecs with their unit, outside every hosted/live-view mode.
    if frontend == "llbc" && matches!(options, [flag] if flag == "--owned-payloads") {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let owned = compilation::payloads::compile(&input, &manifest)?;
        let js = owned.emit()?;
        let types = owned.declarations()?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas"
        && let [width, policy @ ..] = options
        && matches!(
            width.as_str(),
            "--bounded-byte-slices32" | "--bounded-byte-slices64"
        )
    {
        let reuse = match policy {
            [] => false,
            [flag] if flag == "--reuse-byte-guards" => true,
            _ => return Err(usage.into()),
        };
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let profile = if width == "--bounded-byte-slices32" {
            core_ir::PointerWidth::Bits32
        } else {
            core_ir::PointerWidth::Bits64
        };
        let unit = compilation::compile_bounded_bytes(&input, &manifest, profile)?;
        // Eliding a proved bounds check also elides a getter. Only the
        // explicit guard-reuse profile permits that observable difference.
        let (js, types) = unit_output::emit_byte_reads(
            &unit,
            backend_js::ByteReads::BoundedWords { reuse_guard: reuse },
        )?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if let [flag] = options
        && frontend == "llbc"
        && matches!(
            flag.as_str(),
            "--checked-byte-reads" | "--compact-byte-reads"
        )
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let unit = compilation::compile(frontend, &input, &manifest)?;
        let (js, types) = unit_output::emit_indexed(&unit, flag == "--compact-byte-reads")?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    let (unit, mappings, wire) = match options {
        [] => match compilation::compile(frontend, &input, &manifest) {
            Ok(unit) => (unit, HostTargets::default(), false),
            // The scalar admission refuses local payload enums, tuples, Result
            // and TryFrom, and exported mutable record roots. An unhosted LLBC
            // module then tries, in order, the checked live payload route
            // (which keeps the existing emitter's repeated observations) and
            // the standalone external-view route. Everything the scalar
            // admission accepts is unchanged, and if every route refuses, the
            // original refusal is reported.
            Err(refusal) => {
                if frontend == "llbc"
                    && compilation::payloads::selects_plain_live(&input, &manifest).unwrap_or(false)
                    && let Ok(live) = compilation::payloads::compile_live(&input, &manifest)
                {
                    let (js, declarations) = (live.emit()?, live.declarations()?);
                    fs::write(output, js)?;
                    fs::write(Path::new(&output).with_extension("d.mts"), declarations)?;
                    return Ok(());
                }
                if frontend == "llbc"
                    && let Ok((unit, targets)) =
                        compilation::compile_standalone_external(&input, &manifest)
                {
                    (unit, targets, true)
                } else {
                    return Err(refusal.into());
                }
            }
        },
        [flag, bindings] if frontend == "aeneas" && flag == "--host-bindings" => {
            let (unit, targets) =
                compilation::compile_hosted_aeneas(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        [flag, bindings] if frontend == "llbc" && flag == "--host-bindings" => {
            let (unit, imports) =
                compilation::compile_hosted_llbc(&input, &manifest, &fs::read(bindings)?)?;
            (
                unit,
                HostTargets {
                    imports,
                    ..HostTargets::default()
                },
                false,
            )
        }
        [flag, bindings, views]
            if frontend == "llbc" && flag == "--host-bindings" && views == "--wire-views" =>
        {
            let (unit, targets) =
                compilation::compile_hosted_llbc_wire(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        [flag, bindings, views, external]
            if frontend == "llbc"
                && flag == "--host-bindings"
                && views == "--wire-views"
                && external == "--external-views" =>
        {
            let (unit, targets) =
                compilation::compile_hosted_llbc_external(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        _ => return Err(usage.into()),
    };
    let (js, declarations) = unit_output::emit(unit, mappings, wire)?;
    fs::write(output, js)?;
    fs::write(Path::new(&output).with_extension("d.mts"), declarations)?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit refused: {error}");
        std::process::exit(1)
    }
}
