//! Compile either scalar frontend into a complete AST-built ES module.
#[path = "../unit_output.rs"]
mod unit_output;
use std::{env, fs, path::Path};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage = "usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs [--host-bindings BINDINGS.json [--wire-views [--external-views]]] or scalar-unit-emit llbc INPUT MANIFEST.json OUTPUT.mjs --owned-payloads or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --live-products|--fresh-vectors|--text-values";
    let [frontend, input, manifest, output, options @ ..] = args.as_slice() else {
        return Err(usage.into());
    };
    let input = fs::read(input)?;
    let manifest = fs::read(manifest)?;
    use llbc_emit_js::compilation::{self, HostTargets};
    if let [flag, policy, mode] = options
        && frontend == "llbc"
        && flag == "--host-bindings"
        && mode == "--named-callbacks"
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let (js, types) =
            compilation::named_callbacks::compile(&input, &manifest, &fs::read(policy)?)?.emit()?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    if frontend == "aeneas"
        && let [flag] = options
        && matches!(flag.as_str(), "--fresh-vectors" | "--text-values")
    {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let unit = if flag == "--text-values" {
            compilation::compile_text_values(&input, &manifest)?
        } else {
            compilation::compile_fresh_aeneas(&input, &manifest)?
        };
        let (js, types) = unit_output::emit(unit, HostTargets::default(), false)?;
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
