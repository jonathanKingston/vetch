mod emitter;
mod enum_bindings;
mod llbc;
#[allow(dead_code)] // The legacy executable never activates planned source storage.
mod llbc_storage_plan;
mod mono_llbc;
mod monomorphise;
mod option_bindings;
mod scalar_bindings;
mod scalar_core;
mod shared_cli;

use std::{env, fs, path::Path, process::ExitCode};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [flag, rest @ ..] = args.as_slice()
        && flag == "--shared"
    {
        return shared_cli::run(rest);
    }
    let (input, output, bindings, arities) = match args.as_slice() {
        [input, output, bindings] => (input, output, bindings, None),
        [input, output, bindings, flag, arities] if flag == "--export-arities" => {
            (input, output, bindings, Some(Path::new(arities)))
        }
        [_, _, _, flag] if flag == "--export-arities" => {
            return Err("usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json --export-arities OUTPUT.json".into());
        }
        // Default-mode refusals retain the historical diagnostic byte-for-byte.
        _ => return Err("usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json".into()),
    };
    let input = Path::new(&input);
    let output = Path::new(&output);
    let bindings = Path::new(&bindings);
    let read = |path: &Path| fs::read(path).map_err(|err| format!("{}: {err}", path.display()));
    let input = read(input)?;
    let config: serde_json::Value =
        serde_json::from_slice(&read(bindings)?).map_err(|err| format!("bindings JSON: {err}"))?;
    let module = if config.get("monomorphic").is_some() {
        if arities.is_some() {
            return Err("--export-arities is not supported for monomorphic bindings".into());
        }
        let (js, declarations) = mono_llbc::emit(&input, &config)?;
        emitter::EmittedModule {
            js,
            declarations,
            export_arities: Default::default(),
        }
    } else {
        let mut source: llbc::wire::File =
            serde_json::from_slice(&input).map_err(|err| format!("LLBC JSON: {err}"))?;
        monomorphise::run(&mut source.translated)?;
        let source = llbc::Source::try_from(source).map_err(|err| format!("LLBC JSON: {err}"))?;
        let bindings =
            serde_json::from_value(config).map_err(|err| format!("bindings JSON: {err}"))?;
        emitter::emit(source, bindings)?
    };
    fs::write(output, module.js).map_err(|err| format!("{}: {err}", output.display()))?;
    let typings = output.with_extension("d.mts");
    fs::write(&typings, module.declarations)
        .map_err(|err| format!("{}: {err}", typings.display()))?;
    if let Some(path) = arities {
        let data =
            serde_json::to_vec_pretty(&module.export_arities).map_err(|err| err.to_string())?;
        fs::write(path, data).map_err(|err| format!("{}: {err}", path.display()))?;
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("LLBC emission failed: {error}");
            ExitCode::FAILURE
        }
    }
}
