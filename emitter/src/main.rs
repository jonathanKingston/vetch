//! Default Rust-to-JavaScript entry point. All outputs use checked shared
//! compilation units and the Oxc backend. The historical printer is a
//! separate, feature-gated reference binary and is never a fallback.
mod shared_cli;

use std::{env, fs, path::Path, process::ExitCode};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [flag, rest @ ..] = args.as_slice()
        && flag == "--shared"
    {
        // Preserve explicit policy selection for existing adapter clients.
        return shared_cli::run(rest);
    }
    let Some(config) = args.get(2) else {
        return Err("usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    };
    let path = Path::new(config);
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // Byte profiles have dedicated extraction policies. An explicit binding
    // selects one before ordinary compilation. Both reject unrelated keys.
    if let [input, output, _] = args.as_slice()
        && let Ok(config) = serde_json::from_slice::<serde_json::Value>(&bytes)
        && (config.get("monomorphic").is_some() || config.get("fixed_arrays").is_some())
    {
        let output = Path::new(output);
        if output.extension().is_none_or(|s| s != "mjs") {
            return Err("expected .mjs output".into());
        }
        let input = fs::read(input).map_err(|e| e.to_string())?;
        let (js, types) = if config.get("monomorphic").is_some() {
            llbc_emit_js::mono_llbc::emit(&input, &bytes)?
        } else {
            let graph = llbc_emit_js::compilation::procedures::buffers(&input, &bytes)?;
            backend_js::procedures::lower(&graph)?
        };
        return llbc_emit_js::publication::write_new(&[
            (output.with_extension("d.mts"), types),
            (output.to_path_buf(), js),
        ]);
    }
    shared_cli::run_with(&args, Some(&bytes), shared_cli::Mode::Compiler)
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
