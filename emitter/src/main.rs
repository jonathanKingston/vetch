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
