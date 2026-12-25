//! A three-path opt-in command. The checked exporter is fixed at link time.
//! Never accept a caller-selected functional document or an alternate printer.
use std::{
    env, fs,
    io::Write,
    path::Path,
    process::{Command, ExitCode, Stdio},
};

fn check(
    input: &[u8],
    names: &[String],
    hosts: &[String],
    policy: &str,
    plan: Option<&[u8]>,
) -> Result<Vec<u8>, String> {
    let mut child = Command::new(env!("VETCH_NODE"))
        .arg(env!("VETCH_CHECKED_EXPORT"))
        .arg(env!("VETCH_BUNDLE"))
        .arg(env!("VETCH_STAGE"))
        .arg(env!("VETCH_LEAN"))
        .arg(env!("VETCH_PINS"))
        .arg(hosts.join(","))
        .arg(policy)
        .args(names)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("start checked export: {e}"))?;
    let sent = (|| {
        let mut pipe = child.stdin.take().expect("piped stdin");
        // A compact JSON line for the checked edits, followed by the
        // unchanged original bytes. A plan is never a command argument.
        if let Some(edits) = plan {
            pipe.write_all(edits)?;
            pipe.write_all(b"\n")?;
        }
        pipe.write_all(input)
    })();
    let result = child
        .wait_with_output()
        .map_err(|e| format!("wait for export: {e}"))?;
    if !result.status.success() {
        return Err(format!("checked export failed ({})", result.status));
    }
    sent.map_err(|e| format!("write input: {e}"))?;
    Ok(result.stdout)
}

fn emit(failed_check: &mut bool) -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [input, output, config] = args.as_slice() else {
        return Err("usage: aeneas-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    };
    let read = |path: &Path| fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
    let bindings = read(Path::new(config))?;
    let profile = ordinary::parse(&bindings)?;
    let input = read(Path::new(input))?;
    let output = Path::new(output);
    let export = |names: &[String], hosts: &[String], policy: &str, plan: Option<&[u8]>| {
        let document = check(&input, names, hosts, policy, plan);
        *failed_check = document.is_err();
        document
    };
    let emit = if profile.compact_locals {
        control::aeneas::emit
    } else if profile.readable_locals {
        dispatch::aeneas::emit
    } else {
        ordinary::aeneas::emit
    };
    emit(&input, output, &bindings, cfg!(reviewed), export)
}

fn main() -> ExitCode {
    let mut failed_check = false;
    match emit(&mut failed_check) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("Aeneas emission failed: {e}");
            if failed_check {
                ExitCode::from(2)
            } else {
                ExitCode::FAILURE
            }
        }
    }
}
