//! Selected Cargo extractions only. No detached LLBC, Cargo feature list,
//! package manifest or mutable metadata file is a feature witness.
use super::{Features, Input, REFUSED, reexport_roots, requirements, unique};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const VERSION: &str = "0.1.336 (e24d723784bbaf54f33165d3b50ef1fe056de168)";
const RUST: &str = "nightly-2026-11-25";

struct Job(PathBuf);
impl Drop for Job {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// Cargo uses "lib" only when no explicit crate type was selected.
// A build script has the same package ID but a different target kind.
fn library(kinds: &Value) -> bool {
    kinds.as_array().is_some_and(|kinds| {
        !kinds.is_empty()
            && kinds.iter().all(|k| {
                matches!(
                    k.as_str(),
                    Some("lib" | "rlib" | "dylib" | "cdylib" | "staticlib")
                )
            })
    })
}

fn extract(
    charon: &Path,
    package: &str,
    roots: &[&str],
    dest: &Path,
    guards: &Features,
    locked_probe: bool,
    discover: bool,
) -> Result<(Vec<u8>, Value), String> {
    let mut cmd = Command::new(charon);
    cmd.env("RUSTUP_TOOLCHAIN", RUST)
        .env("CARGO_PROFILE_DEV_OVERFLOW_CHECKS", "true")
        .args([
            "cargo",
            "--preset=aeneas",
            "--sysroot=default",
            "--no-dedup-serialized-ast",
        ])
        .arg("--dest-file")
        .arg(dest)
        .stderr(Stdio::inherit());
    for root in roots {
        // An unqualified name may be a re-export, which Charon cannot
        // always address directly. Every requested name is mandatory at
        // the subsequent definition and visibility check.
        let flag = if discover && root.matches("::").count() == 1 {
            "--start-from-if-exists"
        } else {
            "--start-from"
        };
        cmd.arg(format!("{flag}={root}"));
    }
    // Require the effective condition in rustc itself. This never enables
    // a feature. If a guard is false the whole crate becomes empty.
    for feature in guards {
        cmd.arg(format!(
            "--rustc-arg=-Zcrate-attr=cfg(feature=\"{feature}\")"
        ));
    }
    cmd.args(["--", "--lib", "--package", package, "--message-format=json"]);
    if locked_probe {
        cmd.args(["--locked", "--offline", "--quiet"]);
    }
    let report = cmd.output().map_err(|e| e.to_string())?;
    let events: Vec<Value> = serde_json::Deserializer::from_slice(&report.stdout)
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|e| format!("Cargo report: {e}"))?;
    for event in &events {
        if let Some(message) = event["message"]["rendered"].as_str() {
            eprint!("{message}");
        }
    }
    if !report.status.success()
        || events.last() != Some(&json!({"reason":"build-finished","success":true}))
    {
        return Err("selected Cargo extraction failed".into());
    }
    let artifact = unique(events.iter().filter(|e| {
        e["reason"] == "compiler-artifact"
            && e["package_id"] == package
            && library(&e["target"]["kind"])
    }))
    .map_err(|_| "expected one selected Cargo library")?;
    if artifact["fresh"] != false
        || artifact["profile"]["test"] != false
        || artifact["profile"]["overflow_checks"] != true
    {
        return Err("unexpected Cargo compilation unit".into());
    }
    let bytes = fs::read(dest).map_err(|e| e.to_string())?;
    Ok((bytes, artifact.clone()))
}

fn document(bytes: &[u8], unit: &Value) -> Result<Value, String> {
    let doc: Value = serde_json::from_slice(bytes).map_err(|e| format!("LLBC JSON: {e}"))?;
    let krate = &doc["translated"];
    if doc["charon_version"] != "0.1.336"
        || krate["preset"] != "Aeneas"
        || krate["runtime_checks"]["overflow_checks"] != true
        || krate["crate_name"] != unit["target"]["name"]
    {
        return Err("incorrect Cargo extraction identity".into());
    }
    Ok(doc)
}

pub fn from_cargo(
    charon: &Path,
    package: &str,
    roots: &[&str],
    output: &Path,
    locked_probe: bool,
) -> Result<(Input, Vec<String>), String> {
    let valid = |s: &str| {
        s != "_"
            && s.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
            && s.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
    };
    if roots.is_empty()
        || roots
            .iter()
            .any(|p| match p.split("::").collect::<Vec<_>>().as_slice() {
                ["crate", n] => !valid(n),
                ["crate", m, n] => !valid(m) || !valid(n),
                _ => true,
            })
        || package.is_empty()
        || package.starts_with('-')
        || !charon.is_absolute()
        || output.extension().is_none_or(|s| s != "llbc")
        || output.try_exists().map_err(|e| e.to_string())?
    {
        return Err("expected fresh output, package ID, extractor and starting paths".into());
    }
    for (arg, pin) in [("version", VERSION), ("toolchain-version", RUST)] {
        let version = Command::new(charon)
            .arg(arg)
            .output()
            .map_err(|e| e.to_string())?;
        if !version.status.success() || version.stdout.strip_suffix(b"\n") != Some(pin.as_bytes()) {
            return Err("expected pinned Charon and Rust versions".into());
        }
    }
    let folder = output.with_extension("vetch-extraction");
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(&folder).map_err(|e| e.to_string())?;
    let job = Job(folder);
    let (mut bytes, unit) = extract(
        charon,
        package,
        roots,
        &job.0.join("selected.llbc"),
        &Features::new(),
        locked_probe,
        true,
    )?;
    let doc = document(&bytes, &unit)?;
    let resolved;
    let mut paths = roots.to_vec();
    let (names, checked) = match requirements(&doc, roots) {
        Ok(selection) => selection,
        Err(reason) => {
            resolved = reexport_roots::resolve(&doc, roots).ok_or(reason)?;
            paths = resolved.iter().map(String::as_str).collect();
            let (again, receipt) = extract(
                charon,
                package,
                &paths,
                &job.0.join("definitions.llbc"),
                &Features::new(),
                locked_probe,
                false,
            )?;
            let final_doc = document(&again, &receipt)?;
            if receipt != unit
                || final_doc["translated"]["files"][0] != doc["translated"]["files"][0]
            {
                return Err("public re-export extraction changed".into());
            }
            bytes = again;
            requirements(&final_doc, &paths)?
        }
    };
    if !checked.is_empty() {
        let features = unit["features"].as_array().ok_or(REFUSED)?;
        if !checked.iter().all(|f| features.iter().any(|v| v == f)) {
            return Err(REFUSED.into());
        }
        let (again, receipt) = extract(
            charon,
            package,
            &paths,
            &job.0.join("guarded.llbc"),
            &checked,
            locked_probe,
            paths == roots,
        )?;
        if receipt != unit || again != bytes {
            return Err("guarded Cargo extraction changed".into());
        }
    }
    Ok((Input { bytes, checked }, names))
}

#[cfg(test)]
mod tests {
    use super::{json, library};
    #[test]
    fn cargo_library_targets() {
        for kinds in [
            json!(["lib"]),
            json!(["rlib"]),
            json!(["cdylib", "rlib"]),
            json!(["staticlib"]),
        ] {
            assert!(library(&kinds));
        }
        for kinds in [
            json!([]),
            json!("lib"),
            json!(["custom-build"]),
            json!(["bin"]),
            json!(["lib", "test"]),
        ] {
            assert!(!library(&kinds));
        }
    }
}
