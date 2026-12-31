//! Publish complete checked artifacts for the opt-in compiler commands.
use std::{
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
};

/// Only compile_crate.sh can validate and retire an earlier certificate
/// tree. A partial clean may have removed both the module and its types.
pub fn check_module_output(output: &Path) -> Result<(), String> {
    if output.extension().is_none_or(|s| s != "mjs") {
        return Err("expected .mjs output".into());
    }
    let evidence = output.with_extension("certified");
    match evidence.symlink_metadata() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", evidence.display())),
        Ok(_) => Err(format!(
            "refusing to publish beside existing certification output {}. \
             Choose a fresh module name or rebuild with tools/compile_crate.sh",
            evidence.display()
        )),
    }
}

// Never truncate a caller's file. Roll back our own files on ordinary I/O
// errors. This is not crash-atomic publication across directories.
pub fn write_new(files: &[(PathBuf, String)]) -> Result<(), String> {
    let mut created = vec![];
    for (path, contents) in files {
        let written = File::create_new(path).and_then(|mut file| {
            created.push(path);
            file.write_all(contents.as_bytes())
        });
        if let Err(err) = written {
            let mut error = format!("{}: {err}", path.display());
            for file in created {
                if let Err(err) = fs::remove_file(file) {
                    error.push_str(&format!("; cleanup {}: {err}", file.display()));
                }
            }
            return Err(error);
        }
    }
    Ok(())
}
