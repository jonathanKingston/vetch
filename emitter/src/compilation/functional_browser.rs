//! An explicit, jointly witnessed functional application. The checked
//! declarations establish call roles and the removal schedule. Charon
//! remains authoritative for live state, cleanup and host capabilities.
//! No path, precomputed role file or caller-supplied host URI is accepted.
use super::{BoundarySpec, HostTargets, checked_llbc, checked_manifest, close_program};
use crate::{llbc_host_capabilities, llbc_unit, sha256_hex};
use core_ir::{CompilationUnit, PointerWidth};

mod dispatch;

const REVISED: &str = "0068455410d3af0535e24b2e5618790a47a1d7effaf24c342396db63c88db6cb";

pub fn compile(
    input: &[u8],
    selection: &[u8],
    policy: &[u8],
    extract: impl FnOnce(&[String], &[String], &str, Option<&[u8]>) -> Result<Vec<u8>, String>,
) -> Result<(CompilationUnit, HostTargets), String> {
    if sha256_hex(policy) == dispatch::POLICY {
        return dispatch::compile(input, selection, policy, extract);
    }
    if sha256_hex(policy) != REVISED {
        return Err("unapproved registration and removal binding policy".into());
    }
    let manifest = checked_manifest(selection)?;
    let (source, profile) = checked_llbc(input, &manifest)?;
    if source.translated.crate_name != "todomvc"
        || profile != PointerWidth::Bits64
        || manifest.roots != ["mount", "unmount"]
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i || e.name != manifest.roots[i])
        || !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !manifest.payload_views.is_empty()
    {
        return Err("expected both original live application roots".into());
    }
    let witnesses = llbc_host_capabilities::resolve(&source, policy)?;
    let raw = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    let callbacks = llbc_unit::aeneas_callbacks::projection(&raw, policy)?;
    let patterns: serde_json::Value =
        serde_json::from_slice(&super::borrowed_pattern_projection(input)?)
            .map_err(|e| e.to_string())?;
    let plan = serde_json::json!({
        "callbacks": callbacks, "patterns": patterns, "authority": REVISED, "source": sha256_hex(input)
    });
    let plan = serde_json::to_vec(&plan).map_err(|e| e.to_string())?;
    let reply = extract(&manifest.roots, &[], "registered-browser", Some(&plan))?;
    let program: llbc_unit::CheckedApplication =
        serde_json::from_slice(&reply).map_err(|e| format!("functional registration: {e}"))?;
    if program.input != sha256_hex(input)
        || program.authority != REVISED
        || program.plan != sha256_hex(&plan)
    {
        return Err("stale functional registration witness".into());
    }
    let exported = manifest.exports.iter().map(|e| e.function).collect();
    let (program, capabilities, targets) = llbc_unit::lower_hosted_external(
        &source,
        &manifest.roots,
        profile,
        &witnesses,
        &exported,
        policy,
        llbc_unit::ExternalMode::Functional(Box::new(program)),
    )?;
    let unit = close_program(
        program,
        profile,
        manifest,
        capabilities,
        targets.external.clone(),
    )?;
    Ok((unit, targets))
}
