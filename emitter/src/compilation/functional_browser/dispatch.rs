//! Combine the source checker's authenticated mount, dispatcher and teardown
//! inputs in one registry. Nothing here accepts a user-supplied proof path.
use super::{BoundarySpec, HostTargets, checked_llbc, checked_manifest};
use crate::{
    aeneas_change_set_all::{self, Replay as Role},
    aeneas_drain::{self, DrainArtifacts, SourceFiles},
    aeneas_event_prefix as prefix,
    aeneas_mount_caller::{Replay, scoped},
    aeneas_on_event::EventReplays,
    aeneas_set_all as mutation,
    compilation::aeneas_live::SelectedExport,
    sha256_hex,
};
use core_ir::{CompilationUnit, PointerWidth};
use std::collections::BTreeMap;

pub(super) const POLICY: &str = "0b11bf025daa850cbf928ebf8d43b38c524baf68173f7abefed1f49fa9c620c3";

/// The private child sends the exact data bytes in a single response, including
/// the Lean objects. No paths or environment-selected replay files cross here.
struct Parts<'a>(BTreeMap<String, &'a [u8]>);

impl<'a> Parts<'a> {
    fn parse(bytes: &'a [u8], request: &[u8]) -> Result<Self, String> {
        let cut = bytes
            .iter()
            .position(|&c| c == b'\n')
            .ok_or("missing role ledger")?;
        let (stamp, entries): (String, Vec<(String, usize, String)>) =
            serde_json::from_slice(&bytes[..cut]).map_err(|e| e.to_string())?;
        if stamp != sha256_hex(request) {
            return Err("stale dispatch request".into());
        }
        let mut rest = &bytes[cut + 1..];
        let mut parts = BTreeMap::new();
        for (key, count, expected) in entries {
            let (part, next) = rest.split_at_checked(count).ok_or("truncated role bytes")?;
            if count == 0 || sha256_hex(part) != expected || parts.insert(key, part).is_some() {
                return Err("empty, altered or duplicate role".into());
            }
            rest = next;
        }
        if !rest.is_empty() {
            return Err("unclaimed role bytes".into());
        }
        Ok(Self(parts))
    }

    fn take(&mut self, role: &str) -> Result<&'a [u8], String> {
        self.0
            .remove(role)
            .ok_or_else(|| format!("missing checked {role} bytes"))
    }

    fn replay(&mut self, role: &str) -> Result<Replay<'a>, String> {
        let trusted = self.take(role)?;
        Ok(Replay {
            witness: trusted,
            trusted,
        })
    }

    fn event(&mut self, role: &str) -> Result<Role<'a>, String> {
        let trusted = self.take(role)?;
        Ok(Role {
            witness: trusted,
            trusted,
        })
    }

    fn pair(&mut self, role: &str) -> Result<Role<'a>, String> {
        Ok(Role {
            witness: self.take(role)?,
            trusted: self.take(&format!("{role}_checked"))?,
        })
    }
}

pub(super) fn compile(
    input: &[u8],
    selection: &[u8],
    policy: &[u8],
    extract: impl FnOnce(&[String], &[String], &str, Option<&[u8]>) -> Result<Vec<u8>, String>,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(selection)?;
    let (source, width) = checked_llbc(input, &manifest)?;
    if width != PointerWidth::Bits64
        || source.translated.crate_name != "todomvc"
        || manifest.roots != ["mount", "on_event", "unmount"]
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i || e.name != manifest.roots[i])
        || !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !manifest.payload_views.is_empty()
    {
        return Err("expected the complete live dispatch interface".into());
    }
    let request = serde_json::to_vec(&serde_json::json!({
        "input":sha256_hex(input), "bindings":std::str::from_utf8(policy).map_err(|e|e.to_string())?
    }))
    .map_err(|e| e.to_string())?;
    let response = extract(&manifest.roots, &[], "dispatched-browser", Some(&request))?;
    let mut parts = Parts::parse(&response, &request)?;
    let files = SourceFiles {
        lean: parts.take("source")?,
        lean_object: parts.take("module")?,
        llbc: input,
        bindings: policy,
    };
    let drain = parts.take("drain")?;
    let layout = parts.take("layout")?;
    let live = serde_json::to_vec(&aeneas_drain::verify_live_provenance(drain, files)?)
        .map_err(|e| e.to_string())?;
    let scope = scoped::Scope {
        document: Replay {
            witness: parts.take("mount")?,
            trusted: parts.take("mount_checked")?,
        },
        storage_certificate: parts.replay("storage_certificate")?,
        first_render: parts.replay("first_render")?,
        rust: parts.take("rust")?,
        checked_host: parts.take("host")?,
        source_provenance: parts.take("provenance")?,
        stable_proof: parts.take("stable_proof")?,
        stable_object: parts.take("stable_object")?,
        effect_locations: parts.take("locations")?,
        executed_prefixes: parts.take("prefixes")?,
        cleanup_check: parts.take("cleanup")?,
        oxc_check: parts.take("oxc")?,
        storage_javascript: parts.take("storage_js")?,
        storage_declarations: parts.take("storage_types")?,
    };
    let checked = scoped::prepare(
        scope,
        parts.replay("caller")?,
        parts.replay("restore")?,
        parts.replay("listeners")?,
        DrainArtifacts {
            witness: drain,
            layout,
            live_provenance: &live,
            source: files,
        },
        aeneas_drain::FunctionalReplay {
            witness: drain,
            layout,
        },
    )?;
    let dispatch = parts.take("dispatch")?;
    let dispatch = prefix::prepare_dispatch(
        prefix::DispatchArtifacts {
            witness: dispatch,
            lean: files.lean,
            lean_object: files.lean_object,
            llbc: input,
        },
        prefix::FunctionalReplay { witness: dispatch },
    )?;
    let set_all = parts.take("set_all")?;
    let update = mutation::prepare_set_all(
        mutation::SetAllArtifacts {
            witness: set_all,
            source: mutation::SourceFiles {
                lean: files.lean,
                lean_object: files.lean_object,
                llbc: input,
            },
        },
        mutation::FunctionalReplay { witness: set_all },
    )?;
    let change = aeneas_change_set_all::prepare(parts.event("change")?, &dispatch, &update, files)?;
    let event = EventReplays {
        change_apply: parts.event("change_apply")?,
        change_helpers: parts.pair("change_helpers")?,
        apply: parts.event("apply")?,
        submit: parts.event("submit")?,
        submit_hosts: parts.pair("submit_hosts")?,
        click: parts.event("click")?,
        removal: parts.event("removal")?,
        double_click: parts.event("double_click")?,
        double_click_body: parts.event("double_body")?,
        finish_keyboard: parts.event("keyboard")?,
        keydown_hosts: parts.pair("keyboard_hosts")?,
        title_edit: parts.event("title")?,
        hash_change: parts.event("hash")?,
    };
    let proof = parts.replay("closure")?;
    if !parts.0.is_empty() {
        return Err("unexpected dispatch role".into());
    }
    let selected = [
        SelectedExport {
            declaration: checked.root(),
            public_name: &manifest.exports[0].name,
        },
        SelectedExport {
            declaration: dispatch.declaration(),
            public_name: &manifest.exports[1].name,
        },
        SelectedExport {
            declaration: "TodoMvcModel.unmount",
            public_name: &manifest.exports[2].name,
        },
    ];
    checked.assemble_application(proof, &change, event, &selected)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_transport_binds_the_request_and_all_role_bytes() {
        let request = b"original dispatch";
        let mut ledger = vec![("caller", 3, sha256_hex(b"abc"))];
        let pack = |rows: &[(&str, usize, String)], body: &[u8]| {
            let header = serde_json::to_vec(&(sha256_hex(request), rows)).unwrap();
            [header.as_slice(), b"\n", body].concat()
        };
        let valid = pack(&ledger, b"abc");
        let mut roles = Parts::parse(&valid, request).unwrap();
        assert_eq!(roles.take("caller").unwrap(), b"abc");
        assert!(roles.take("caller").is_err());
        assert!(Parts::parse(&valid, b"changed").is_err());
        for bad in [&b"ab"[..], b"abc!", b"abd"] {
            assert!(Parts::parse(&pack(&ledger, bad), request).is_err());
        }
        ledger.push(ledger[0].clone());
        assert!(Parts::parse(&pack(&ledger, b"abcabc"), request).is_err());
        assert!(Parts::parse(&pack(&[("empty", 0, sha256_hex(b""))], b""), request).is_err());
    }
}
