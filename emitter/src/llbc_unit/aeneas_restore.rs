//! Preserve source identities while borrowing the already checked LLBC mount
//! graph for the Aeneas storage prefix.
use super::{PrivateDependencies, lower_configured};
use crate::{compilation::HostTargets, llbc as l};
use core_ir as c;
use std::collections::BTreeMap;

pub(crate) struct MountTarget {
    pub unit: c::CompilationUnit,
    pub bindings: HostTargets,
    pub functions: BTreeMap<String, c::FunctionId>,
    pub records: BTreeMap<c::RecordId, String>,
    pub enums: BTreeMap<c::EnumId, String>,
    pub hosts: BTreeMap<String, c::HostCapabilityId>,
}

pub(crate) fn checked_mount(
    source: &l::Source,
    root: &str,
    bindings: &[u8],
) -> Result<MountTarget, String> {
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.translated.pointer_width()? != c::PointerWidth::Bits64
    {
        return Err("Aeneas restore requires the pinned 64-bit LLBC extraction".into());
    }
    let (module, path) = root.split_once('.').ok_or("missing mount namespace")?;
    let leaf = path.rsplit('.').next().ok_or("missing mount name")?;
    let hosts = crate::llbc_host_capabilities::resolve(source, bindings)?;
    let lowered = lower_configured(
        source,
        &[leaf.to_owned()],
        c::PointerWidth::Bits64,
        &hosts,
        true,
        None,
        PrivateDependencies::default(),
    )?;
    let qualify = |path: &[l::PathPart]| {
        crate::aeneas_core::qualified_rust_path(module, &source.translated.crate_name, path)
    };
    let mut names = BTreeMap::new();
    let mut host_names = BTreeMap::new();
    for decl in source.translated.fun_decls.iter().flatten() {
        let Some(name) = qualify(&decl.item_meta.name) else {
            continue;
        };
        if let Some(signature) = lowered.calls.get(&decl.def_id)
            && names.insert(name.clone(), signature.function).is_some()
        {
            return Err("ambiguous private LLBC function identity".into());
        }
        if let Some(signature) = lowered.records.host_signatures.get(&decl.def_id)
            && host_names.insert(name, signature.capability).is_some()
        {
            return Err("ambiguous LLBC host identity".into());
        }
    }
    if names.get(root) != Some(&c::FunctionId(0)) {
        return Err("LLBC mount root differs from checked Aeneas identity".into());
    }
    let mut records = BTreeMap::new();
    let mut enums = BTreeMap::new();
    for decl in source.translated.type_decls.iter().flatten() {
        let Some(name) = qualify(&decl.item_meta.name) else {
            continue;
        };
        if let Some(&id) = lowered.records.ids.get(&decl.def_id) {
            records.insert(id, name.clone());
        }
        if let Some(id) = lowered.records.enums.selected_layout(decl.def_id) {
            enums.insert(id, name);
        }
    }
    let (program, capabilities, bindings) = lowered.into_artifacts();
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        vec![c::Export {
            name: leaf.to_owned(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        program.records,
        program.enums,
        capabilities,
    )
    .map_err(|e| e.to_string())?;
    Ok(MountTarget {
        unit,
        bindings,
        functions: names,
        records,
        enums,
        hosts: host_names,
    })
}
