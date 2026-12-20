//! Shared checked browser module emission for the scoped Aeneas replays.
use crate::sha256_hex;
use crate::{compilation::HostTargets, llbc_unit::LoweredLlbc};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use core_ir as c;
use std::{fs, path::Path};

pub(in crate::llbc_unit) fn emit(unit: &c::CompilationUnit, targets: &HostTargets) -> String {
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|target| HostImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let owned: Vec<_> = targets
        .owned_imports
        .iter()
        .map(|target| CheckedOwnedRecordImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let wire: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|target| CheckedWireImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|field| WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect();
    let external = targets.external.as_ref().unwrap();
    let effects: Vec<_> = external
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &external.roots,
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .into()
}

pub(super) fn module(lowered: LoweredLlbc<'_>, profile: c::PointerWidth) -> (String, String) {
    let (program, capabilities, targets) = lowered.into_artifacts();
    let exports = ["mount", "on_event", "unmount"]
        .into_iter()
        .enumerate()
        .map(|(id, name)| c::Export {
            name: name.into(),
            function: c::FunctionId(id),
        })
        .collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        program.functions,
        exports,
        profile,
        program.records,
        program.enums,
        capabilities,
        targets.external.clone().unwrap(),
    )
    .unwrap();
    (
        emit(&unit, &targets),
        crate::declarations::emit(&unit).unwrap(),
    )
}

pub(super) fn read(path: &Path) -> Vec<u8> {
    fs::read(path).unwrap()
}
pub(super) fn sha(bytes: &[u8]) -> String {
    sha256_hex(bytes)
}
