//! Lower one fully checked unit. Both opt-in CLI front ends must use the same
//! backend entry point and the same declaration generator for each route.
use core_ir::CompilationUnit;
use llbc_emit_js::compilation::HostTargets;

pub fn emit_closed_calls(
    unit: &CompilationUnit,
) -> Result<(String, String), Box<dyn std::error::Error>> {
    let module = backend_js::lower_closed_calls(unit)?;
    let types = llbc_emit_js::declarations::emit(unit)?;
    Ok((module.source().to_owned(), types))
}

pub fn emit_byte_reads(
    unit: &CompilationUnit,
    mode: backend_js::ByteReads,
) -> Result<(String, String), Box<dyn std::error::Error>> {
    let module = backend_js::lower_unit_with_byte_reads(unit, mode)?;
    let types = llbc_emit_js::declarations::emit(unit)?;
    Ok((module.source().to_owned(), types))
}

pub fn emit_indexed(
    unit: &CompilationUnit,
    compact: bool,
) -> Result<(String, String), Box<dyn std::error::Error>> {
    let mode = if compact {
        backend_js::ByteReads::CompactLoop
    } else {
        backend_js::ByteReads::CheckEveryRead
    };
    emit_byte_reads(unit, mode)
}

pub fn emit(
    unit: CompilationUnit,
    mappings: HostTargets,
    wire: bool,
) -> Result<(String, String), Box<dyn std::error::Error>> {
    let imports = mappings
        .imports
        .iter()
        .map(|mapping| backend_js::HostImport {
            capability: mapping.capability,
            specifier: &mapping.specifier,
            exported_name: &mapping.exported_name,
        })
        .collect::<Vec<_>>();
    let module = if wire {
        let wire_imports = mappings
            .wire_imports
            .iter()
            .map(|mapping| backend_js::CheckedWireImport {
                capability: mapping.capability,
                specifier: &mapping.specifier,
                exported_name: &mapping.exported_name,
            })
            .collect::<Vec<_>>();
        let fields = mappings
            .wire_fields
            .iter()
            .map(|field| backend_js::WireFieldTarget {
                capability: field.capability,
                field: field.field,
            })
            .collect::<Vec<_>>();
        let owned_imports = mappings
            .owned_imports
            .iter()
            .map(|mapping| backend_js::CheckedOwnedRecordImport {
                capability: mapping.capability,
                specifier: &mapping.specifier,
                exported_name: &mapping.exported_name,
            })
            .collect::<Vec<_>>();
        let wire = Some(backend_js::CheckedWireTargets {
            imports: &wire_imports,
            fields: &fields,
        });
        if let Some(external) = &mappings.external {
            let effects = external
                .capabilities
                .iter()
                .map(|entry| entry.id)
                .collect::<Vec<_>>();
            backend_js::lower_unit_with_external_targets(
                &unit,
                &imports,
                &owned_imports,
                wire,
                backend_js::CheckedExternalTargets {
                    roots: &external.roots,
                    effects: &effects,
                },
            )?
        } else {
            backend_js::lower_unit_with_checked_host_targets(&unit, &imports, &owned_imports, wire)?
        }
    } else {
        backend_js::lower_unit_with_checked_text_imports(&unit, &imports)?
    };
    let declarations = llbc_emit_js::declarations::emit(&unit)?;
    Ok((module.source().to_owned(), declarations))
}
