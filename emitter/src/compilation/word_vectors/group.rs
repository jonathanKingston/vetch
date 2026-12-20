//! Assemble independently certified vector roots in one Oxc scope. Each
//! document keeps its exact encoding, source target and admission role.
//! There are no cross-document calls and no fallback between roles.
use super::{mixed, removal_section, update_actions, vector_entries};
use crate::aeneas_core as a;
use crate::compilation::{
    BoundarySpec, ExportSpec, Manifest, close_program, partition_manifest, payloads::result_roots,
};
use core_ir::PointerWidth;
use serde::Deserialize;
use std::collections::BTreeSet;

const BAD: &str = "expected a closed partition of named Aeneas vector roots";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Section {
    slots: Vec<usize>,
    document: String,
}

pub fn emit(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let manifest = partition_manifest(spec)?;
    let names = result_roots(&manifest.roots)?;
    let source = manifest.source_artifacts.as_ref().ok_or(BAD)?;
    let parts: Vec<Section> =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas vector partition: {e}"))?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || names.len() > 256
        || names.len() != manifest.exports.len()
        || !(2..=names.len()).contains(&parts.len())
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || e.name != names[i]
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
        })
    {
        return Err(BAD.into());
    }
    let mut seen = BTreeSet::new();
    let mut module = backend_js::ClosedModule::new(PointerWidth::Bits64);
    let mut types = String::new();
    for part in parts {
        if part.slots.is_empty()
            || part
                .slots
                .iter()
                .any(|&i| i >= names.len() || !seen.insert(i))
        {
            return Err(BAD.into());
        }
        let roots = part
            .slots
            .iter()
            .map(|&i| manifest.roots[i].clone())
            .collect::<Vec<_>>();
        let exports = part
            .slots
            .iter()
            .enumerate()
            .map(|(function, &i)| ExportSpec {
                name: names[i].clone(),
                function,
            })
            .collect::<Vec<_>>();
        let doc = part.document.as_bytes();
        let unit = if doc.starts_with(br#"{"live_aeneas_index":"#) {
            let (rust, reads) = a::live_index::lower(doc, &roots, Some(source))?;
            mixed::check_reads(&rust, &roots, &reads)?;
            vector_entries(exports, reads)?
        } else if doc.starts_with(br#"{"live_aeneas_update":"#) {
            let (rust, updates) = a::live_updates::lower(doc, &roots, Some(source))?;
            vector_entries(exports, update_actions(&rust, &roots, updates)?)?
        } else {
            let selection = Manifest {
                roots,
                exports,
                boundary: BoundarySpec::Scalars,
                source_artifacts: None,
                payload_views: vec![],
            };
            if doc.starts_with(br#"{"live_aeneas_remove_front":"#) {
                let (unit, offsets) = removal_section(doc, selection, Some(source))?;
                if offsets.is_some() {
                    return Err(BAD.into());
                }
                unit
            } else if doc.starts_with(br#"{"private_aeneas_result":"#) {
                let program = a::bound_word_vectors(doc, &selection.roots, Some(source))?;
                let unit = close_program(program, PointerWidth::Bits64, selection, vec![], None)?;
                types.push_str(&crate::declarations::emit(&unit)?);
                module = module.with_unit(&unit).map_err(|e| e.to_string())?;
                continue;
            } else {
                return Err(BAD.into());
            }
        };
        types.push_str(&unit.declarations()?);
        module = module.with_vectors(&unit.0).map_err(|e| e.to_string())?;
    }
    if seen.len() != names.len() {
        return Err(BAD.into());
    }
    let output = module.finish(&names).map_err(|e| e.to_string())?;
    Ok((output.source().to_owned(), types))
}
