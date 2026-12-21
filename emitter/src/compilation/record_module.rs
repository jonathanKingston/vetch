//! Join independent, source-bound Aeneas sections. No calls between sections,
//! host mappings, inferred roles, or retry through another frontend.
use super::{BoundarySpec, checked_manifest, payloads, record_options, word_vectors};
use crate::declarations;
use backend_js::ClosedModule;
use core_ir::PointerWidth;
use serde::Deserialize;
use serde_json::json;
use std::collections::BTreeSet;

const BAD: &str = "expected a closed partition of named Aeneas record roots";

#[derive(Clone, Copy, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Role {
    Fields,
    Write,
    Pair,
    RecordOptions,
    ReadVector,
    WriteVector,
    ResultInput,
    OptionInput,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Section {
    role: Role,
    slots: Vec<usize>,
    document: String,
}

pub fn emit(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let manifest = checked_manifest(spec)?;
    let names = payloads::result_roots(&manifest.roots)?;
    let source = manifest.source_artifacts.as_ref().ok_or(BAD)?;
    let sections: Vec<Section> =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas record partition: {e}"))?;
    let has_options = sections.iter().any(|s| s.role == Role::OptionInput);
    if !matches!(
        (&manifest.boundary, has_options),
        (BoundarySpec::Scalars, false) | (BoundarySpec::Options, true)
    ) || names.len() > 256
        || names.len() != manifest.exports.len()
        || !(2..=names.len()).contains(&sections.len())
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || e.name != names[i]
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
        })
    {
        return Err(BAD.into());
    }
    // These two declaration families each have one private type namespace.
    for role in [Role::Fields, Role::RecordOptions] {
        if sections.iter().filter(|s| s.role == role).count() > 1 {
            return Err(BAD.into());
        }
    }
    let mut seen = BTreeSet::new();
    let mut module = ClosedModule::new(PointerWidth::Bits64);
    let mut types = String::new();
    for (ordinal, section) in sections.into_iter().enumerate() {
        if section.slots.is_empty()
            || section
                .slots
                .iter()
                .any(|&i| i >= names.len() || !seen.insert(i))
        {
            return Err(BAD.into());
        }
        let roots: Vec<_> = section.slots.iter().map(|&i| &manifest.roots[i]).collect();
        let exports: Vec<_> = section
            .slots
            .iter()
            .enumerate()
            .map(|(function, &i)| json!({"name":names[i],"function":function}))
            .collect();
        // No section can supply a second source, a private export name or a
        // caller-chosen boundary. Each reader still verifies its exact bytes.
        let boundary = if section.role == Role::OptionInput {
            "checked_rust_options"
        } else {
            "checked_rust_scalars"
        };
        let selected = serde_json::to_vec(&json!({"roots":roots,"exports":exports,"boundary":boundary,
            "source_artifacts":{"module_name":source.module_name,"llbc":source.llbc,"lean_module":source.lean_module}}))
            .map_err(|e| e.to_string())?;
        let doc = section.document.as_bytes();
        module = match section.role {
            Role::Fields => {
                let live = payloads::compile_live_aeneas(doc, &selected)?;
                types.push_str(&live.section_declarations()?);
                live.append(module)?
            }
            Role::Write | Role::Pair => {
                let (unit, targets) =
                    super::record_updates(doc, &selected, section.role == Role::Pair)?;
                let external = targets.external.ok_or(BAD)?;
                if !targets.imports.is_empty()
                    || !targets.owned_imports.is_empty()
                    || !targets.wire_imports.is_empty()
                    || !targets.wire_fields.is_empty()
                {
                    return Err(BAD.into());
                }
                let effects: Vec<_> = external.capabilities.iter().map(|e| e.id).collect();
                types.push_str(&declarations::external_partition(&unit, ordinal)?);
                module
                    .with_external(
                        &unit,
                        backend_js::CheckedExternalTargets {
                            roots: &external.roots,
                            effects: &effects,
                        },
                    )
                    .map_err(|e| e.to_string())?
            }
            Role::RecordOptions => {
                let (joined, part, _) =
                    record_options::append_aeneas(doc, &selected, Some(module))?;
                types.push_str(&part);
                joined
            }
            Role::ReadVector | Role::WriteVector => {
                let unit = if section.role == Role::ReadVector {
                    word_vectors::compile_live_aeneas(doc, &selected)?
                } else {
                    word_vectors::compile_live_updates(doc, &selected)?
                };
                types.push_str(&unit.declarations()?);
                module.with_vectors(&unit.0).map_err(|e| e.to_string())?
            }
            Role::ResultInput => {
                let inputs =
                    payloads::result_inputs::compile_aeneas(doc, &selected)?.into_receivers()?;
                types.push_str(&inputs.declarations()?);
                module.with_results(&inputs.0).map_err(|e| e.to_string())?
            }
            Role::OptionInput => {
                let unit = super::compile_option_inputs(doc, &selected)?;
                types.push_str(&declarations::emit(&unit)?);
                module.with_unit(&unit).map_err(|e| e.to_string())?
            }
        };
    }
    if seen.len() != names.len() {
        return Err(BAD.into());
    }
    let output = module.finish(&names).map_err(|e| e.to_string())?;
    Ok((output.source().to_owned(), types))
}
