//! Partition a heterogeneous unhosted selection before lowering. Every group
//! is checked against the original LLBC, including all its reachable callees.
//! No failed matcher is retried under another boundary.
pub(super) mod fields;
use super::{
    BoundarySpec, Manifest, checked_manifest, compile, payloads, record_options, word_vectors,
};
use crate::{
    declarations, llbc as l,
    scalar_core::{owned_text, promoted_str, vectors},
};
use core_ir::{Type, UInt, VectorElement};
pub(super) use fields::push_declaration;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
const INVALID: &str = "invalid mixed public selection";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Family {
    Scalars,
    Fields,
    Vectors,
    FreshLoops,
    ByteIterators,
    Chars,
    CharPredicates,
    TextMaps,
    TextValues,
    ByteViews,
    StringBuilders,
    Text,
    TextResults,
    Results,
    RecordOptions,
    Payloads,
    Products,
    External,
}

fn optional_record(source: &l::Source, ty: &l::Type) -> bool {
    let l::Type::Adt(a) = ty else { return false };
    let types = &source.translated.type_decls;
    let Some(Some(d)) = types.get(a.id) else {
        return false;
    };
    let Ok(Some(payload)) = l::option_schema::payload(d, a) else {
        return false;
    };
    matches!(payload.get(), l::Type::Adt(row) if types.get(row.id).and_then(Option::as_ref)
        .is_some_and(|item|item.item_meta.is_local && item.kind["Struct"].is_array()))
}

struct Plan {
    groups: BTreeMap<Family, Vec<usize>>,
    options: bool,
    returns_record: bool,
}

// These hints never authorize a declaration or body. They reproduce the
// existing receiver-first selection independently for each selected root.
fn partition(source: &l::Source, manifest: &Manifest) -> Result<Plan> {
    let vectors = vectors::Intrinsics::type_metadata(source)?;
    let text = owned_text::Intrinsics::identify(source)?;
    let result = l::result_schema::identify(source)?;
    let option = l::option_schema::identify(source)?;
    let mut groups = BTreeMap::<Family, Vec<usize>>::new();
    let mut options = false;
    let mut returns_record = false;
    for (index, name) in manifest.roots.iter().enumerate() {
        let mut roots = source.translated.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.src == "Normal"
                && d.item_meta.attr_info.public
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let d = roots.next().ok_or(INVALID)?;
        if roots.next().is_some() {
            return Err(INVALID.into());
        }
        let sig: l::Signature = serde_json::from_value(d.signature.clone()).map_err(|_| INVALID)?;
        returns_record |= super::record_input::is_local_record(source, sig.output.get());
        // The live record receiver determines storage and loans even
        // when a later argument also looks like an independent text root.
        let kind = if super::text_maps::selected(source, &sig) {
            Family::TextMaps
        } else if let Some(role) = super::record_root(source, d) {
            match role {
                super::RecordInput::External => Family::External,
                super::RecordInput::Product => Family::Products,
            }
        } else if fields::candidate(source, d) {
            Family::Fields
        } else if super::string_arguments::char_iter::candidate(source, d) {
            Family::Chars
        } else if super::string_arguments::char_predicates::candidate(d) {
            Family::CharPredicates
        } else if crate::scalar_core::slice_iterators::bytes::candidate(source, d) {
            Family::ByteIterators
        } else if vectors::word_arguments::fresh_loops::candidate(source, d) {
            Family::FreshLoops
        } else if vectors.word_element(d).is_some()
            || vectors.nested_element(d).is_some()
            || vectors.row_candidate(source, d)
            || vectors.vector_field(source, d).is_some()
            || vectors.optional_element(d, option).is_some()
        {
            Family::Vectors
        } else if (text.is_string(sig.output.get())
            || matches!(sig.output.get(), l::Type::Scalar(_)))
            && super::text_values::candidate(source, d)
        {
            Family::TextValues
        } else if super::string_builders::candidate(source, d) {
            Family::StringBuilders
        } else if crate::llbc_unit::byte_view_root(source, d) {
            Family::ByteViews
        } else if sig
            .inputs
            .iter()
            .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
            || super::string_arguments::text_vector_root(&sig, &vectors, &text)
            || super::string_arguments::format_root(source, d)
        {
            if result.is_some_and(|r| matches!(sig.output.get(),l::Type::Adt(a) if a.id==r.def_id))
                && sig
                    .inputs
                    .iter()
                    .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
            {
                Family::TextResults
            } else {
                Family::Text
            }
        } else if result.is_some_and(|r| {
            sig.inputs
                .iter()
                .any(|v| matches!(v.get(),l::Type::Adt(adt) if adt.id==r.def_id))
        }) {
            Family::Results
        } else if sig
            .inputs
            .iter()
            .chain([&sig.output])
            .any(|v| optional_record(source, v.get()))
        {
            Family::RecordOptions
        } else if result
            .is_some_and(|r| matches!(sig.output.get(),l::Type::Adt(a) if a.id==r.def_id))
        {
            Family::Payloads
        } else {
            // An outer external selection can include a primitive Option
            // root. Its own manifest must authorize the Option boundary.
            options |= super::scalar_option_signature(source, d);
            Family::Scalars
        };
        groups.entry(kind).or_default().push(index);
    }
    Ok(Plan {
        groups,
        options,
        returns_record,
    })
}

// Root numbers in the original manifest point into the whole selection.
// Each submanifest is dense, with the same spelling and binding for each root.
fn spec(manifest: &Manifest, indices: &[usize], options: bool) -> Vec<u8> {
    let roots = indices
        .iter()
        .map(|&i| &manifest.roots[i])
        .collect::<Vec<_>>();
    let exports = indices
        .iter()
        .enumerate()
        .map(|(function, &i)| json!({"name":manifest.exports[i].name,"function":function}))
        .collect::<Vec<_>>();
    let boundary = if options {
        "checked_rust_options"
    } else {
        "checked_rust_scalars"
    };
    json!({"roots":roots,"exports":exports,"boundary":boundary})
        .to_string()
        .into_bytes()
}

fn scalar(ty: Type, options: bool) -> bool {
    matches!(
        ty,
        Type::Bool | Type::UInt(UInt::U8 | UInt::U32) | Type::F64 | Type::I32
    ) || (options
        && matches!(
            ty,
            Type::Option(
                core_ir::OptionPayload::UInt(UInt::U32)
                    | core_ir::OptionPayload::Bool
                    | core_ir::OptionPayload::I32
                    | core_ir::OptionPayload::F64
            )
        ))
}

fn scalar_section(unit: &core_ir::CompilationUnit) -> Result<()> {
    // An owned, fresh word vector can be returned by a scalar constructor.
    // No vector input, borrowed identity or record alias crosses this path.
    let options = unit.boundary() == core_ir::Boundary::CheckedRustOptions;
    if !unit.records().is_empty()
        || unit.exports().iter().any(|e| {
            let ir = unit.functions()[e.function.0].ir();
            !ir.parameters
                .iter()
                .copied()
                .all(|t| scalar(t, options) || (!options && t == Type::ByteSlice))
                || !(scalar(ir.result, options)
                    || ir.result == Type::Unit
                    || (!options
                        && matches!(
                            ir.result,
                            Type::Vector(VectorElement::UInt(UInt::U8 | UInt::U32))
                        )))
        })
    {
        return Err("unsupported mixed scalar signature".into());
    }
    Ok(())
}

/// Scalar parameters and results can hide a local vector loop or a private
/// field reservation. Request partitioning only for distinct families.
/// The partition still validates every body against the original source.
pub fn private_storage_mixture(source: &l::Source, selection: &[u8]) -> Result<bool> {
    let manifest = checked_manifest(selection)?;
    if manifest.roots.len() < 2 {
        return Ok(false);
    }
    let names = manifest.roots.into_iter().collect::<BTreeSet<_>>();
    let mut first = None;
    for d in source.translated.fun_decls.iter().flatten() {
        if !d.item_meta.is_local
            || !d.item_meta.attr_info.public
            || d.src != "Normal"
            || !d
                .item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| names.contains(name))
        {
            continue;
        }
        let kind = if fields::candidate(source, d) {
            Family::Fields
        } else if crate::scalar_core::slice_iterators::bytes::candidate(source, d) {
            Family::ByteIterators
        } else if vectors::word_arguments::fresh_loops::candidate(source, d) {
            Family::FreshLoops
        } else {
            Family::Scalars
        };
        if *first.get_or_insert(kind) != kind {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn emit_mixed(input: &[u8], selection: &[u8]) -> Result<Option<(String, String)>> {
    super::LlbcInput::new(input).emit_mixed(selection)
}

pub(in crate::compilation) fn compile_input(
    decoded: &super::LlbcInput<'_>,
    selection: &[u8],
) -> Result<Option<(String, String)>> {
    let manifest = checked_manifest(selection)?;
    let input = decoded.bytes;
    if manifest.roots.len() < 2 || matches!(manifest.boundary, BoundarySpec::Text) {
        return Ok(None);
    }
    // Every section rebuilds its record table. Reusing or dropping a view
    // indexed into the original table would change the public wire layout.
    if !manifest.payload_views.is_empty() {
        return Err("partitioned LLBC units cannot carry scalar payload views".into());
    }
    let (source, width) = decoded.checked(&manifest)?;
    let Plan {
        groups,
        options,
        returns_record,
    } = partition(source, &manifest)?;
    // Record constructors and projections share a nominal record table
    // with the live receivers and codecs in an external unit. Keep the
    // complete selection under that validator, including text decoders.
    if returns_record && groups.contains_key(&Family::External) {
        return Ok(None);
    }
    if groups.len() < 2 {
        return Ok(None);
    }
    // Keep established product/scalar, external/scalar and payload/scalar
    // programs in a single closed unit when the boundaries are compatible.
    if !options
        && groups.len() == 2
        && groups.contains_key(&Family::Scalars)
        && [Family::Products, Family::External, Family::Payloads]
            .iter()
            .any(|k| groups.contains_key(k))
    {
        return Ok(None);
    }
    // These sections separate private aliases by original export position
    // or a dedicated map prefix. Others still require legal binding names.
    let aliases = [
        Family::Scalars,
        Family::Fields,
        Family::FreshLoops,
        Family::ByteIterators,
        Family::TextMaps,
    ]
    .iter()
    .filter_map(|family| groups.get(family))
    .flatten()
    .copied()
    .collect::<BTreeSet<_>>();
    let mut names = BTreeSet::new();
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
        || manifest.roots.len() != manifest.exports.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || (if aliases.contains(&i) {
                    backend_js::validate_export_name(&e.name).is_err()
                } else {
                    !backend_js::is_binding_name(&e.name)
                })
                || e.name == "then"
                || e.name.starts_with('$')
                || !names.insert(&e.name)
        })
    {
        return Err(INVALID.into());
    }
    let mut module = backend_js::ClosedModule::new(width);
    let mut types = String::new();
    for (family, indices) in groups {
        let selected = spec(&manifest, &indices, family == Family::Scalars && options);
        module = match family {
            Family::TextMaps => {
                let (entries, declarations) = super::text_maps::compile(input, &selected)?;
                types.push_str(&declarations);
                module.with_text_maps(&entries)
            }
            Family::Fields => {
                let unit = fields::selected(source, width, &checked_manifest(&selected)?)?
                    .ok_or(INVALID)?;
                types.push_str(&declarations::mixed_section(&unit, &indices)?);
                module.with_unit(&unit)
            }
            Family::Vectors => {
                let roots = decoded.word_vectors(&selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations()?);
                module.with_vectors(&roots.0)
            }
            Family::TextResults => {
                let roots = decoded.string_results(&selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations());
                module.with_text_results(&roots.0)
            }
            Family::TextValues | Family::FreshLoops | Family::ByteIterators => {
                let unit = compile("llbc", input, &selected)?;
                types.push_str(&declarations::mixed_section(&unit, &indices)?);
                module.with_unit(&unit)
            }
            Family::Text
            | Family::ByteViews
            | Family::Chars
            | Family::CharPredicates
            | Family::StringBuilders => {
                let unit = decoded.string_arguments(&selected)?.ok_or(INVALID)?;
                types.push_str(&declarations::emit(&unit)?);
                module.with_unit(&unit)
            }
            Family::Results => {
                if !payloads::uses_value_layout(source, &selected)? {
                    return Err(INVALID.into());
                }
                let roots = payloads::result_inputs::compile(input, &selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations()?);
                module.with_results(&roots.0)
            }
            Family::RecordOptions => {
                let unit = compile("llbc", input, &selected)?;
                record_options::check(source, &selected)?;
                let checked = core_ir::record_options::Checked::new(&unit)?;
                types.push_str(&declarations::record_options(&checked)?);
                module.with_record_options(&checked)
            }
            Family::Products | Family::Payloads => {
                let live = if family == Family::Products {
                    payloads::compile_live_products(input, &selected)?
                } else {
                    if !payloads::uses_value_layout(source, &selected)? {
                        return Err(INVALID.into());
                    }
                    let live = payloads::compile_live(input, &selected)?;
                    live.check_owned_results()?;
                    live
                };
                types.push_str(&live.section_declarations()?);
                module = live.append(module)?;
                continue;
            }
            Family::External => {
                let (unit, targets) = super::compile_standalone_external(input, &selected)?;
                if !targets.imports.is_empty()
                    || !targets.owned_imports.is_empty()
                    || !targets.wire_imports.is_empty()
                    || !targets.wire_fields.is_empty()
                {
                    return Err(INVALID.into());
                }
                let external = targets.external.as_ref().ok_or(INVALID)?;
                let effects = external
                    .capabilities
                    .iter()
                    .map(|e| e.id)
                    .collect::<Vec<_>>();
                types.push_str(&declarations::external_section(&unit)?);
                module.with_external(
                    &unit,
                    backend_js::CheckedExternalTargets {
                        roots: &external.roots,
                        effects: &effects,
                    },
                )
            }
            Family::Scalars => {
                if payloads::uses_value_layout(source, &selected)? {
                    return Err("mixed scalar section requires a separate payload boundary".into());
                }
                let unit = compile("llbc", input, &selected)?;
                scalar_section(&unit)?;
                types.push_str(&declarations::mixed_section(&unit, &indices)?);
                module.with_unit(&unit)
            }
        }
        .map_err(|e| e.to_string())?;
    }
    let order = manifest
        .exports
        .into_iter()
        .map(|e| e.name)
        .collect::<Vec<_>>();
    let output = module.finish(&order).map_err(|e| e.to_string())?;
    Ok(Some((output.source().to_owned(), types)))
}

#[test]
fn partition_refuses_outer_record_layout_before_lowering() {
    let selection = br#"{"roots":["first","second"],"boundary":"checked_rust_scalars",
        "exports":[{"name":"first","function":0},{"name":"second","function":1}],
        "payload_views":[{"record":0,"variants":[["Item",["value"]]]}]}"#;
    assert_eq!(
        emit_mixed(b"[]", selection).unwrap_err(),
        "partitioned LLBC units cannot carry scalar payload views"
    );
}
