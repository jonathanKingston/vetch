//! Explicit public root selection. All selected inputs must have a closed
//! scalar vector schedule. No imports or ambient host mappings participate.
use super::{BoundarySpec, checked_manifest};
use crate::{
    llbc as l,
    scalar_core::{dispatch_prefix::nominals, vectors::Intrinsics},
};
use core_ir::word_vectors::{Absent, Action, Element, Entry, Observation};
use std::collections::BTreeSet;

mod group;
mod mixed;
pub use group::emit as emit_group;

const ROOT: &str = "expected an unhosted word vector root";
pub struct Unit(pub(super) Vec<Entry>);

fn selected(d: &l::Declaration, name: &str) -> bool {
    d.src == "Normal"
        && d.item_meta.is_local
        && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
}

pub fn compile(input: &[u8], spec: &[u8]) -> Result<Option<Unit>, String> {
    super::LlbcInput::new(input).word_vectors(spec)
}

pub(in crate::compilation) fn compile_input(
    decoded: &super::LlbcInput<'_>,
    spec: &[u8],
) -> Result<Option<Unit>, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = decoded.checked(&manifest)?;
    let t = &source.translated;
    let types = Intrinsics::type_metadata(source)?;
    let option = l::option_schema::identify(source)?;
    if !t.fun_decls.iter().flatten().any(|d| {
        (types.word_element(d).is_some()
            || types.nested_element(d).is_some()
            || types.row_candidate(source, d)
            || types.vector_field(source, d).is_some()
            || types.optional_element(d, option).is_some())
            && manifest.roots.iter().any(|r| selected(d, r))
    }) {
        return Ok(None);
    }
    let actions = root_actions(source, &manifest.roots, option)?;
    let mut entries = vec![];
    let mut seen = BTreeSet::new();
    for e in manifest.exports {
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !seen.insert(e.name.clone()) {
            return Err(ROOT.into());
        }
        let (element, action, shape) = actions.get(e.function).ok_or(ROOT)?;
        let entry =
            Entry::typed(e.name, action.clone(), *element, profile).map_err(|e| e.to_string())?;
        entries.push(match shape {
            Shape::Row(row) => entry.with_row(row.clone())?,
            Shape::Field(field) => entry.with_vector_field(field.clone())?,
            Shape::Optional(absent) => entry.with_optional_vector(*absent)?,
            Shape::Direct => entry,
        });
    }
    if entries.is_empty() {
        return Err(ROOT.into());
    }
    Ok(Some(Unit(entries)))
}

enum Shape {
    Direct,
    Row(core_ir::word_vectors::Row),
    Field(String),
    Optional(Absent),
}

pub(crate) fn public_root<'a>(
    source: &'a l::Source,
    name: &str,
) -> Result<&'a l::Declaration, String> {
    let t = &source.translated;
    let mut candidates = t.fun_decls.iter().flatten().filter(|d| selected(d, name));
    let d = candidates.next().ok_or(ROOT)?;
    if candidates.next().is_some()
        || !nominals::closed_local(d)
        || !d.item_meta.attr_info.public
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || !matches!(d.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(krate,a)},l::PathPart::Ident{ident:(_,b)}] if krate==&t.crate_name && a==0 && b==0)
    {
        return Err(ROOT.into());
    }
    Ok(d)
}

fn check_identities(source: &l::Source) -> Result<(), String> {
    let t = &source.translated;
    if t.fun_decls.iter().enumerate().any(|(i, d)| {
        d.as_ref()
            .is_some_and(|d| d.item_meta.is_extern || d.def_id != i)
    }) || t
        .type_decls
        .iter()
        .enumerate()
        .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_impls.as_ref().is_none_or(|v| {
            v.iter()
                .enumerate()
                .any(|(i, d)| !d.is_null() && d["def_id"] != i)
        })
    {
        return Err(ROOT.into());
    }
    Ok(())
}

pub(super) fn fresh_loops(
    source: &l::Source,
    manifest: &super::Manifest,
) -> Result<Option<super::Program>, String> {
    use crate::scalar_core::vectors::word_arguments::fresh_loops;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !manifest
            .roots
            .iter()
            .all(|name| public_root(source, name).is_ok_and(|d| fresh_loops::candidate(source, d)))
    {
        return Ok(None);
    }
    check_identities(source)?;
    let intrinsics = Intrinsics::identify(source)?;
    let functions = manifest
        .roots
        .iter()
        .map(|name| fresh_loops::lower(source, &intrinsics, public_root(source, name)?))
        .collect::<Result<_, String>>()?;
    Ok(Some(super::Program {
        functions,
        records: vec![],
        enums: vec![],
    }))
}

fn root_actions(
    source: &l::Source,
    roots: &[String],
    option: Option<l::Id>,
) -> Result<Vec<(Element, Action, Shape)>, String> {
    check_identities(source)?;
    let intrinsics = Intrinsics::identify(source)?;
    let mut actions = vec![];
    for name in roots {
        let d = public_root(source, name)?;
        actions.push(if let Some(element) = intrinsics.word_element(d) {
            (
                element,
                intrinsics.word_action(source, d, element)?,
                Shape::Direct,
            )
        } else if let Some(element) = intrinsics.nested_element(d) {
            (
                element,
                intrinsics.nested_action(source, d, element)?,
                Shape::Direct,
            )
        } else if intrinsics.optional_element(d, option).is_some() {
            let (kind, action, absent) = intrinsics.optional_read(source, d)?;
            (kind, action, Shape::Optional(absent))
        } else if let Some(element) = intrinsics.vector_field(source, d) {
            let (action, name) = intrinsics.field_action(source, d, element)?;
            (element, action, Shape::Field(name))
        } else {
            let (element, action, row) = intrinsics.row_action(source, d)?;
            (element, action, Shape::Row(row))
        });
    }
    Ok(actions)
}

pub(super) fn check_row_name(
    source: &l::Source,
    ty: &serde_json::Value,
    root: &str,
    nominal: &str,
    error: &'static str,
) -> Result<(), String> {
    let t = &source.translated;
    let (decl, _) = nominals::product(source, ty)?;
    let (namespace, _) = root.split_once('.').ok_or(error)?;
    if !decl.item_meta.attr_info.public
        || !matches!(decl.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(krate,a)},l::PathPart::Ident{ident:(_,b)}] if krate==&t.crate_name && a==0 && b==0)
        || crate::aeneas_core::qualified_rust_path(namespace, &t.crate_name, &decl.item_meta.name)
            .as_deref()
            != Some(nominal)
    {
        return Err(error.into());
    }
    Ok(())
}

// Check the functional projection or fresh row against the original
// operation, nominal Rust type, loan ends and drops before using live objects.
fn check_rows(
    source: &l::Source,
    roots: &[String],
    reads: &[crate::aeneas_core::LiveVector],
) -> Result<(), String> {
    use crate::aeneas_core::LiveReceiver;
    const ABI: &str =
        "Aeneas row operation disagrees with the Rust vector, projection or initializer";
    if !reads.iter().any(|v| {
        matches!(v.receiver, LiveReceiver::Row { .. }) || matches!(v.action, Action::Nested { .. })
    }) {
        return Ok(());
    }
    let names = super::payloads::result_roots(roots)?;
    let witnesses = root_actions(source, &names, l::option_schema::identify(source)?)?;
    if witnesses.len() != reads.len() || roots.len() != reads.len() {
        return Err(ABI.into());
    }
    for ((root, name), (read, (kind, action, shape))) in
        roots.iter().zip(names).zip(reads.iter().zip(witnesses))
    {
        if matches!(read.action, Action::Nested { .. }) {
            if !matches!(read.receiver, LiveReceiver::Direct)
                || !matches!(shape, Shape::Direct)
                || read.element != kind
                || read.action != action
            {
                return Err(
                    "Aeneas nested read disagrees with the Rust row, leaf or selectors".into(),
                );
            }
            continue;
        }
        let LiveReceiver::Row { nominal, row } = &read.receiver else {
            return Err(ABI.into());
        };
        let Shape::Row(witness) = shape else {
            return Err(ABI.into());
        };
        if read.element != kind || read.action != action || row != &witness {
            return Err(ABI.into());
        }
        let caller = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|d| selected(d, &name))
            .ok_or(ABI)?;
        let input = &caller.signature["inputs"][0]["Untagged"];
        let vector = if action == Action::PushBorrowed {
            &input["Ref"][1]["Untagged"]
        } else {
            input
        };
        let ty = &vector["Adt"]["generics"]["types"][0];
        check_row_name(source, ty, root, nominal, ABI)?;
    }
    Ok(())
}

/// One exported binding for each authenticated direct read. Caller-provided
/// hosts, hidden helpers and alternative result layouts are outside this mode.
pub fn compile_live_aeneas(input: &[u8], spec: &[u8]) -> Result<Unit, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
    {
        return Err(ROOT.into());
    }
    let (source, actions) = crate::aeneas_core::live_index::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    check_rows(&source, &manifest.roots, &actions)?;
    live_unit(manifest, actions)
}

/// Both sections come from the same exact source-bound document. Export
/// indices refer to that document even if the public order differs.
pub fn emit_mixed_aeneas(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let manifest = mixed_manifest(spec)?;
    let (source, mixed) = crate::aeneas_core::live_index::mixed::lower_mixed(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    mixed::check_offsets(&source, &manifest.roots, &mixed)?;
    mixed::check_reads(&source, &mixed.vector_roots, &mixed.vectors)?;
    emit_sections(manifest, mixed.slots, mixed.scalars, mixed.vectors)
}

pub fn emit_mixed_updates(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let manifest = mixed_manifest(spec)?;
    let (source, mixed) = crate::aeneas_core::live_updates::lower_mixed(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    mixed::check_offsets(&source, &manifest.roots, &mixed)?;
    let vectors = update_actions(&source, &mixed.vector_roots, mixed.vectors)?;
    emit_sections(manifest, mixed.slots, mixed.scalars, vectors)
}

// Keep order and export identity common to both receiver pairings. Each
// remaining root is checked by its own decoder after the vector partition.
pub(super) fn split_reads(
    source: &l::Source,
    manifest: &mut super::Manifest,
    indices: &[usize],
    vectors: Vec<crate::aeneas_core::LiveVector>,
    invalid: &str,
) -> Result<(Vec<String>, Unit), String> {
    if indices.len() != vectors.len() {
        return Err(invalid.into());
    }
    let (order, roots, exports) = split_exports(manifest, indices, invalid)?;
    let indexed = checked_mixed_reads(source, &roots, exports, vectors)?;
    Ok((order, indexed))
}

type VectorExports = (Vec<String>, Vec<String>, Vec<super::ExportSpec>);

fn split_exports(
    manifest: &mut super::Manifest,
    indices: &[usize],
    invalid: &str,
) -> Result<VectorExports, String> {
    if manifest.exports.len() != manifest.roots.len()
        || indices.is_empty()
        || indices.len() >= manifest.roots.len()
    {
        return Err(invalid.into());
    }
    let mut names = BTreeSet::new();
    let mut order = Vec::new();
    let mut vector_roots = Vec::new();
    let mut vector_exports = Vec::new();
    let roots = std::mem::take(&mut manifest.roots);
    let exports = std::mem::take(&mut manifest.exports);
    for (i, (root, mut export)) in roots.into_iter().zip(exports).enumerate() {
        if export.function != i
            || !names.insert(export.name.clone())
            || !backend_js::is_binding_name(&export.name)
        {
            return Err(invalid.into());
        }
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        order.push(export.name.clone());
        if indices.get(vector_roots.len()) == Some(&i) {
            export.function = vector_roots.len();
            vector_roots.push(root);
            vector_exports.push(export);
        } else {
            export.function = manifest.roots.len();
            manifest.roots.push(root);
            manifest.exports.push(export);
        }
    }
    if vector_roots.len() != indices.len() {
        return Err(invalid.into());
    }
    Ok((order, vector_roots, vector_exports))
}

/// Partition exports only after authenticating the original order. Each
/// section uses its own authority and contributes to a single Oxc module.
pub fn emit_borrowed_writes(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    const ERROR: &str = "expected ordered borrowed vector and record exports";
    let mut manifest = mixed_manifest(spec)?;
    super::payloads::result_roots(&manifest.roots)?;
    let parts = crate::aeneas_core::live_updates::borrowed_writes(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let (order, roots, exports) = split_exports(&mut manifest, &parts.indices, ERROR)?;
    let actions = update_actions(&parts.source, &roots, parts.pushes)?;
    // An owned return shares the same successful functional equation.
    // This mode requires a live borrow at every original push.
    if actions
        .iter()
        .any(|v| !matches!(v.action, Action::PushBorrowed))
    {
        return Err("expected a borrowed vector push".into());
    }
    let vectors = vector_entries(exports, actions)?;
    manifest.source_artifacts = None;
    let (copies, targets) = super::close_updates(parts.copies, manifest, false)?;
    let external = targets.external.as_ref().ok_or(ERROR)?;
    let effects = external
        .capabilities
        .iter()
        .map(|e| e.id)
        .collect::<Vec<_>>();
    let module = backend_js::ClosedModule::new(core_ir::PointerWidth::Bits64)
        .with_vectors(&vectors.0)
        .and_then(|module| {
            module.with_external(
                &copies,
                backend_js::CheckedExternalTargets {
                    roots: &external.roots,
                    effects: &effects,
                },
            )
        })
        .and_then(|module| module.finish(&order))
        .map_err(|e| e.to_string())?;
    let mut types = vectors.declarations()?;
    types.push_str(&crate::declarations::external_section(&copies)?);
    Ok((module.source().to_owned(), types))
}

fn checked_mixed_reads(
    source: &l::Source,
    roots: &[String],
    exports: Vec<super::ExportSpec>,
    vectors: Vec<crate::aeneas_core::LiveVector>,
) -> Result<Unit, String> {
    mixed::check_reads(source, roots, &vectors)?;
    vector_entries(exports, vectors)
}

fn mixed_manifest(spec: &[u8]) -> Result<super::Manifest, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
    {
        return Err(ROOT.into());
    }
    Ok(manifest)
}

fn emit_sections(
    manifest: super::Manifest,
    slots: Vec<crate::aeneas_core::live_index::mixed::Slot>,
    scalars: Vec<core_ir::Function>,
    actions: Vec<crate::aeneas_core::LiveVector>,
) -> Result<(String, String), String> {
    use crate::aeneas_core::live_index::mixed::Slot;
    use core_ir::{Boundary, CompilationUnit, Export, FunctionId, PointerWidth};
    let mut names = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut scalar_exports = Vec::new();
    let mut vector_exports = Vec::new();
    for export in manifest.exports {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&export.name)
            || !names.insert(export.name.clone())
            || !seen.insert(export.function)
        {
            return Err(ROOT.into());
        }
        order.push(export.name.clone());
        match *slots.get(export.function).ok_or(ROOT)? {
            Slot::Vector(function) => vector_exports.push(super::ExportSpec {
                name: export.name,
                function,
            }),
            Slot::Scalar(function) => scalar_exports.push(Export {
                name: export.name,
                function: FunctionId(function),
            }),
        }
    }
    let profile = PointerWidth::Bits64;
    let vectors = vector_entries(vector_exports, actions)?;
    let offsets = CompilationUnit::validate(
        scalars,
        scalar_exports,
        Boundary::CheckedRustScalars,
        profile,
    )
    .map_err(|e| e.to_string())?;
    let output = backend_js::ClosedModule::new(profile)
        .with_vectors(&vectors.0)
        .and_then(|module| module.with_unit(&offsets))
        .and_then(|module| module.finish(&order))
        .map_err(|e| e.to_string())?;
    let mut declarations = vectors.declarations()?;
    declarations.push_str(&crate::declarations::emit(&offsets)?);
    Ok((output.source().to_owned(), declarations))
}

/// A pure pair does not grant access to a live vector. Match the selected
/// Rust caller, ordered pushes, removal, loans and nominal row before emitting.
pub fn compile_front_removal(input: &[u8], spec: &[u8]) -> Result<Unit, String> {
    let (unit, offsets) = checked_removal(input, spec)?;
    if offsets.is_some() {
        return Err(ROOT.into());
    }
    Ok(unit)
}

pub fn emit_front_removal(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let (unit, offsets) = checked_removal(input, spec)?;
    let Some(offsets) = offsets else {
        return unit.emit();
    };
    let module = backend_js::ClosedModule::new(core_ir::PointerWidth::Bits64)
        .with_vectors(&unit.0)
        .map_err(|e| e.to_string())?;
    offsets.finish(module, unit.declarations()?)
}

fn checked_removal(
    input: &[u8],
    spec: &[u8],
) -> Result<(Unit, Option<super::offsets::Offsets>), String> {
    let mut manifest = checked_manifest(spec)?;
    let artifacts = manifest.source_artifacts.take();
    removal_section(input, manifest, artifacts.as_ref())
}

fn removal_section(
    input: &[u8],
    mut manifest: super::Manifest,
    artifacts: Option<&crate::aeneas_core::SourceArtifacts>,
) -> Result<(Unit, Option<super::offsets::Offsets>), String> {
    const ABI: &str = "Aeneas removal disagrees with the Rust vector or call order";
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i || !backend_js::is_binding_name(&e.name))
    {
        return Err(ROOT.into());
    }
    let crate::aeneas_core::front_removal::Selected {
        source,
        removal: plan,
        offsets,
    } = crate::aeneas_core::front_removal::lower(input, &manifest.roots, artifacts)?;
    let offsets = super::offsets::Offsets::split(&source, &mut manifest, offsets)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err(ROOT.into());
    };
    backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    let names = super::payloads::result_roots(&manifest.roots)?;
    let witnesses = root_actions(&source, &names, l::option_schema::identify(&source)?)?;
    let [(item, action, shape)] = witnesses.as_slice() else {
        return Err(ABI.into());
    };
    if (*item != plan.item) || *action != plan.action {
        return Err(ABI.into());
    }
    // root_actions validates the exact LLBC signature, loans and body.
    // A move and a mutable borrow both yield Action::Remove. Only the
    // borrowed form returns the updated vector in the functional product.
    let t = &source.translated;
    let caller = t
        .fun_decls
        .iter()
        .flatten()
        .find(|d| selected(d, &names[0]))
        .ok_or(ABI)?;
    use crate::aeneas_core::front_removal::Receiver;
    let ty = &caller.signature["inputs"][0]["Untagged"];
    let receiver = match (ty.get("Ref"), ty.get("Adt")) {
        (Some(loan), None) if loan[2] == "Mut" => Receiver::Mutable,
        (None, Some(_)) => Receiver::Owned,
        _ => return Err(ABI.into()),
    };
    if receiver != plan.receiver {
        return Err(ABI.into());
    }
    let entry = Entry::typed(
        export.name.clone(),
        plan.action,
        plan.item,
        core_ir::PointerWidth::Bits64,
    )
    .map_err(|e| e.to_string())?;
    let entry = match (plan.row, shape) {
        (None, Shape::Direct) => entry,
        (Some((nominal, row)), Shape::Row(witness)) if &row == witness => {
            check_row_name(&source, &caller.signature["output"], root, &nominal, ABI)?;
            entry.with_row(row)?
        }
        _ => return Err(ABI.into()),
    };
    Ok((Unit(vec![entry]), offsets))
}

/// Reconcile the specialized functional read with its concrete Rust type.
/// The polymorphic Lean input alone cannot establish which ABI to use.
pub fn compile_f64_reads(input: &[u8], spec: &[u8]) -> Result<Unit, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err(ROOT.into());
    }
    let (source, reads) = crate::aeneas_core::live_index::lower_f64(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let roots = super::payloads::result_roots(&manifest.roots)?;
    let witnesses = root_actions(&source, &roots, l::option_schema::identify(&source)?)?;
    if witnesses.len() != reads.len()
        || witnesses
            .iter()
            .zip(&reads)
            .any(|((ty, action, shape), read)| {
                *ty != Element::F64
                    || read.element != *ty
                    || *action != read.action
                    || !matches!(shape, Shape::Direct)
            })
    {
        return Err("Aeneas f64 read disagrees with Rust element or selector".into());
    }
    live_unit(manifest, reads)
}

/// Aeneas supplies the operations. The checked original Rust declaration
/// distinguishes a move from a mutable reborrow with the same state result.
pub fn compile_live_updates(input: &[u8], spec: &[u8]) -> Result<Unit, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
    {
        return Err(ROOT.into());
    }
    let (source, updates) = crate::aeneas_core::live_updates::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let actions = update_actions(&source, &manifest.roots, updates)?;
    live_unit(manifest, actions)
}

fn update_actions(
    source: &l::Source,
    names: &[String],
    updates: crate::aeneas_core::live_updates::Schedules,
) -> Result<Vec<crate::aeneas_core::LiveVector>, String> {
    use crate::aeneas_core::live_updates::Schedules;
    let updates = match updates {
        Schedules::Rows(actions) => {
            check_rows(source, names, &actions)?;
            return Ok(actions);
        }
        Schedules::Scalars(updates) => updates,
    };
    let roots = super::payloads::result_roots(names).map_err(|_| ROOT)?;
    let witnesses = root_actions(source, &roots, l::option_schema::identify(source)?)?;
    if witnesses.len() != updates.len() {
        return Err(ROOT.into());
    }
    let mut actions = Vec::with_capacity(updates.len());
    for ((element, witness, shape), update) in witnesses.into_iter().zip(updates) {
        if !matches!(shape, Shape::Direct) {
            return Err(ROOT.into());
        }
        actions.push(crate::aeneas_core::LiveVector {
            element,
            action: update.authorize(element, &witness)?,
            receiver: crate::aeneas_core::LiveReceiver::Direct,
        });
    }
    Ok(actions)
}

fn live_unit(
    manifest: super::Manifest,
    actions: Vec<crate::aeneas_core::LiveVector>,
) -> Result<Unit, String> {
    if actions.len() != manifest.roots.len() {
        return Err(ROOT.into());
    }
    vector_entries(manifest.exports, actions)
}

fn vector_entries(
    exports: Vec<super::ExportSpec>,
    actions: Vec<crate::aeneas_core::LiveVector>,
) -> Result<Unit, String> {
    if exports.len() != actions.len() {
        return Err(ROOT.into());
    }
    let mut names = BTreeSet::new();
    let mut selected = BTreeSet::new();
    let mut entries = vec![];
    for export in exports {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&export.name)
            || !names.insert(export.name.clone())
            || !selected.insert(export.function)
        {
            return Err(ROOT.into());
        }
        let read = actions.get(export.function).ok_or(ROOT)?;
        let entry = Entry::typed(
            export.name,
            read.action.clone(),
            read.element,
            core_ir::PointerWidth::Bits64,
        )
        .map_err(|e| e.to_string())?;
        use crate::aeneas_core::LiveReceiver;
        entries.push(match &read.receiver {
            LiveReceiver::Field(field) => entry.with_vector_field(field.clone())?,
            LiveReceiver::Optional(value) => entry.with_optional_vector(*value)?,
            LiveReceiver::Direct => entry,
            LiveReceiver::Row { row, .. } => entry.with_row(row.clone())?,
        });
    }
    Ok(Unit(entries))
}

impl Unit {
    pub fn emit(&self) -> Result<(String, String), String> {
        let js = backend_js::word_vectors::lower(&self.0).map_err(|e| e.to_string())?;
        Ok((js.source().into(), self.declarations()?))
    }

    pub(super) fn declarations(&self) -> Result<String, String> {
        let mut ts = String::new();
        for entry in &self.0 {
            let name = &entry.core().exports()[0].name;
            let ty = match entry.element() {
                Element::Bool => "boolean",
                Element::U8 | Element::U32 | Element::I32 | Element::F64 => "number",
            };
            if entry.absent_value().is_some() {
                ts.push_str(&format!(
                    "export function {name}(v: null | {{ value: Array<{ty}> }}): {ty};\n"
                ));
                continue;
            }
            if let Some(field) = entry.vector_field() {
                let label = serde_json::Value::String(field.to_owned());
                ts.push_str(&format!(
                    "export function {name}(v: {{ {label}: Array<{ty}> }}): {ty};\n"
                ));
                continue;
            }
            if let Some(row) = entry.row() {
                let fields = row
                    .fields
                    .iter()
                    .map(|(field, kind)| {
                        let item = if *kind == Element::Bool {
                            "boolean"
                        } else {
                            "number"
                        };
                        format!("{}: {item}", serde_json::Value::String(field.clone()))
                    })
                    .collect::<Vec<_>>()
                    .join("; ");
                let receiver = format!("v: Array<{{ {fields} }}>");
                let signature = match entry.action() {
                    Action::Read(_) => format!("({receiver}): {ty}"),
                    Action::Remove(_) => format!("({receiver}): {{ {fields} }}"),
                    Action::PushBorrowed => format!("({receiver}, x: {ty}): void"),
                    _ => return Err(ROOT.into()),
                };
                ts.push_str(&format!("export function {name}{signature};\n"));
                continue;
            }
            let sig = match entry.action() {
                Action::Read(_) | Action::ReadPair { .. } | Action::Remove(_) => {
                    format!("(v: Array<{ty}>): {ty}")
                }
                Action::Edit(edit) => {
                    let mut params = format!("v: Array<{ty}>");
                    for (i, kind) in edit.parameters().iter().enumerate() {
                        let arg = if *kind == Element::Bool {
                            "boolean"
                        } else {
                            "number"
                        };
                        params.push_str(&format!(", p{i}: {arg}"));
                    }
                    let result = if edit.returns_element() { ty } else { "void" };
                    format!("({params}): {result}")
                }
                Action::Nested { .. } => format!("(v: Array<Array<{ty}>>): {ty}"),
                Action::ReturnOwned => format!("(v: Array<{ty}>): Array<{ty}>"),
                Action::IndexedPair(pair) => {
                    let indices = (0..pair.arity())
                        .map(|i| format!("i{i}: number"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("(v: Array<{ty}>, {indices}): {ty}")
                }
                Action::Observe(Observation::LengthPlusArgument) => {
                    format!("(v: Array<{ty}>, n: number): number")
                }
                Action::Observe(Observation::Length | Observation::Sum { .. })
                | Action::PopOrWord(_) => {
                    format!("(v: Array<{ty}>): number")
                }
                Action::ReadWidenedArgument => format!("(v: Array<{ty}>, i: number): number"),
                Action::ReadArgument | Action::ReadOffset(_) => {
                    format!("(v: Array<{ty}>, i: number): {ty}")
                }
                Action::PushSeries(series) => {
                    let arguments = (0..series.arity())
                        .map(|i| format!("x{i}: {ty}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let result = if series.removal().is_some() {
                        ty
                    } else {
                        "void"
                    };
                    format!("(v: Array<{ty}>, {arguments}): {result}")
                }
                Action::PushOwned => format!("(v: Array<{ty}>, x: {ty}): Array<{ty}>"),
                Action::PushBorrowed => format!("(v: Array<{ty}>, x: {ty}): void"),
            };
            ts.push_str(&format!("export function {name}{sig};\n"));
        }
        Ok(ts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{
        ExecutionError, FunctionId, Host, HostCapability, HostFailure, Trap, UInt, Value,
    };
    fn size(value: u64) -> Value {
        Value::UInt {
            ty: UInt::Usize,
            value,
        }
    }
    fn word(value: u64) -> Value {
        Value::UInt {
            ty: UInt::U32,
            value,
        }
    }
    struct Live {
        length: u64,
        fail: bool,
        wrong: bool,
        trace: Vec<&'static str>,
        stored: Vec<Value>,
    }
    impl Host for Live {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            let out = match cap.name.as_str() {
                "word_vec_length" => {
                    self.trace.push("len");
                    assert!(args.is_empty());
                    size(self.length)
                }
                "word_vec_element" => {
                    self.trace.push("read");
                    let index = if self.length == 1 << 32 {
                        u64::from(u32::MAX)
                    } else {
                        2
                    };
                    assert_eq!(args, [size(index)]);
                    word(19)
                }
                "word_vec_push" => {
                    self.trace.push("push");
                    assert_eq!(args, [word(17)]);
                    self.stored.extend_from_slice(args);
                    Value::Unit
                }
                _ => panic!("unauthorized operation"),
            };
            if self.fail && cap.name != "word_vec_length" {
                return Err(HostFailure {
                    message: "token".into(),
                });
            }
            Ok(if self.wrong && cap.name == "word_vec_element" {
                Value::Bool(true)
            } else {
                out
            })
        }
    }
    #[test]
    #[ignore = "requires the pinned nested vector extraction"]
    fn nested_receiver() {
        let input = std::fs::read(std::env::var_os("LLBC_NESTED_VECTORS").unwrap()).unwrap();
        let manifest=br#"{"roots":["nested","inner","flag"],"exports":[{"name":"nested","function":0},{"name":"inner","function":1},{"name":"flag","function":2}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        for (entry, (outer, inner)) in roots.0.iter().zip([(0, 0), (1, 2), (0, 1)]) {
            assert_eq!(entry.action(), Action::Nested { outer, inner });
        }
        struct Rows {
            lengths: [u64; 2],
            steps: Vec<String>,
            stop: usize,
            boolean: bool,
        }
        impl Host for Rows {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                let v = match cap.name.as_str() {
                    "word_vec_length" => {
                        assert!(args.is_empty());
                        size(self.lengths[0])
                    }
                    "word_vec_select_length" => {
                        assert_eq!(args, [size(if self.boolean { 0 } else { 1 })]);
                        size(self.lengths[1])
                    }
                    "word_vec_element" => {
                        assert_eq!(args, [size(if self.boolean { 1 } else { 2 })]);
                        if self.boolean {
                            Value::Bool(false)
                        } else {
                            word(52)
                        }
                    }
                    _ => panic!("unknown nested operation"),
                };
                self.steps.push(cap.name.clone());
                if self.steps.len() == self.stop {
                    return Err(HostFailure {
                        message: "exception".into(),
                    });
                }
                Ok(v)
            }
        }
        let mut host = Rows {
            lengths: [2, 3],
            steps: vec![],
            stop: 0,
            boolean: false,
        };
        let run = |live: &mut Rows| {
            let u = roots.0[if live.boolean { 2 } else { 1 }].core();
            live.steps.clear();
            u.execute_with_host(FunctionId(0), &[], 128, &mut u.record_storage(), live)
        };
        let names = [
            "word_vec_length",
            "word_vec_select_length",
            "word_vec_element",
        ];
        assert_eq!(run(&mut host), Ok(word(52)));
        assert_eq!(host.steps, names);
        for (lengths, n) in [([1, 3], 1), ([2, 2], 2)] {
            host.lengths = lengths;
            assert_eq!(
                run(&mut host),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(host.steps, names[..n]);
        }
        host.boolean = true;
        host.lengths = [1, 2];
        assert_eq!(run(&mut host), Ok(Value::Bool(false)));
        for n in 1..=3 {
            host.stop = n;
            assert!(
                matches!(run(&mut host),Err(ExecutionError::HostFailure{error,..}) if error.message=="exception")
            );
            assert_eq!(host.steps, names[..n]);
        }
    }
    struct OptionalElements {
        length: u64,
        value: Value,
        seen: Vec<Value>,
    }
    impl Host for OptionalElements {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            match cap.name.as_str() {
                "word_vec_length" if args.is_empty() => Ok(size(self.length)),
                "word_vec_element" => {
                    self.seen.extend_from_slice(args);
                    Ok(self.value.clone())
                }
                _ => panic!("unexpected vector effect"),
            }
        }
    }
    #[test]
    #[ignore = "requires the optional Boolean vector extraction"]
    fn optional_bool_vector() {
        use core_ir::word_vectors::Effect;
        let input = std::fs::read(std::env::var_os("LLBC_OPTIONAL_BOOL_VECTOR").unwrap()).unwrap();
        let manifest=br#"{"roots":["first","next"],"exports":[{"name":"first","function":0},{"name":"next","function":1}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        for (i, fallback) in [false, true].into_iter().enumerate() {
            let entry = &roots.0[i];
            assert_eq!(entry.absent_value(), Some(Absent::Flag(fallback)));
            assert_eq!(entry.action(), Action::Read(i as u32));
            assert_eq!(entry.effects(), [Effect::Length, Effect::Read]);
            let u = entry.core();
            assert!(
                Entry::new("n".into(), Action::Read(0), u.profile())
                    .unwrap()
                    .with_optional_vector(Absent::Flag(fallback))
                    .is_err()
            );
            let mut host = OptionalElements {
                length: i as u64,
                value: Value::Bool(!fallback),
                seen: vec![],
            };
            let run = |h: &mut OptionalElements| {
                u.execute_with_host(FunctionId(0), &[], 100, &mut u.record_storage(), h)
            };
            assert_eq!(
                run(&mut host),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert!(host.seen.is_empty());
            host.length += 1;
            assert_eq!(run(&mut host), Ok(Value::Bool(!fallback)));
            assert_eq!(host.seen, [size(i as u64)]);
            host.value = word(1);
            assert!(matches!(
                run(&mut host),
                Err(ExecutionError::HostResultShape(_))
            ));
        }
    }

    #[test]
    #[ignore = "requires the optional word vector extraction"]
    fn optional_vector() {
        use core_ir::word_vectors::{Effect, Row, RowOp};
        let input = std::fs::read(std::env::var_os("LLBC_OPTIONAL_VECTOR").unwrap()).unwrap();
        let manifest=br#"{"roots":["first","next"],"exports":[{"name":"first","function":0},{"name":"next","function":1}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        for (i, n) in [0, u32::MAX].into_iter().enumerate() {
            let entry = &roots.0[i];
            assert_eq!(entry.absent_value(), Some(Absent::Word(n)));
            assert_eq!(entry.action(), Action::Read(i as u32));
            assert_eq!(entry.effects(), [Effect::Length, Effect::Read]);
            let u = entry.core();
            let run = |h: &mut OptionalElements| {
                u.execute_with_host(FunctionId(0), &[], 100, &mut u.record_storage(), h)
            };
            let mut host = OptionalElements {
                length: i as u64,
                value: word(71),
                seen: vec![],
            };
            assert_eq!(
                run(&mut host),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert!(host.seen.is_empty());
            host.length += 1;
            assert_eq!(run(&mut host), Ok(word(71)));
            assert_eq!(host.seen, [size(i as u64)]);
            let make = |action| Entry::new("item".into(), action, u.profile()).unwrap();
            for bad in [
                Action::Remove(0),
                Action::ReadArgument,
                Action::PushBorrowed,
                Action::Read(u32::MAX),
            ] {
                assert!(make(bad).with_optional_vector(n).is_err());
            }
            let read = || make(Action::Read(0));
            let optional = || read().with_optional_vector(n).unwrap();
            assert!(optional().with_optional_vector(n).is_err());
            assert!(optional().with_vector_field("value".into()).is_err());
            assert!(
                read()
                    .with_vector_field("value".into())
                    .unwrap()
                    .with_optional_vector(n)
                    .is_err()
            );
            let row = || Row {
                fields: vec![("x".into(), Element::U32)],
                operation: RowOp::Field(0),
            };
            assert!(optional().with_row(row()).is_err());
            assert!(
                read()
                    .with_row(row())
                    .unwrap()
                    .with_optional_vector(n)
                    .is_err()
            );
            assert!(
                Entry::typed("flag".into(), Action::Read(0), Element::Bool, u.profile())
                    .unwrap()
                    .with_optional_vector(n)
                    .is_err()
            );
        }
    }

    #[test]
    #[ignore = "requires the checked vector field extraction"]
    fn borrowed_vector_field() {
        use core_ir::word_vectors::{Effect, Row, RowOp};
        let input = std::fs::read(std::env::var_os("LLBC_VECTOR_FIELD").unwrap()).unwrap();
        let manifest=br#"{"roots":["head","enabled"],"exports":[{"name":"head","function":0},{"name":"enabled","function":1}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        struct Field(Vec<Value>, u64);
        impl Host for Field {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                match cap.name.as_str() {
                    "word_vec_length" if args.is_empty() => Ok(size(self.1)),
                    "word_vec_element" => {
                        self.0.extend_from_slice(args);
                        if args == [size(0)] {
                            Ok(word(14))
                        } else {
                            Ok(Value::Bool(true))
                        }
                    }
                    _ => panic!("unexpected field effect"),
                }
            }
        }
        for (i, (key, want)) in [("numbers", word(14)), ("bits", Value::Bool(true))]
            .into_iter()
            .enumerate()
        {
            let root = &roots.0[i];
            assert_eq!(root.vector_field(), Some(key));
            assert_eq!(root.effects(), [Effect::Length, Effect::Read]);
            let u = root.core();
            let mut host = Field(vec![], i as u64);
            let run = |h: &mut Field| {
                u.execute_with_host(FunctionId(0), &[], 100, &mut u.record_storage(), h)
            };
            assert_eq!(
                run(&mut host),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert!(host.0.is_empty());
            host.1 += 1;
            assert_eq!(run(&mut host), Ok(want));
            assert_eq!(host.0, [size(i as u64)]);
            let make = |action| Entry::new("item".into(), action, u.profile()).unwrap();
            for bad in [
                Action::Remove(0),
                Action::ReturnOwned,
                Action::PushBorrowed,
                Action::Read(u32::MAX),
            ] {
                assert!(make(bad).with_vector_field(key.into()).is_err());
            }
            let read = || make(Action::Read(0));
            assert!(read().with_vector_field("__proto__".into()).is_err());
            let field = || read().with_vector_field(key.into()).unwrap();
            assert!(field().with_vector_field(key.into()).is_err());
            let row = || Row {
                fields: vec![("x".into(), Element::U32)],
                operation: RowOp::Field(0),
            };
            assert!(field().with_row(row()).is_err());
            assert!(
                read()
                    .with_row(row())
                    .unwrap()
                    .with_vector_field(key.into())
                    .is_err()
            );
        }
    }

    #[test]
    #[ignore = "requires the pinned record removal extraction"]
    fn row_removal() {
        use core_ir::word_vectors::{Effect, Row, RowOp};
        let input = std::fs::read(std::env::var_os("LLBC_ROW_REMOVAL").unwrap()).unwrap();
        let manifest = br#"{"roots":["front","second"],"exports":[{"name":"front","function":0},{"name":"second","function":1}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        struct Rows {
            length: u64,
            taken: Vec<Value>,
            fail: bool,
        }
        impl Host for Rows {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                match cap.name.as_str() {
                    "word_vec_length" if args.is_empty() => Ok(size(self.length)),
                    "word_vec_remove_row" => {
                        assert_eq!(cap.result, core_ir::Type::Unit);
                        self.taken.extend_from_slice(args);
                        if self.fail {
                            return Err(HostFailure {
                                message: "after removal".into(),
                            });
                        }
                        Ok(Value::Unit)
                    }
                    _ => panic!("unexpected call"),
                }
            }
        }
        for (i, entry) in roots.0.iter().enumerate() {
            assert_eq!(entry.effects(), [Effect::Length, Effect::RemoveRow]);
            let row = entry.row().unwrap();
            assert_eq!(row.operation, RowOp::Remove);
            let u = entry.core();
            let run = |h: &mut Rows| {
                u.execute_with_host(FunctionId(0), &[], 100, &mut u.record_storage(), h)
            };
            let mut host = Rows {
                length: i as u64,
                taken: vec![],
                fail: false,
            };
            assert!(matches!(
                run(&mut host),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            ));
            assert!(host.taken.is_empty());
            host.length += 1;
            assert_eq!(run(&mut host), Ok(Value::Unit));
            assert_eq!(host.taken, [size(i as u64)]);
            host.fail = true;
            assert!(
                matches!(run(&mut host),Err(ExecutionError::HostFailure{error,..}) if error.message=="after removal")
            );
            assert_eq!(host.taken, [size(i as u64), size(i as u64)]);
            for (action, fields) in [
                (Action::Read(0), row.fields.clone()),
                (Action::PushBorrowed, row.fields.clone()),
                (Action::Remove(u32::MAX), row.fields.clone()),
                (Action::Remove(0), vec![]),
                (Action::Remove(0), vec![("__proto__".into(), Element::Bool)]),
            ] {
                let bad = Entry::typed("bad".into(), action, Element::Bool, u.profile()).unwrap();
                assert!(
                    bad.with_row(Row {
                        fields,
                        operation: RowOp::Remove
                    })
                    .is_err()
                );
            }
        }
    }

    #[test]
    #[ignore = "requires the pinned record vector extraction"]
    fn checked_row_effects() {
        use core_ir::word_vectors::{Init, Row, RowOp};
        let input = std::fs::read(std::env::var_os("LLBC_RECORD_VECTORS").unwrap()).unwrap();
        let manifest=br#"{"roots":["tags","active","add","add_flag"],"exports":[{"name":"tags","function":0},{"name":"active","function":1},{"name":"add","function":2},{"name":"add_flag","function":3}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        let fields = vec![
            ("tag".to_owned(), Element::U32),
            ("active".to_owned(), Element::Bool),
        ];
        for (entry, operation) in roots.0.iter().zip([
            RowOp::Field(0),
            RowOp::Field(1),
            RowOp::Append(vec![Init::Argument, Init::Bool(false)]),
            RowOp::Append(vec![Init::U32(17), Init::Argument]),
        ]) {
            assert_eq!(
                entry.row(),
                Some(&Row {
                    fields: fields.clone(),
                    operation
                })
            );
        }
        struct Rows(Vec<&'static str>);
        impl Host for Rows {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                match cap.name.as_str() {
                    "word_vec_length" => {
                        self.0.push("len");
                        Ok(size(2))
                    }
                    "word_vec_element" if args == [size(0)] => {
                        self.0.push("first");
                        Ok(word(19))
                    }
                    "word_vec_element" if args == [size(1)] => {
                        self.0.push("second");
                        Ok(Value::Bool(true))
                    }
                    "word_vec_push" if args == [word(42)] => {
                        self.0.push("push");
                        Ok(Value::Unit)
                    }
                    "word_vec_push" if args == [Value::Bool(false)] => {
                        self.0.push("throw");
                        Err(HostFailure {
                            message: "stop".into(),
                        })
                    }
                    _ => panic!("unexpected call"),
                }
            }
        }
        let mut host = Rows(vec![]);
        let mut run = |index: usize, args: &[Value]| {
            let u = roots.0[index].core();
            u.execute_with_host(FunctionId(0), args, 100, &mut u.record_storage(), &mut host)
        };
        assert_eq!(run(0, &[]), Ok(word(19)));
        assert_eq!(run(1, &[]), Ok(Value::Bool(true)));
        assert_eq!(run(2, &[word(42)]), Ok(Value::Unit));
        assert!(
            matches!(run(3,&[Value::Bool(false)]),Err(ExecutionError::HostFailure{error,..}) if error.message=="stop")
        );
        assert_eq!(host.0, ["len", "first", "len", "second", "push", "throw"]);
        for (action, operation) in [
            (Action::Read(0), RowOp::Field(1)),
            (Action::Read(0), RowOp::Field(2)),
            (
                Action::PushOwned,
                RowOp::Append(vec![Init::Argument, Init::Bool(false)]),
            ),
            (
                Action::PushBorrowed,
                RowOp::Append(vec![Init::Argument, Init::Argument]),
            ),
            (
                Action::PushBorrowed,
                RowOp::Append(vec![Init::Argument, Init::U32(3)]),
            ),
            (
                Action::PushBorrowed,
                RowOp::Append(vec![Init::U32(1), Init::Bool(false)]),
            ),
        ] {
            let entry = Entry::new("bad".into(), action, roots.0[0].core().profile()).unwrap();
            assert!(
                entry
                    .with_row(Row {
                        fields: fields.clone(),
                        operation
                    })
                    .is_err()
            );
        }
    }
    #[test]
    #[ignore = "requires pinned word vector LLBC"]
    fn live_vector_operations() {
        let input = std::fs::read(std::env::var_os("LLBC_WORD_VECTORS").unwrap()).unwrap();
        let manifest=br#"{"roots":["third","append","extend"],"exports":[{"name":"third","function":0},{"name":"append","function":1},{"name":"extend","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        assert_eq!(
            unit.0.iter().map(Entry::action).collect::<Vec<_>>(),
            [Action::Read(2), Action::PushOwned, Action::PushBorrowed]
        );
        let run = |i: usize, args: &[Value], live: &mut Live| {
            let u = unit.0[i].core();
            u.execute_with_host(FunctionId(0), args, 128, &mut u.record_storage(), live)
        };
        let mut live = Live {
            length: 2,
            fail: false,
            wrong: false,
            trace: vec![],
            stored: vec![],
        };
        assert_eq!(
            run(0, &[], &mut live),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert_eq!(live.trace, ["len"]);
        live.length = 3;
        assert_eq!(run(0, &[], &mut live), Ok(word(19)));
        assert_eq!(live.trace, ["len", "len", "read"]);
        live.wrong = true;
        assert!(matches!(
            run(0, &[], &mut live),
            Err(ExecutionError::HostResultShape(_))
        ));
        live.fail = true;
        assert!(
            matches!(run(0,&[],&mut live),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
        );
        for i in 1..=2 {
            live.trace.clear();
            live.stored.clear();
            live.fail = false;
            assert_eq!(run(i, &[word(17)], &mut live), Ok(Value::Unit));
            live.fail = true;
            assert!(
                matches!(run(i,&[word(17)],&mut live),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
            );
            assert_eq!(live.trace, ["push", "push"]);
            assert_eq!(live.stored, [word(17), word(17)]);
        }
    }
    #[test]
    #[ignore = "requires pinned indexed vector LLBC"]
    fn checked_word_indices() {
        let input = std::fs::read(std::env::var_os("LLBC_VECTOR_INDEX").unwrap()).unwrap();
        let manifest=br#"{"roots":["lookup","at","shared"],"exports":[{"name":"lookup","function":0},{"name":"at","function":1},{"name":"shared","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(
            unit.0.iter().map(Entry::action).collect::<Vec<_>>(),
            [Action::ReadArgument, Action::ReadArgument, Action::Read(0)]
        );
        for entry in &unit.0[..2] {
            let u = entry.core();
            let run = |i: u64, live: &mut Live| {
                u.execute_with_host(
                    FunctionId(0),
                    &[word(i)],
                    128,
                    &mut u.record_storage(),
                    live,
                )
            };
            let mut live = Live {
                length: 2,
                fail: false,
                wrong: false,
                trace: vec![],
                stored: vec![],
            };
            assert_eq!(
                run(2, &mut live),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(live.trace, ["len"]);
            live.length = 3;
            assert_eq!(run(2, &mut live), Ok(word(19)));
            assert_eq!(live.trace, ["len", "len", "read"]);
            live.fail = true;
            assert!(
                matches!(run(2,&mut live),Err(ExecutionError::HostFailure {error,..}) if error.message=="token")
            );
            live.fail = false;
            live.trace.clear();
            let max = u64::from(u32::MAX);
            live.length = max;
            assert_eq!(
                run(max, &mut live),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(live.trace, ["len"]);
            live.length = max + 1;
            if u.profile() == core_ir::PointerWidth::Bits64 {
                assert_eq!(run(max, &mut live), Ok(word(19)));
                assert_eq!(live.trace, ["len", "len", "read"]);
            } else {
                assert!(matches!(
                    run(max, &mut live),
                    Err(ExecutionError::HostResultOutOfRange(
                        core_ir::HostCapabilityId(0)
                    ))
                ));
                assert_eq!(live.trace, ["len", "len"]);
            }
        }
    }
    #[test]
    #[ignore = "requires pinned word removal LLBC"]
    fn word_removal_and_move() {
        let input = std::fs::read(std::env::var_os("LLBC_WORD_REMOVAL").unwrap()).unwrap();
        let manifest=br#"{"roots":["transfer","take","shift","second"],"exports":[{"name":"transfer","function":0},{"name":"take","function":1},{"name":"shift","function":2},{"name":"second","function":3}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(
            unit.0.iter().map(Entry::action).collect::<Vec<_>>(),
            [
                Action::ReturnOwned,
                Action::Remove(0),
                Action::Remove(0),
                Action::Remove(1)
            ]
        );
        struct Receiver {
            items: Vec<u64>,
            trace: Vec<&'static str>,
            fail: bool,
        }
        impl Host for Receiver {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                match cap.name.as_str() {
                    "word_vec_length" => {
                        self.trace.push("length");
                        assert!(args.is_empty());
                        Ok(size(self.items.len() as u64))
                    }
                    "word_vec_remove" => {
                        self.trace.push("splice");
                        let [
                            Value::UInt {
                                ty: UInt::Usize,
                                value,
                            },
                        ] = args
                        else {
                            panic!("expected one usize")
                        };
                        let removed = self.items.remove(*value as usize);
                        if self.fail {
                            Err(HostFailure {
                                message: "stopped".into(),
                            })
                        } else {
                            Ok(word(removed))
                        }
                    }
                    _ => panic!("unauthorized capability"),
                }
            }
        }
        let run = |i: usize, host: &mut Receiver| {
            let u = unit.0[i].core();
            u.execute_with_host(FunctionId(0), &[], 128, &mut u.record_storage(), host)
        };
        let mut host = Receiver {
            items: vec![9, 8, 7],
            trace: vec![],
            fail: false,
        };
        assert_eq!(run(0, &mut host), Ok(Value::Unit));
        assert!(host.trace.is_empty());
        assert_eq!(run(3, &mut host), Ok(word(8)));
        assert_eq!(host.items, [9, 7]);
        assert_eq!(host.trace, ["length", "splice"]);
        host.trace.clear();
        host.fail = true;
        assert!(
            matches!(run(2,&mut host),Err(ExecutionError::HostFailure{error,..}) if error.message=="stopped")
        );
        assert_eq!(host.items, [7]);
        assert_eq!(host.trace, ["length", "splice"]);
        host.trace.clear();
        host.fail = false;
        assert_eq!(
            run(3, &mut host),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert_eq!(host.trace, ["length"]);
        assert_eq!(run(1, &mut host), Ok(word(7)));
        assert!(host.items.is_empty());
    }

    #[test]
    #[ignore = "requires the mixed scalar vector extraction"]
    fn boolean_elements_and_word_indices() {
        let input = std::fs::read(std::env::var_os("LLBC_BOOL_VECTORS").unwrap()).unwrap();
        let names = ["bit", "put", "choose", "pack", "shift", "moved", "word"];
        let exports = names
            .iter()
            .enumerate()
            .map(|(i, n)| serde_json::json!({"name":n,"function":i}))
            .collect::<Vec<_>>();
        let manifest = serde_json::to_vec(
            &serde_json::json!({"roots":names,"exports":exports,"boundary":"checked_rust_scalars"}),
        )
        .unwrap();
        let unit = compile(&input, &manifest).unwrap().unwrap();
        assert!(unit.0[..6].iter().all(|e| e.element() == Element::Bool));
        assert_eq!(unit.0[6].element(), Element::U32);
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        #[derive(Default)]
        struct Bits {
            items: Vec<Value>,
            calls: usize,
        }
        impl Host for Bits {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                self.calls += 1;
                match (cap.name.as_str(), args) {
                    ("word_vec_length", []) => Ok(size(self.items.len() as u64)),
                    ("word_vec_push", [v @ Value::Bool(_)]) => {
                        self.items.push(v.clone());
                        Ok(Value::Unit)
                    }
                    (
                        "word_vec_element",
                        [
                            Value::UInt {
                                ty: UInt::Usize,
                                value,
                            },
                        ],
                    ) => Ok(self.items[*value as usize].clone()),
                    (
                        "word_vec_remove",
                        [
                            Value::UInt {
                                ty: UInt::Usize,
                                value,
                            },
                        ],
                    ) => Ok(self.items.remove(*value as usize)),
                    _ => panic!("unexpected observation"),
                }
            }
        }
        let mut bits = Bits::default();
        let run = |i: usize, args: &[Value], bits: &mut Bits| {
            let u = unit.0[i].core();
            u.execute_with_host(FunctionId(0), args, 128, &mut u.record_storage(), bits)
        };
        assert!(run(1, &[word(0)], &mut bits).is_err());
        assert!(run(2, &[Value::Bool(true)], &mut bits).is_err());
        assert_eq!(bits.calls, 0);
        assert_eq!(run(1, &[Value::Bool(false)], &mut bits), Ok(Value::Unit));
        assert_eq!(run(3, &[Value::Bool(true)], &mut bits), Ok(Value::Unit));
        assert_eq!(run(0, &[], &mut bits), Ok(Value::Bool(false)));
        assert_eq!(run(2, &[word(1)], &mut bits), Ok(Value::Bool(true)));
        assert_eq!(
            run(2, &[word(u32::MAX.into())], &mut bits),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert_eq!(run(4, &[], &mut bits), Ok(Value::Bool(false)));
        assert_eq!(bits.items, [Value::Bool(true)]);
        assert_eq!(bits.calls, 9);
        assert_eq!(run(5, &[], &mut bits), Ok(Value::Unit));
        assert_eq!(bits.calls, 9);
        bits.items[0] = word(0);
        assert!(run(0, &[], &mut bits).is_err());
        assert_eq!(run(6, &[], &mut bits), Ok(word(0)));
    }
    #[test]
    #[ignore = "requires the signed and floating vector extraction"]
    fn numeric_elements_keep_word_indices() {
        let input = std::fs::read(std::env::var_os("LLBC_NUMERIC_VECTORS").unwrap()).unwrap();
        let mut names = vec![];
        for prefix in ["signed", "real"] {
            for op in ["read", "first", "put", "take", "pack", "pass"] {
                names.push(format!("{prefix}_{op}"));
            }
        }
        let exports = names
            .iter()
            .enumerate()
            .map(|(i, n)| serde_json::json!({"name":n,"function":i}))
            .collect::<Vec<_>>();
        let manifest = serde_json::to_vec(
            &serde_json::json!({"roots":names,"exports":exports,"boundary":"checked_rust_scalars"}),
        )
        .unwrap();
        let unit = compile(&input, &manifest).unwrap().unwrap();
        assert_eq!(unit.0.len(), 12);
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        #[derive(Default)]
        struct Store {
            items: Vec<Value>,
            calls: Vec<String>,
        }
        impl Host for Store {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                self.calls.push(cap.name.clone());
                match (cap.name.as_str(), args) {
                    ("word_vec_length", []) => Ok(size(self.items.len() as u64)),
                    ("word_vec_push", [x]) => {
                        self.items.push(x.clone());
                        Ok(Value::Unit)
                    }
                    ("word_vec_remove", [index]) => {
                        assert_eq!(index, &size(0));
                        Ok(self.items.remove(0))
                    }
                    (
                        "word_vec_element",
                        [
                            Value::UInt {
                                ty: UInt::Usize,
                                value,
                            },
                        ],
                    ) => Ok(self.items[*value as usize].clone()),
                    _ => panic!("wrong numeric vector contract"),
                }
            }
        }
        for (offset, expected, x, wrong) in [
            (0, Element::I32, Value::I32(i32::MIN), Value::F64(0)),
            (
                6,
                Element::F64,
                Value::F64((-0.0f64).to_bits()),
                Value::I32(0),
            ),
            (
                6,
                Element::F64,
                Value::F64(f64::NAN.to_bits()),
                Value::I32(0),
            ),
        ] {
            let run = |i: usize, args: &[Value], s: &mut Store| {
                let entry = &unit.0[offset + i];
                assert_eq!(entry.element(), expected);
                let u = entry.core();
                u.execute_with_host(FunctionId(0), args, 128, &mut u.record_storage(), s)
            };
            let mut s = Store::default();
            assert!(run(0, std::slice::from_ref(&x), &mut s).is_err());
            assert!(run(2, std::slice::from_ref(&wrong), &mut s).is_err());
            assert!(s.calls.is_empty());
            assert_eq!(
                run(0, &[word(u32::MAX.into())], &mut s),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(s.calls, ["word_vec_length"]);
            assert_eq!(
                run(2, std::slice::from_ref(&x), &mut s).unwrap(),
                Value::Unit
            );
            assert_eq!(run(0, &[word(0)], &mut s).unwrap(), x);
            assert_eq!(run(1, &[], &mut s).unwrap(), x);
            assert_eq!(run(3, &[], &mut s).unwrap(), x);
            assert!(s.items.is_empty());
            assert_eq!(
                run(4, std::slice::from_ref(&x), &mut s).unwrap(),
                Value::Unit
            );
            s.calls.clear();
            assert_eq!(run(5, &[], &mut s).unwrap(), Value::Unit);
            assert!(s.calls.is_empty());
            assert_eq!(s.items, [x]);
            s.items = vec![wrong];
            assert!(run(0, &[word(0)], &mut s).is_err());
            assert_eq!(s.calls, ["word_vec_length", "word_vec_element"]);
        }
    }
    #[test]
    #[ignore = "requires the pinned ordered-push extraction"]
    fn ordered_pushes() {
        use core_ir::word_vectors::PushSeries;
        let input = std::fs::read(std::env::var_os("LLBC_ORDERED_PUSHES").unwrap()).unwrap();
        let manifest=br#"{"roots":["append","reorder","repeat","four"],"exports":[{"name":"append","function":0},{"name":"reorder","function":1},{"name":"repeat","function":2},{"name":"four","function":3}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        for (arity, order) in [
            (0, vec![]),
            (1, vec![0]),
            (2, vec![0, 0]),
            (2, vec![0, 2]),
            (usize::MAX, vec![0, 1]),
        ] {
            assert!(PushSeries::new(arity, order).is_none());
        }
        struct Pushes {
            seen: Vec<Value>,
            fail_at: usize,
        }
        impl Host for Pushes {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                assert_eq!(cap.name, "word_vec_push");
                assert_eq!(args.len(), 1);
                self.seen.push(args[0].clone());
                if self.seen.len() == self.fail_at {
                    Err(HostFailure {
                        message: "committed".into(),
                    })
                } else {
                    Ok(Value::Unit)
                }
            }
        }
        let [x, y, z] = [0, 37, u64::from(u32::MAX)].map(word);
        let flag = Value::Bool(true);
        let cases = [
            (vec![x.clone(), y.clone()], vec![0, 1]),
            (vec![x.clone(), y.clone()], vec![1, 0, 1]),
            (vec![flag], vec![0, 0]),
            (vec![x, y, z], vec![1, 2, 0, 2]),
        ];
        assert_eq!(roots.0.len(), cases.len());
        for (root, (params, order)) in roots.0.iter().zip(cases) {
            let unit = root.core();
            let expected = order
                .iter()
                .map(|&i: &usize| params[i].clone())
                .collect::<Vec<_>>();
            assert_eq!(
                root.action(),
                Action::PushSeries(PushSeries::new(params.len(), order).unwrap())
            );
            for fail_at in 0..=expected.len() {
                let mut host = Pushes {
                    seen: vec![],
                    fail_at,
                };
                let result = unit.execute_with_host(
                    FunctionId(0),
                    &params,
                    100,
                    &mut unit.record_storage(),
                    &mut host,
                );
                if fail_at == 0 {
                    assert_eq!(result, Ok(Value::Unit));
                    assert_eq!(host.seen, expected);
                } else {
                    assert!(
                        matches!(result,Err(ExecutionError::HostFailure{error,..}) if error.message=="committed")
                    );
                    assert_eq!(host.seen, expected[..fail_at]);
                }
            }
        }
    }
    #[test]
    #[ignore = "requires pinned push then remove extraction"]
    fn push_remove() {
        use core_ir::word_vectors::PushSeries;
        let input = std::fs::read(std::env::var_os("LLBC_PUSH_REMOVE").unwrap()).unwrap();
        let manifest=br#"{"roots":["update","multiple","flag","number","real"],"exports":[{"name":"update","function":0},{"name":"multiple","function":1},{"name":"flag","function":2},{"name":"number","function":3},{"name":"real","function":4}],"boundary":"checked_rust_scalars"}"#;
        let roots = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(roots.emit().unwrap(), roots.emit().unwrap());
        assert!(PushSeries::then_remove(1, vec![], 0).is_none());
        assert!(PushSeries::then_remove(1, vec![0], u32::MAX).is_none());
        assert!(PushSeries::then_remove(2, vec![1, 1], 0).is_none());
        struct Receiver {
            storage: Vec<Value>,
            trace: Vec<String>,
            stop: usize,
            shrink: bool,
        }
        impl Host for Receiver {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                self.trace.push(cap.name.clone());
                let value = match (cap.name.as_str(), args) {
                    ("word_vec_push", [x]) => {
                        self.storage.push(x.clone());
                        Value::Unit
                    }
                    ("word_vec_length", []) => size(if self.shrink {
                        0
                    } else {
                        self.storage.len() as u64
                    }),
                    (
                        "word_vec_remove",
                        [
                            Value::UInt {
                                ty: UInt::Usize,
                                value,
                            },
                        ],
                    ) => self.storage.remove(*value as usize),
                    _ => panic!("unexpected host operation"),
                };
                if self.stop == self.trace.len() {
                    Err(HostFailure {
                        message: "committed".into(),
                    })
                } else {
                    Ok(value)
                }
            }
        }
        let cases = [
            (vec![word(1)], vec![0], 0),
            (vec![word(2), word(3)], vec![1, 0, 1], 2),
            (vec![Value::Bool(true)], vec![0], 1),
            (vec![Value::I32(i32::MIN)], vec![0], 0),
            (vec![Value::F64((-0.0f64).to_bits())], vec![0], 0),
        ];
        assert_eq!(roots.0.len(), cases.len());
        for (entry, (params, order, index)) in roots.0.iter().zip(cases) {
            let unit = entry.core();
            let prefix = order
                .iter()
                .map(|&i: &usize| params[i].clone())
                .collect::<Vec<_>>();
            assert_eq!(
                entry.action(),
                Action::PushSeries(PushSeries::then_remove(params.len(), order, index).unwrap())
            );
            let mut trace = vec!["word_vec_push"; prefix.len()];
            trace.extend(["word_vec_length", "word_vec_remove"]);
            for stop in 0..=trace.len() + 1 {
                let shrink = stop > trace.len();
                let mut host = Receiver {
                    storage: vec![params[0].clone()],
                    trace: vec![],
                    stop,
                    shrink,
                };
                let result = unit.execute_with_host(
                    FunctionId(0),
                    &params,
                    100,
                    &mut unit.record_storage(),
                    &mut host,
                );
                let n = if stop == 0 {
                    trace.len()
                } else if shrink {
                    trace.len() - 1
                } else {
                    stop
                };
                assert_eq!(host.trace, trace[..n]);
                let mut expected = vec![params[0].clone()];
                expected.extend_from_slice(&prefix[..n.min(prefix.len())]);
                let removed = (n == trace.len()).then(|| expected.remove(index as usize));
                assert_eq!(host.storage, expected);
                if shrink {
                    assert_eq!(result, Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
                } else if stop == 0 {
                    assert_eq!(result, Ok(removed.unwrap()));
                } else {
                    assert!(
                        matches!(result,Err(ExecutionError::HostFailure{error,..}) if error.message=="committed")
                    );
                }
            }
        }
    }
    #[test]
    #[ignore = "requires exact numeric paired LLBC"]
    fn numeric_pairs() {
        let input = std::fs::read(std::env::var_os("LLBC_NUMERIC_PAIRS").unwrap()).unwrap();
        let manifest=br#"{"roots":["isum","idiff","iprod","fsum","fdiff","fprod"],"exports":[{"name":"isum","function":0},{"name":"idiff","function":1},{"name":"iprod","function":2},{"name":"fsum","function":3},{"name":"fdiff","function":4},{"name":"fprod","function":5}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.0.len(), 6);
        struct Script {
            replies: [Value; 4],
            seen: Vec<Option<Value>>,
            stop: usize,
        }
        impl Host for Script {
            fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
                let i = self.seen.len();
                match (cap.name.as_str(), args) {
                    ("word_vec_length", [])
                    | (
                        "word_vec_element",
                        [
                            Value::UInt {
                                ty: UInt::Usize, ..
                            },
                        ],
                    ) => {}
                    _ => panic!("unexpected numeric observation"),
                }
                self.seen.push(args.first().cloned());
                if self.stop == i + 1 {
                    return Err(HostFailure {
                        message: "numeric".into(),
                    });
                }
                Ok(self.replies[i].clone())
            }
        }
        let double = |v: f64| Value::F64(v.to_bits());
        for (i, entry) in unit.0.iter().enumerate() {
            let u = entry.core();
            let (args, left, right) = match i % 3 {
                0 => (vec![], 0, 1),
                1 => (vec![word(0), word(2)], 2, 0),
                _ => (vec![word(1)], 1, 1),
            };
            let trace = [None, Some(size(left)), None, Some(size(right))];
            let check = |a, b, l, r, stop, n| {
                let mut script = Script {
                    replies: [size(l), a, size(r), b],
                    seen: vec![],
                    stop,
                };
                let result = u.execute_with_host(
                    FunctionId(0),
                    &args,
                    100,
                    &mut u.record_storage(),
                    &mut script,
                );
                assert_eq!(script.seen, trace[..n]);
                result
            };
            let v = |n: i32| {
                if i < 3 {
                    Value::I32(n)
                } else {
                    double(n.into())
                }
            };
            assert_eq!(check(v(-7), v(3), 3, 3, 0, 4), Ok(v([-4, -10, -21][i % 3])));
            for stop in 1..=4 {
                assert!(
                    matches!(check(v(1),v(2),3,3,stop,stop),Err(ExecutionError::HostFailure{error,..}) if error.message=="numeric")
                );
            }
            for (l, r, n) in [(left, 3, 1), (3, right, 3)] {
                assert_eq!(
                    check(v(1), v(2), l, r, 0, n),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
            }
            assert!(check(word(1), v(3), 3, 3, 0, 2).is_err());
            if i < 3 {
                let (a, b) = [(i32::MAX, 1), (i32::MIN, 1), (i32::MIN, -1)][i];
                assert_eq!(
                    check(v(a), v(b), 3, 3, 0, 4),
                    Err(ExecutionError::Trap(Trap::Overflow))
                );
            } else {
                let b = [-0.0, 0.0, 1.0][i - 3];
                assert_eq!(check(double(-0.0), double(b), 3, 3, 0, 4), Ok(double(-0.0)));
            }
        }
    }

    struct PairHistory {
        replies: [u64; 4],
        seen: Vec<Option<Value>>,
        stop: usize,
    }
    impl Host for PairHistory {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            let value = self.replies[self.seen.len()];
            let answer = match (cap.name.as_str(), args) {
                ("word_vec_length", []) => size(value),
                (
                    "word_vec_element",
                    [
                        Value::UInt {
                            ty: UInt::Usize, ..
                        },
                    ],
                ) => word(value),
                _ => panic!("unexpected observation"),
            };
            self.seen.push(args.first().cloned());
            if self.stop == self.seen.len() {
                Err(HostFailure {
                    message: "point".into(),
                })
            } else {
                Ok(answer)
            }
        }
    }
    #[test]
    #[ignore = "requires extracted paired u32 indices"]
    fn paired_arguments() {
        use core_ir::{
            Arithmetic::{Add, Div, Mul, Sub},
            word_vectors::{
                IndexedPair,
                ReadIndex::{Argument as Arg, Literal as Lit},
            },
        };
        let input = std::fs::read(std::env::var_os("LLBC_PAIRED_ARGUMENTS").unwrap()).unwrap();
        let manifest=br#"{"roots":["first","second","both","two"],"exports":[{"name":"first","function":0},{"name":"second","function":1},{"name":"both","function":2},{"name":"two","function":3}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        for (arity, indices, op) in [
            (0, [Arg(0), Lit(0)], Add),
            (2, [Arg(0), Arg(0)], Add),
            (1, [Arg(0), Arg(1)], Add),
            (1, [Arg(0), Lit(u32::MAX)], Add),
            (1, [Arg(0), Lit(0)], Div),
        ] {
            assert!(IndexedPair::new(arity, indices, op).is_none());
        }
        for (i, indices, op, left, right, result) in [
            (0, [Arg(0), Lit(1)], Add, 2, 1, 11),
            (1, [Lit(1), Arg(0)], Sub, 1, 2, 3),
            (2, [Arg(0), Arg(0)], Mul, 2, 2, 28),
            (3, [Arg(1), Arg(0)], Sub, 0, 2, 3),
        ] {
            let entry = &unit.0[i];
            let u = entry.core();
            let args = if i == 3 {
                vec![word(2), word(0)]
            } else {
                vec![word(2)]
            };
            let expected = IndexedPair::new(args.len(), indices, op).unwrap();
            assert_eq!(entry.action(), Action::IndexedPair(expected));
            let trace = [None, Some(size(left)), None, Some(size(right))];
            let run = |replies, stop, count| {
                let mut host = PairHistory {
                    replies,
                    seen: vec![],
                    stop,
                };
                let r = u.execute_with_host(
                    FunctionId(0),
                    &args,
                    100,
                    &mut u.record_storage(),
                    &mut host,
                );
                assert_eq!(host.seen, trace[..count]);
                r
            };
            let ok = [3, 7, 3, 4];
            assert_eq!(run(ok, 0, 4), Ok(word(result)));
            for stop in 1..=4 {
                assert!(
                    matches!(run(ok,stop,stop),Err(ExecutionError::HostFailure{error,..}) if error.message=="point")
                );
            }
            for (reply, count) in [([left, 7, 3, 4], 1), ([3, 7, right, 4], 3)] {
                assert_eq!(
                    run(reply, 0, count),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
            }
        }
    }

    #[test]
    #[ignore = "requires pinned paired vector reads"]
    fn paired_reads() {
        use core_ir::Arithmetic;
        let input = std::fs::read(std::env::var_os("LLBC_PAIRED_READS").unwrap()).unwrap();
        let manifest=br#"{"roots":["sum","twice","difference","product","square"],"exports":[{"name":"sum","function":0},{"name":"twice","function":1},{"name":"difference","function":2},{"name":"product","function":3},{"name":"square","function":4}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        let max = u64::from(u32::MAX);
        for (i, left, right, op) in [
            (0, 0, 1, Arithmetic::Add),
            (1, 1, 1, Arithmetic::Add),
            (2, 2, 0, Arithmetic::Sub),
            (3, 0, 1, Arithmetic::Mul),
            (4, 1, 1, Arithmetic::Mul),
        ] {
            let entry = &unit.0[i];
            assert_eq!(entry.action(), Action::ReadPair { left, right, op });
            let u = entry.core();
            let trace = [
                None,
                Some(size(left.into())),
                None,
                Some(size(right.into())),
            ];
            let test = |replies, stop, n| {
                let mut host = PairHistory {
                    replies,
                    seen: vec![],
                    stop,
                };
                let result = u.execute_with_host(
                    FunctionId(0),
                    &[],
                    100,
                    &mut u.record_storage(),
                    &mut host,
                );
                assert_eq!(host.seen, trace[..n]);
                result
            };
            let success = [3, 7, 2, 4];
            let (value, x, y, trap) = match op {
                Arithmetic::Add => (11, max, 1, Trap::Overflow),
                Arithmetic::Sub => (3, 0, 1, Trap::Underflow),
                Arithmetic::Mul => {
                    assert_eq!(test([3, 65535, 2, 65537], 0, 4), Ok(word(max)));
                    assert_eq!(
                        test([3, 65536, 2, 65536], 0, 4),
                        Err(ExecutionError::Trap(Trap::Overflow))
                    );
                    (28, max, max, Trap::Overflow)
                }
                _ => panic!("unexpected paired operation"),
            };
            assert_eq!(test(success, 0, 4), Ok(word(value)));
            for stop in 1..=4 {
                assert!(
                    matches!(test(success,stop,stop),Err(ExecutionError::HostFailure{error,..}) if error.message=="point")
                );
            }
            for (args, n) in [([left.into(), 7, 3, 1], 1), ([3, 7, right.into(), 4], 3)] {
                assert_eq!(
                    test(args, 0, n),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
            }
            assert_eq!(test([3, x, 3, y], 0, 4), Err(ExecutionError::Trap(trap)));
        }
    }
    #[test]
    #[ignore = "requires pinned checked offset inputs"]
    fn checked_vector_offsets() {
        use core_ir::word_vectors::Offset;
        let input = std::fs::read(std::env::var_os("LLBC_VECTOR_OFFSETS").unwrap()).unwrap();
        let manifest=br#"{"roots":["after","before","far","flag"],"exports":[{"name":"after","function":0},{"name":"before","function":1},{"name":"far","function":2},{"name":"flag","function":3}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        let m = u64::from(u32::MAX);
        for (i, offset, x, failing, index) in [
            (0, Offset::Add(1), 1, m, 2),
            (1, Offset::Sub(2), 4, 1, 2),
            (2, Offset::Add(u32::MAX - 1), 1, 2, m),
            (3, Offset::Add(2), 0, m - 1, 2),
        ] {
            let entry = &unit.0[i];
            assert_eq!(entry.action(), Action::ReadOffset(offset));
            let u = entry.core();
            let run = |arg, live: &mut Live| {
                u.execute_with_host(
                    FunctionId(0),
                    &[word(arg)],
                    100,
                    &mut u.record_storage(),
                    live,
                )
            };
            let mut live = Live {
                length: index,
                fail: false,
                wrong: false,
                trace: vec![],
                stored: vec![],
            };
            assert_eq!(
                run(failing, &mut live),
                Err(ExecutionError::Trap(match offset {
                    Offset::Sub(_) => Trap::Underflow,
                    Offset::Add(_) => Trap::Overflow,
                }))
            );
            assert!(live.trace.is_empty());
            assert_eq!(
                run(x, &mut live),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(live.trace, ["len"]);
            live.length += 1;
            live.trace.clear();
            if index == m && u.profile() == core_ir::PointerWidth::Bits32 {
                assert_eq!(
                    run(x, &mut live),
                    Err(ExecutionError::HostResultOutOfRange(
                        core_ir::HostCapabilityId(0)
                    ))
                );
                assert_eq!(live.trace, ["len"]);
            } else {
                // Live returns a bool when configured with wrong=true.
                live.wrong = i == 3;
                assert_eq!(
                    run(x, &mut live),
                    Ok(if i == 3 { Value::Bool(true) } else { word(19) })
                );
                assert_eq!(live.trace, ["len", "read"]);
            }
        }
    }
}
