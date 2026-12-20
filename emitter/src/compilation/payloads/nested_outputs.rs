//! Charon supplies the erased nominal labels and function signatures.
//! Only the functional declarations supply calls and constructor bodies.
use super::*;
use crate::aeneas_core;

const BAD: &str = "nested payload disagrees with Rust signature or nominal layout";

pub(super) fn restore_labels(
    ctx: &Context<'_>,
    ids: &BTreeMap<c::RecordId, c::RecordId>,
    records: &mut [c::RecordLayout],
) -> Result<()> {
    if ctx.records.len() != records.len()
        || ctx.sums.len() != ids.len()
        || ctx.nominal.len() != ids.len()
        || !ctx.enums.layouts.is_empty()
        || !ctx.tuples.is_empty()
    {
        return Err(BAD.into());
    }
    for (&original, &functional) in ids {
        if ctx.sums.get(&original) != Some(&Sum::Tagged) {
            return Err(BAD.into());
        }
        let rust = &ctx.records[original.0];
        let slots = records.get(functional.0).ok_or(BAD)?;
        if rust.fields.len() != slots.fields.len() {
            return Err(BAD.into());
        }
        for (i, variant) in rust.fields.iter().enumerate() {
            let Type::Option(c::OptionPayload::Record(row)) = variant.ty else {
                return Err(BAD.into());
            };
            let id = functional.0 + 1 + i;
            let slot = &records[functional.0].fields[i];
            let mut layout = ctx.records.get(row.0).ok_or(BAD)?.clone();
            if variant.name != slot.name {
                return Err(BAD.into());
            }
            let payload = records.get_mut(id).ok_or(BAD)?;
            if layout.fields.len() != payload.fields.len() {
                return Err(BAD.into());
            }
            for (field, actual) in layout.fields.iter_mut().zip(&payload.fields) {
                if let Type::Record(ref mut id) = field.ty {
                    *id = *ids.get(id).ok_or(BAD)?;
                }
                if field.ty != actual.ty {
                    return Err(BAD.into());
                }
            }
            *payload = layout;
        }
    }
    Ok(())
}

pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<Unit> {
    let mut manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err(BAD.into());
    };
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars) || export.function != 0 {
        return Err(BAD.into());
    }
    backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    let ns = root.split_once('.').ok_or(BAD)?.0.to_owned();
    let aeneas_core::nested_outputs::Output {
        source,
        names,
        sums,
        mut program,
    } = aeneas_core::nested_outputs::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let plain = result_roots(&names)?;
    manifest.roots = vec![plain.first().ok_or(BAD)?.clone()];
    let mut ctx = prepare(&source, &manifest, false)?;
    let [Work::Source(entry)] = ctx.queue.as_slice() else {
        return Err(BAD.into());
    };
    let entry = *entry;
    let data = &source.translated;
    let mut results = vec![];
    for (i, (name, function)) in names.iter().zip(&program.functions).enumerate() {
        let mut matching = data.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.item_meta.name.len() == 2
                && aeneas_core::qualified_rust_declaration(&ns, &source, d.def_id).as_ref()
                    == Some(name)
        });
        let decl = matching.next().ok_or(BAD)?;
        if matching.next().is_some()
            || (i == 0 && decl.def_id != entry)
            || local_name(&source, &decl.item_meta)? != plain[i]
            || !decl.generics.values().all(Vec::is_empty)
        {
            return Err(BAD.into());
        }
        let (params, result) = ctx.signature(decl)?;
        if params
            .into_iter()
            .ne(function.parameters.iter().copied().map(Ty::Owned))
        {
            return Err(BAD.into());
        }
        let (Ty::Owned(Type::Record(actual)), Type::Record(want)) = (result, function.result)
        else {
            return Err(BAD.into());
        };
        results.push((actual, want));
    }
    let mut ids = BTreeMap::new();
    for (&id, &record) in &ctx.nominal {
        let d = data
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(BAD)?;
        let qualified = aeneas_core::qualified_rust_path(&ns, &data.crate_name, &d.item_meta.name)
            .ok_or(BAD)?;
        ids.insert(record, *sums.get(&qualified).ok_or(BAD)?);
    }
    if ids.values().copied().collect::<BTreeSet<_>>().len() != sums.len()
        || ids.len() != sums.len()
        || results.iter().any(|(k, v)| ids.get(k) != Some(v))
    {
        return Err(BAD.into());
    }
    restore_labels(&ctx, &ids, &mut program.records)?;
    let core = c::CompilationUnit::validate_with_hosts(
        program.functions,
        vec![c::Export {
            name: export.name.clone(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        program.records,
        vec![],
        vec![],
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit {
        core,
        sums: ids.into_values().map(|id| (id, Sum::Tagged)).collect(),
    };
    unit.check_boundary(false)?;
    Ok(unit)
}
