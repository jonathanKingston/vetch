//! Closed, value-only calls borrowing immutable string or byte views.
//! No source reference is materialized in Core or returned from these callees.
use super::{RecordContext, Result, l, promoted_str, wire_views};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Callee {
    views: Vec<usize>,
    bytes: bool,
    regions: usize,
}

#[allow(dead_code)] // Called only by shared-unit discovery.
pub(crate) fn identify(source: &l::Source) -> BTreeMap<l::Id, Result<Callee>> {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter_map(|decl| describe(decl).map(|checked| (decl.def_id, checked)))
        .collect()
}

pub(crate) fn describe(decl: &l::Declaration) -> Option<Result<Callee>> {
    let signature: l::Signature = serde_json::from_value(decl.signature.clone()).ok()?;
    if !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.src != "Normal"
        || !signature
            .inputs
            .iter()
            .any(|ty| promoted_str::shared_ref(ty.get()))
        || signature
            .inputs
            .iter()
            .any(|ty| matches!(ty.get(), l::Type::Ref(..)) && !promoted_str::shared_ref(ty.get()))
    {
        return None;
    }
    Some(check(decl, &signature, false))
}

/// Reuse the same exact lifetime and call-site checks for immutable byte
/// inputs. Scope this separately to unhosted scalar callers.
pub(crate) fn describe_bytes(decl: &l::Declaration) -> Option<Result<Callee>> {
    let sig: l::Signature = serde_json::from_value(decl.signature.clone()).ok()?;
    if !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.src != "Normal"
        || !sig
            .inputs
            .iter()
            .any(|ty| super::byte_slices::slice(ty.get()))
        || sig
            .inputs
            .iter()
            .any(|ty| matches!(ty.get(), l::Type::Ref(..)) && !super::byte_slices::slice(ty.get()))
    {
        return None;
    }
    Some(super::byte_slices::source_regions(decl).and_then(|()| check(decl, &sig, true)))
}

fn check(decl: &l::Declaration, signature: &l::Signature, bytes: bool) -> Result<Callee> {
    const REFUSAL: &str = "closed text callee requires exact readonly regions and an owned result";
    if matches!(signature.output.get(), l::Type::Ref(..))
        || decl.signature["is_unsafe"] != false
        || decl.signature["abi"] != "Rust"
        || signature.is_variadic
        || decl
            .signature
            .as_object()
            .is_none_or(|fields| fields.len() != 5)
        || decl.generics.len() != 6
        || ![
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|field| decl.generics.get(*field).is_some_and(Vec::is_empty))
    {
        return Err(REFUSAL.into());
    }
    let regions = decl.generics.get("regions").ok_or(REFUSAL)?;
    let mut used = BTreeSet::new();
    let mut views = Vec::new();
    for (index, ty) in signature.inputs.iter().enumerate() {
        let l::Type::Ref(region, _, _) = ty.get() else {
            continue;
        };
        let id = region
            .pointer("/Var/Free")
            .and_then(Value::as_u64)
            .ok_or(REFUSAL)?;
        if *region != json!({"Var":{"Free":id}}) || id >= regions.len() as u64 {
            return Err(REFUSAL.into());
        }
        used.insert(id);
        views.push(index);
    }
    for (index, region) in regions.iter().enumerate() {
        if !used.contains(&(index as u64))
            || *region
                != json!({"index":index,"name":region["name"],"variance":"Covariant",
                "mutability":"Unknown","late_bound":true})
            || !(region["name"].is_null() || region["name"].is_string())
        {
            return Err(REFUSAL.into());
        }
    }
    Ok(Callee {
        views,
        bytes,
        regions: regions.len(),
    })
}

pub(super) fn call(
    call: &l::CallStatement,
    records: &RecordContext<'_>,
    elidable_cleanup: bool,
    bound: Option<u64>,
) -> Result<Option<l::Id>> {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    let Some(checked) = records.text_callees.get(&id) else {
        return Ok(None);
    };
    let callee = checked.as_ref().map_err(String::clone)?;
    let bound = bound.unwrap_or(u64::MAX);
    if call.call.safety != "Inherit"
        || reference.generics.len() != 4
        || !["types", "const_generics", "trait_refs"]
            .iter()
            .all(|field| reference.generics.get(*field).is_some_and(Vec::is_empty))
        || reference.generics.get("regions").is_none_or(|regions| {
            regions.len() != callee.regions
                || regions
                    .iter()
                    .any(|region| !wire_views::body_region(region, bound))
        })
    {
        return Err("closed text call requires exact readonly body regions".into());
    }
    let accepts = if callee.bytes {
        super::byte_slices::slice
    } else {
        promoted_str::shared_ref
    };
    for &index in &callee.views {
        let Some(l::Operand::Move(place) | l::Operand::Copy(place, _)) = call.call.args.get(index)
        else {
            return Err("closed text call requires a local string view".into());
        };
        if !matches!(place.kind, l::PlaceKind::Local(_))
            || !accepts(place.ty.get())
            || !matches!(place.ty.get(), l::Type::Ref(region, ..) if wire_views::body_region(region, bound))
        {
            return Err("closed text call requires a local string view".into());
        }
    }
    if !elidable_cleanup {
        super::cleanup_free_call(call)?;
    }
    Ok(Some(id))
}
