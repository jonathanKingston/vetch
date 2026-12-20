use super::{FLOW, Scope, id, l, lifetime, live, retirement, statements, u32_type};
use crate::scalar_core::{RecordContext, Result, fieldless_enums, optional_drops, wire_drop};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const PRODUCT: &str = "dispatch prefix requires an exact closed product nominal";
pub(super) const EVENT: &str = "dispatch prefix requires the pure single-field event constructor";
pub(super) const CONVERSION: &str =
    "dispatch prefix requires the exact pure u32 TryFrom conversion";
pub(super) const RESULT: &str = "dispatch prefix requires the standard Result with a Unit error";

pub(super) fn arguments(types: &[&Value]) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}

pub(crate) fn binders(receiver: bool) -> Value {
    let regions = if receiver {
        json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}])
    } else {
        json!([])
    };
    json!({"regions":regions,"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}

pub(crate) fn signature(inputs: &[&Value], output: &Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
}

pub(crate) fn closed_local(declaration: &l::Declaration) -> bool {
    declaration.item_meta.is_local
        && !declaration.item_meta.is_extern
        && declaration.item_meta.opacity == "Transparent"
        && declaration.item_meta.lang_item.is_none()
        && declaration.item_meta.diagnostic_item.is_null()
}

fn nominal(id: l::Id, types: &[&Value], builtin: Option<&str>) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":arguments(types),"builtin":builtin}}})
}

fn decode_adt(ty: &Value, diagnostic: &str) -> Result<l::Adt> {
    serde_json::from_value(ty["Untagged"]["Adt"].clone()).map_err(|_| diagnostic.into())
}

fn unique<T>(mut items: impl Iterator<Item = T>, reason: &str) -> Result<T> {
    let selected = items.next().ok_or(reason)?;
    if items.next().is_some() {
        return Err(reason.into());
    }
    Ok(selected)
}

pub(crate) fn function(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    unique(
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == id),
        "dispatch prefix requires unique function identities",
    )
}

fn type_declaration(source: &l::Source, id: l::Id) -> Result<&l::TypeDeclaration> {
    unique(
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == id),
        "dispatch prefix requires unique type identities",
    )
}

fn path(path: &[l::PathPart], expected: &[&str]) -> bool {
    path.len() == expected.len()
        && path
            .iter()
            .zip(expected)
            .all(|(part, &name)| part.ident() == Some(name))
}

pub(crate) fn plain_fields(source: &l::Source, id: l::Id) -> Result<&[Value]> {
    product(source, &nominal(id, &[], None)).map(|(_, fields)| fields)
}

pub(crate) fn product<'a>(
    source: &'a l::Source,
    ty: &Value,
) -> Result<(&'a l::TypeDeclaration, &'a [Value])> {
    let adt = decode_adt(ty, PRODUCT)?;
    let decl = type_declaration(source, adt.id)?;
    if *ty != nominal(adt.id, &[], None)
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.src != "Normal"
        || decl.ptr_metadata != "None"
        || serde_json::to_value(&decl.generics).ok() != Some(binders(false))
        || decl.kind.as_object().is_none_or(|kind| kind.len() != 1)
    {
        return Err(PRODUCT.into());
    }
    Ok((
        decl,
        decl.kind["Struct"]
            .as_array()
            .map(Vec::as_slice)
            .ok_or(PRODUCT)?,
    ))
}

pub(crate) fn unit(source: &l::Source, ty: &Value) -> Result<()> {
    let adt = decode_adt(ty, FLOW)?;
    let decl = type_declaration(source, adt.id)?;
    if *ty != nominal(adt.id, &[], Some("Tuple"))
        || decl.src != json!({"Builtin":"Tuple"})
        || decl.kind != "Opaque"
        || serde_json::to_value(&decl.generics).ok() != Some(binders(false))
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
    {
        return Err(FLOW.into());
    }
    Ok(())
}

pub(super) fn event_constructor(
    source: &l::Source,
    constructor: l::Id,
    result: &Value,
    copy: &Value,
) -> Result<l::Id> {
    let (decl, fields) = product(source, result)?;
    let u32 = u32_type();
    let [field] = fields else {
        return Err(EVENT.into());
    };
    if field["ty"] != u32 {
        return Err(EVENT.into());
    }
    let adt = decode_adt(result, EVENT)?;
    let records = RecordContext {
        option_drops: optional_drops::Intrinsics::identify(
            source,
            l::option_schema::identify(source)?,
        )?,
        ..RecordContext::default()
    };
    wire_drop::Releases::require_trivial_element(source, &records, &adt)
        .map_err(|reason| format!("{EVENT}: {reason}"))?;
    let method = function(source, constructor)?;
    if !closed_local(method)
        || method.src != json!({"InherentImpl":{"self_ty":result}})
        || serde_json::to_value(&method.generics).ok() != Some(binders(false))
        || method.signature != signature(&[&u32], result)
        || !matches!(method.item_meta.name.as_slice(), [.., l::PathPart::Other(owner), member]
            if *owner == json!({"Impl":{"Ty":{"params":binders(false),"skip_binder":result,
                "kind":"InherentImplBlock"}}}) && member.ident().is_some())
    {
        return Err(EVENT.into());
    }
    let scope = Scope::parse(method, 1)?;
    let [entry, prepared, read, write, exit @ ..] = scope.steps else {
        return Err(EVENT.into());
    };
    let temp = live(prepared)?;
    if temp < 2
        || scope.locals.len() != 3
        || scope.region_count != 0
        || scope.ty(0)? != result
        || scope.ty(1)? != &u32
        || scope.ty(temp)? != &u32
        || !lifetime(entry, "StorageLive", 0)
        || read["kind"]
            != json!({"Assign":[scope.place(temp)?,{"Use":[scope.copy(1,copy)?,"Yes"]}]})
        || write["kind"]
            != json!({"Assign":[scope.place(0)?,scope.aggregate(result,None,&[json!({"Move":scope.place(temp)?})])]})
        || !retirement(exit, &[temp, 1], "Return")
    {
        return Err(EVENT.into());
    }
    Ok(decl.def_id)
}

fn standard_result(
    source: &l::Source,
    result: &Value,
    action: &Value,
    error: &Value,
) -> Result<l::Adt> {
    let adt = decode_adt(result, RESULT)?;
    let decl = type_declaration(source, adt.id)?;
    let mut generic = binders(false);
    generic["types"] = json!([
        {"index":0,"name":"T","variance":"Covariant"},
        {"index":1,"name":"E","variance":"Covariant"}
    ]);
    if *result != nominal(adt.id, &[action, error], None)
        || serde_json::to_value(&decl.generics).ok() != Some(generic)
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || !path(&decl.item_meta.name, &["core", "result", "Result"])
        || decl.src != "Normal"
        || decl.kind.as_object().is_none_or(|kind| kind.len() != 1)
    {
        return Err(RESULT.into());
    }
    let [ok, err] = decl.kind["Enum"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(RESULT)?
    else {
        return Err(RESULT.into());
    };
    for (tag, name, variant) in [(0, "Ok", ok), (1, "Err", err)] {
        let Some([field]) = variant["fields"].as_array().map(Vec::as_slice) else {
            return Err(RESULT.into());
        };
        if id(&variant["id"]) != Some(tag)
            || variant["name"] != name
            || variant["discriminant"] != json!({"Signed":["Isize",tag.to_string()]})
            || field["is_positional"] != true
            || field["ty"] != json!({"Untagged":{"TypeVar":{"Free":tag}}})
        {
            return Err(RESULT.into());
        }
    }
    Ok(adt)
}

fn trait_method(
    source: &l::Source,
    method: &l::Declaration,
    result: &l::Adt,
    action: &Value,
    error: &Value,
) -> Result<()> {
    let u32 = u32_type();
    let metadata = &method.src["TraitImpl"];
    let implementation = id(&metadata["impl_ref"]["id"]).ok_or(CONVERSION)?;
    let trait_id = id(&metadata["trait_ref"]["id"]).ok_or(CONVERSION)?;
    let reference = json!({"id":trait_id,"generics":arguments(&[action,&u32,error])});
    if !closed_local(method)
        || method.item_meta.name.last().and_then(l::PathPart::ident) != Some("try_from")
        || method.src
            != json!({"TraitImpl":{"impl_ref":{"id":implementation,"generics":arguments(&[])},
            "trait_ref":reference,"item_id":0,"reuses_default":false}})
        || serde_json::to_value(&method.generics).ok() != Some(binders(false))
    {
        return Err(CONVERSION.into());
    }
    let declared = unique(
        source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == trait_id),
        CONVERSION,
    )?;
    if declared.item_meta.is_local
        || declared.item_meta.is_extern
        || !path(&declared.item_meta.name, &["core", "convert", "TryFrom"])
        || declared.details["src"] != "Normal"
        || declared.details["is_unsafe"] != false
        || declared.details["is_auto"] != false
    {
        return Err(CONVERSION.into());
    }
    let [slot] = declared.details["methods"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(CONVERSION)?
    else {
        return Err(CONVERSION.into());
    };
    let variable = |index| json!({"Untagged":{"TypeVar":{"Free":index}}});
    if slot["kind"] != json!({"TraitMethod":[trait_id,0]})
        || slot["skip_binder"]["name"] != "try_from"
        || slot["skip_binder"]["item_meta"]["diagnostic_item"] != "try_from_fn"
        || slot["skip_binder"]["signature"]
            != signature(
                &[&variable(1)],
                &nominal(result.id, &[&variable(0), &variable(2)], None),
            )
    {
        return Err(CONVERSION.into());
    }
    let entry = unique(
        source
            .translated
            .trait_impls
            .as_deref()
            .ok_or(CONVERSION)?
            .iter()
            .filter(|entry| id(&entry["def_id"]) == Some(implementation)),
        CONVERSION,
    )?;
    if entry["impl_trait"] != reference
        || entry["src"] != "Normal"
        || entry["item_meta"]["is_local"] != true
        || entry["item_meta"]["is_extern"] != false
        || entry["generics"] != binders(false)
        || entry["is_unsafe"] != false
        || entry["is_negative"] != false
        || entry["implied_trait_refs"] != json!([])
        || entry["methods"]
            != json!([{"params":binders(false),
            "skip_binder":{"id":method.def_id,"generics":arguments(&[])},
            "kind":{"TraitMethod":[trait_id,0]}}])
    {
        return Err(CONVERSION.into());
    }
    Ok(())
}

pub(super) fn conversion(
    source: &l::Source,
    callee: l::Id,
    unit: &Value,
    result: &Value,
    action: &Value,
    copy: &Value,
) -> Result<(l::Id, BTreeMap<l::Id, u32>)> {
    let result_adt = standard_result(source, result, action, unit)?;
    let action_adt = decode_adt(action, CONVERSION)?;
    let enum_table = fieldless_enums::Enums::identify(source);
    let variants = enum_table
        .checked_variants(&action_adt)?
        .ok_or(CONVERSION)?;
    let method = function(source, callee)?;
    trait_method(source, method, &result_adt, action, unit)?;
    if *action != nominal(action_adt.id, &[], None)
        || method.signature != signature(&[&u32_type()], result)
        || !l::enum_conversion::identity_converter(method, &result_adt, &action_adt, variants)?
    {
        return Err(CONVERSION.into());
    }
    let scope = Scope::parse(method, 1)?;
    let [initial, dispatch, tail @ ..] = scope.steps else {
        return Err(CONVERSION.into());
    };
    let switch = &dispatch["kind"]["Switch"];
    if scope.region_count != 0
        || scope.ty(0)? != result
        || scope.ty(1)? != &u32_type()
        || !lifetime(initial, "StorageLive", 0)
        || switch["data"]["scrutinee"] != json!({"Value":scope.copy(1,copy)?})
    {
        return Err(CONVERSION.into());
    }
    let blocks = switch["branches"].as_array().ok_or(CONVERSION)?;
    let default = id(&switch["data"]["fallback"]).ok_or(CONVERSION)?;
    let mut temps = BTreeSet::new();
    let mut shared_tail = false;
    for (index, block) in blocks.iter().enumerate() {
        let steps = statements(block).map_err(|_| CONVERSION)?;
        let body = if steps.is_empty() {
            if shared_tail {
                return Err(CONVERSION.into());
            }
            shared_tail = true;
            tail
        } else {
            steps
        };
        let [begin, payload, returned, exit @ ..] = body else {
            return Err(CONVERSION.into());
        };
        let temp = live(begin)?;
        let tag = usize::from(index == default);
        let payload_type = if index == default { unit } else { action };
        if temp < 2
            || !temps.insert(temp)
            || scope.ty(temp)? != payload_type
            || payload["kind"]["Assign"][0] != scope.place(temp)?
            || returned["kind"]
                != json!({"Assign":[scope.place(0)?,
                scope.aggregate(result, Some(tag), &[json!({"Move":scope.place(temp)?})])]})
            || !retirement(exit, &[temp, 1], "Return")
        {
            return Err(CONVERSION.into());
        }
    }
    if (!shared_tail && !tail.is_empty()) || scope.locals.len() != 2 + temps.len() {
        return Err(CONVERSION.into());
    }
    Ok((action_adt.id, variants.clone()))
}
