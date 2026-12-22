//! Metadata-only recognition of Charon's generated Destruct implementation.
//! This grants no permission to execute a Drop or its cleanup body.
use crate::llbc as l;
type Result<T> = std::result::Result<T, String>;
use serde_json::{Value, json};
fn args(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}
fn params(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
fn bound(value: &mut Value) {
    if let Some(index) = value
        .get("TypeVar")
        .and_then(|v| v.get("Free"))
        .and_then(Value::as_u64)
    {
        *value = json!({"TypeVar":{"Bound":[0,index]}});
    } else {
        match value {
            Value::Object(o) => o.values_mut().for_each(bound),
            Value::Array(a) => a.iter_mut().for_each(bound),
            _ => {}
        }
    }
}
pub(crate) fn check(source: &l::Source, entry: &Value) -> Result<l::Id> {
    check_inner(source, entry, None)
}

/// Only the boxed-array vector constructor can authorize this builtin
/// owner. Its caller has already verified the exact alloc::boxed::Box type.
pub(crate) fn check_box(source: &l::Source, entry: &Value, owner: l::Id) -> Result<l::Id> {
    check_inner(source, entry, Some(owner))
}

fn check_inner(source: &l::Source, entry: &Value, boxed: Option<l::Id>) -> Result<l::Id> {
    let refusal = || "invalid generated Destruct metadata join".to_string();
    let id = entry["def_id"].as_u64().ok_or_else(refusal)?;
    let trait_id = entry["impl_trait"]["id"].as_u64().ok_or_else(refusal)?;
    let traits: Vec<_> = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|t| t.def_id as u64 == trait_id)
        .collect();
    let [trait_decl] = traits.as_slice() else {
        return Err(refusal());
    };
    if trait_decl.item_meta.is_local
        || trait_decl.item_meta.is_extern
        || trait_decl.item_meta.lang_item.as_deref() != Some("Destruct")
        || trait_decl
            .item_meta
            .name
            .iter()
            .map(l::PathPart::ident)
            .collect::<Vec<_>>()
            != [Some("core"), Some("marker"), Some("Destruct")]
        || trait_decl.details.get("src") != Some(&json!("Normal"))
        || trait_decl.details.get("is_unsafe") != Some(&json!(false))
        || trait_decl.details.get("is_auto") != Some(&json!(false))
        || entry["src"] != "Builtin"
        || entry["is_negative"] != false
        || entry["is_unsafe"] != false
        || !["implied_trait_refs", "consts", "types"]
            .iter()
            .all(|k| entry[*k] == json!([]))
    {
        return Err(refusal());
    }
    let trait_methods = trait_decl
        .details
        .get("methods")
        .and_then(Value::as_array)
        .ok_or_else(refusal)?;
    let [trait_method] = trait_methods.as_slice() else {
        return Err(refusal());
    };
    let mut expected_trait_generics =
        params(json!([{"index":0,"name":"Self","variance":"Unknown"}]));
    if trait_decl.details.get("generics") != Some(&expected_trait_generics)
        || trait_method["kind"] != json!({"TraitMethod":[trait_id,0]})
        || trait_method["skip_binder"]["name"] != "drop_glue"
        || trait_method["skip_binder"]["default"] != Value::Null
        || !["consts", "types", "implied_clauses"]
            .iter()
            .all(|k| trait_decl.details.get(*k) == Some(&json!([])))
    {
        return Err(refusal());
    }
    expected_trait_generics["types"] = json!([]);
    expected_trait_generics["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
    expected_trait_generics["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":{"Untagged":{"TypeVar":{"Free":0}}}},{"Var":{"Bound":[1,0]}}]}]);
    if trait_method["params"] != expected_trait_generics {
        return Err(refusal());
    }
    let types = entry["generics"]["types"].as_array().ok_or_else(refusal)?;
    if entry["generics"] != params(json!(types)) {
        return Err(refusal());
    }
    // Standard containers require their exact source declaration and formal
    // parameter. Local generic trait implementations remain outside this join.
    let self_args = entry["impl_trait"]["generics"]["types"]
        .as_array()
        .ok_or_else(refusal)?;
    let [self_ty] = self_args.as_slice() else {
        return Err(refusal());
    };
    if entry["impl_trait"]["generics"] != args(json!([]), json!([self_ty])) {
        return Err(refusal());
    }
    let self_type: l::Untagged<l::Type> =
        serde_json::from_value(self_ty.clone()).map_err(|_| refusal())?;
    let l::Type::Adt(adt) = self_type.get() else {
        return Err(refusal());
    };
    if adt.builtin.as_deref() != boxed.map(|_| "Box") || boxed.is_some_and(|id| id != adt.id) {
        return Err(refusal());
    }
    let self_declarations: Vec<_> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|t| t.def_id == adt.id)
        .collect();
    let [self_decl] = self_declarations.as_slice() else {
        return Err(refusal());
    };
    let source_name: Vec<l::PathPart> =
        serde_json::from_value(entry["item_meta"]["name"].clone()).map_err(|_| refusal())?;
    if self_decl.item_meta.is_local
        != entry["item_meta"]["is_local"]
            .as_bool()
            .ok_or_else(refusal)?
        || entry["item_meta"]["is_extern"] != false
        || source_name.len() != self_decl.item_meta.name.len() + 1
    {
        return Err(refusal());
    }
    for (actual, expected) in source_name.iter().zip(&self_decl.item_meta.name) {
        match (actual, expected) {
            (l::PathPart::Other(a), l::PathPart::Other(b)) if a == b => {}
            _ if actual.ident().is_some() && actual.ident() == expected.ident() => {}
            _ => return Err(refusal()),
        }
    }
    let is_option = super::option_schema::is_option_decl(self_decl);
    let is_result = super::result_schema::is_result(self_decl);
    let parameter_names: &[&str] = if is_result {
        &["T", "E"]
    } else if is_option {
        &["T"]
    } else if types.is_empty() {
        &[]
    } else {
        &["T", "A"]
    };
    if types.len() != parameter_names.len()
        || types
            .iter()
            .zip(parameter_names)
            .enumerate()
            .any(|(index, (ty, name))| {
                ty != &json!({"index":index,"name":name,"variance":"Covariant"})
            })
    {
        return Err(refusal());
    }
    if boxed.is_some() {
        if types.len() != 2
            || *self_ty
                != json!({"Untagged":{"Adt":{"id":adt.id,"builtin":"Box",
            "generics":args(json!([]),json!([{"Untagged":{"TypeVar":{"Free":0}}}]))}}})
        {
            return Err(refusal());
        }
    } else if is_option {
        if types.len() != 1
            || super::option_schema::payload(self_decl, adt)?
                .is_none_or(|t| !matches!(t.get(), l::Type::TypeVar(v) if v == &json!({"Free":0})))
        {
            return Err(refusal());
        }
    } else if is_result {
        let [ok, err] = super::result_schema::payloads(self_decl, adt)?.ok_or_else(refusal)?;
        if !matches!(ok.get(), l::Type::TypeVar(v) if v == &json!({"Free":0}))
            || !matches!(err.get(), l::Type::TypeVar(v) if v == &json!({"Free":1}))
        {
            return Err(refusal());
        }
    } else if !types.is_empty() {
        let vectors = crate::scalar_core::vectors::Intrinsics::type_metadata(source)?;
        if types.len() != 2
            || vectors
                .element(self_type.get())?
                .is_none_or(|e| !matches!(e.get(), l::Type::TypeVar(v) if v == &json!({"Free":0})))
        {
            return Err(refusal());
        }
    } else if adt.generics.values().any(|v| !v.is_empty()) {
        return Err(refusal());
    }
    let methods = entry["methods"].as_array().ok_or_else(refusal)?;
    let [method] = methods.as_slice() else {
        return Err(refusal());
    };
    let region = json!({"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true});
    let mut method_params = params(json!([]));
    method_params["regions"] = json!([region]);
    let generic_types: Vec<_> = (0..types.len())
        .map(|i| json!({"Untagged":{"TypeVar":{"Free":i}}}))
        .collect();
    if method["params"] != method_params
        || method["kind"] != json!({"TraitMethod":[trait_id,0]})
        || method["skip_binder"]["generics"]
            != args(json!([{"Var":{"Bound":[0,0]}}]), json!(generic_types))
    {
        return Err(refusal());
    }
    let function_id = method["skip_binder"]["id"].as_u64().ok_or_else(refusal)?;
    let functions: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| f.def_id as u64 == function_id)
        .collect();
    let [function] = functions.as_slice() else {
        return Err(refusal());
    };
    let mut expected_name = entry["item_meta"]["name"].clone();
    expected_name
        .as_array_mut()
        .ok_or_else(refusal)?
        .push(json!({"Builtin":["DropGlue",0]}));
    // PathPart's typed decoder discards disambiguators; compare the semantic
    // source join separately and require the final builtin tag.
    let name: Vec<l::PathPart> = serde_json::from_value(expected_name).map_err(|_| refusal())?;
    if function.item_meta.is_local
        != entry["item_meta"]["is_local"]
            .as_bool()
            .ok_or_else(refusal)?
        || function.item_meta.is_extern
        || ((is_option || is_result || boxed.is_some()) && function.body != "Opaque")
        || function.item_meta.name.len() != name.len()
        || !function
            .item_meta
            .name
            .last()
            .is_some_and(l::PathPart::drop_glue)
    {
        return Err(refusal());
    }
    for (actual, expected) in function
        .item_meta
        .name
        .iter()
        .zip(&name)
        .take(name.len() - 1)
    {
        match (actual, expected) {
            (l::PathPart::Other(a), l::PathPart::Other(b)) if a == b => {}
            _ if actual.ident().is_some() && actual.ident() == expected.ident() => {}
            _ => return Err(refusal()),
        }
    }
    let mut expected_generics = entry["generics"].clone();
    expected_generics["regions"] = json!([region]);
    expected_generics["outlives"] = json!((0..types.len()).map(|i|json!({"regions":[],"outlives":[],"skip_binder":[{"Lub":{"Untagged":{"TypeVar":{"Free":i}}}},{"Var":{"Free":0}}]})).collect::<Vec<_>>());
    if serde_json::to_value(&function.generics).ok() != Some(expected_generics)
        || function.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":args(json!([]),json!(generic_types))},"trait_ref":entry["impl_trait"],"item_id":0,"reuses_default":false}})
    {
        return Err(refusal());
    }
    let unit = &function.signature["output"];
    let output: l::Untagged<l::Type> =
        serde_json::from_value(unit.clone()).map_err(|_| refusal())?;
    if !matches!(output.get(), l::Type::Adt(a) if a.builtin.as_deref()==Some("Tuple") && a.generics.len()==4 && a.generics.values().all(Vec::is_empty))
        || function.signature
            != json!({"is_unsafe":true,"abi":"Rust","is_variadic":false,"inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}},self_ty,"Mut"]}}],"output":unit})
    {
        return Err(refusal());
    }
    let l::Type::Adt(unit_type) = output.get() else {
        return Err(refusal());
    };
    let units: Vec<_> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|t| t.def_id == unit_type.id)
        .collect();
    let [unit_decl] = units.as_slice() else {
        return Err(refusal());
    };
    if unit_decl.item_meta.is_local
        || unit_decl.item_meta.is_extern
        || unit_decl.src != json!({"Builtin":"Tuple"})
        || unit_decl.kind != "Opaque"
        || unit_decl.generics.values().any(|v| !v.is_empty())
    {
        return Err(refusal());
    }
    if trait_method["skip_binder"]["signature"]
        != json!({"is_unsafe":true,"abi":"Rust","is_variadic":false,"inputs":[{"Untagged":{"Ref":[{"Var":{"Bound":[0,0]}},{"Untagged":{"TypeVar":{"Free":0}}},"Mut"]}}],"output":unit})
    {
        return Err(refusal());
    }
    let mut bound_trait = entry["impl_trait"].clone();
    bound(&mut bound_trait);
    let name = entry["item_meta"]["name"].as_array().ok_or_else(refusal)?;
    let Some(implementation) = name.last() else {
        return Err(refusal());
    };
    if *implementation
        != json!({"Impl":{"Trait":{"impl_id":id,"impl_trait":{"Untagged":{"params":entry["generics"],"skip_binder":bound_trait,"kind":"TraitImplBlock"}},"is_negative":false}}})
    {
        return Err(refusal());
    }
    // Body and Drop cleanup are deliberately not lowered or erased here.
    Ok(function.def_id)
}

/// Identity of the nonreturning standard panic on a second unwind.
pub(crate) fn panic_in_cleanup(source: &l::Source) -> Result<Option<l::Id>> {
    let signature = json!({
        "is_unsafe":false, "abi":"Rust", "is_variadic":false,
        "inputs":[], "output":{"Untagged":"Never"}
    });
    let mut candidates = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|declaration| {
            !declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && declaration.item_meta.lang_item.as_deref() == Some("PanicInCleanup")
                && matches!(declaration.item_meta.name.as_slice(), [root, module, name]
                if root.ident() == Some("core") && module.ident() == Some("panicking")
                    && name.ident() == Some("panic_in_cleanup"))
                && declaration.src == "Normal"
                && declaration.body == "Opaque"
                && declaration.generics.values().all(Vec::is_empty)
                && declaration.signature == signature
        });
    let id = candidates.next().map(|declaration| declaration.def_id);
    if candidates.next().is_some() {
        return Err("ambiguous panic-in-cleanup declaration".into());
    }
    Ok(id)
}
