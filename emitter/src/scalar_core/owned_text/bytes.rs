//! Closed native declaration checks for str::to_owned and String::as_bytes.
use super::*;

fn foreign(d: &l::Declaration) -> bool {
    !d.item_meta.is_local
        && !d.item_meta.is_extern
        && d.item_meta.lang_item.is_none()
        && d.item_meta.diagnostic_item.is_null()
        && d.item_meta.attr_info.public
        && d.item_meta.opacity == "Foreign"
        && d.body == "Opaque"
}

fn shared(t: &Value) -> Value {
    tag(json!({"Ref":[{"Var":{"Free":0}},t,"Shared"]}))
}

pub(super) fn check_view(d: &l::Declaration, string: &Value) -> Result<()> {
    let empty = parameters(json!([]));
    let scope = parameters(json!([{"index":0,"name":null,"variance":"Invariant",
        "mutability":"Unknown","late_bound":true}]));
    let implementation =
        json!({"Impl":{"Ty":{"params":empty,"skip_binder":string,"kind":"InherentImplBlock"}}});
    let byte = tag(json!({"Scalar":{"Integer":{"Unsigned":"U8"}}}));
    let slice = tag(json!({"Slice":[byte,null]}));
    if !foreign(d)
        || !matches!(&d.item_meta.name[2], l::PathPart::Other(value) if value == &implementation)
        || d.src != json!({"InherentImpl":{"self_ty":string}})
        || serde_json::to_value(&d.generics).ok() != Some(scope)
        || d.signature != signature(shared(string), shared(&slice))
    {
        return Err("String::as_bytes declaration mismatch".into());
    }
    Ok(())
}

pub(crate) fn check_to_owned(
    source: &l::Source,
    d: &l::Declaration,
    view: &Value,
    string: &Value,
) -> Result<()> {
    const BAD: &str = "str::to_owned requires the canonical ToOwned implementation";
    let scope = parameters(json!([{"index":0,"name":null,"variance":"Covariant",
        "mutability":"Unknown","late_bound":true}]));
    let empty = parameters(json!([]));
    let id = d
        .src
        .pointer("/TraitImpl/trait_ref/id")
        .and_then(Value::as_u64)
        .ok_or(BAD)?;
    let impl_id = d
        .src
        .pointer("/TraitImpl/impl_ref/id")
        .and_then(Value::as_u64)
        .ok_or(BAD)?;
    let trait_ref = json!({"id":id, "generics":arguments(json!([]),json!([view,string]))});
    let implementation = json!({"Impl":{"Trait":{"impl_id":impl_id,"is_negative":false,
        "impl_trait":tag(json!({"params":empty,"skip_binder":trait_ref,"kind":"TraitImplBlock"}))}}});
    let method = json!({"TraitMethod":[id,0]});
    if !foreign(d)
        || !matches!(&d.item_meta.name[2], l::PathPart::Other(v) if v == &implementation)
        || serde_json::to_value(&d.generics).ok() != Some(scope.clone())
        || d.signature != signature(shared(view), string.clone())
        || d.src
            != json!({"TraitImpl":{"impl_ref":{"id":impl_id,"generics":arguments(json!([]),json!([]))},
            "trait_ref":trait_ref,"item_id":0,"reuses_default":false}})
    {
        return Err(BAD.into());
    }
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|t| t.def_id as u64 == id);
    let decl = traits.next().ok_or(BAD)?;
    let mut trait_params = empty.clone();
    trait_params["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"},
                                   {"index":1,"name":"Self_Owned","variance":"Invariant"}]);
    let self_ty = tag(json!({"TypeVar":{"Free":0}}));
    let mut method_params = scope.clone();
    method_params["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":self_ty},{"Var":{"Bound":[1,0]}}]}]);
    let receiver = tag(json!({"Ref":[{"Var":{"Bound":[0,0]}},self_ty,"Shared"]}));
    let methods = decl.details.get("methods").ok_or(BAD)?;
    if traits.next().is_some()
        || !named(&decl.item_meta, &["alloc", "borrow", "ToOwned"])
        || decl.item_meta.diagnostic_item != "ToOwned"
        || decl.details.get("src") != Some(&json!("Normal"))
        || decl.details.get("is_unsafe") != Some(&json!(false))
        || decl.details.get("is_auto") != Some(&json!(false))
        || decl.details.get("generics") != Some(&trait_params)
        || methods[0]["skip_binder"].get("default") != Some(&Value::Null)
        || methods[0]["skip_binder"]["item_meta"]["diagnostic_item"] != "to_owned_method"
        || methods.as_array().is_none_or(|m| m.len() != 2)
        || methods[0]["params"] != method_params
        || methods[0]["kind"] != method
        || methods[0]["skip_binder"]["name"] != "to_owned"
        || methods[0]["skip_binder"]["signature"]
            != signature(receiver, tag(json!({"TypeVar":{"Free":1}})))
    {
        return Err(BAD.into());
    }
    let mut implementations = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|entry| entry["def_id"].as_u64() == Some(impl_id));
    let imp = implementations.next().ok_or(BAD)?;
    let binding =
        json!({"id":d.def_id,"generics":arguments(json!([{"Var":{"Bound":[0,0]}}]),json!([]))});
    let bindings = &imp["methods"];
    if implementations.next().is_some()
        || imp["item_meta"]["is_local"] != false
        || imp["item_meta"]["is_extern"] != false
        || imp["item_meta"]["name"]
            != json!([{"Ident":["alloc",0]},{"Ident":["str",0]},implementation])
        || imp["src"] != "Normal"
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || imp["impl_trait"] != trait_ref
        || imp["generics"] != empty
        || bindings.as_array().is_none_or(|m| m.len() != 2)
        || bindings[0] != json!({"params":scope,"skip_binder":binding,"kind":method})
    {
        return Err(BAD.into());
    }
    Ok(())
}
