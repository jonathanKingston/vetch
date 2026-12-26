//! Resolve the actual allocation and append declarations before the source
//! evaluator can interpret a String borrow as a local content update.
use super::*;

fn foreign(d: &l::Declaration, name: &str) -> bool {
    !d.item_meta.is_local
        && !d.item_meta.is_extern
        && d.item_meta.attr_info.public
        && d.item_meta.opacity == "Foreign"
        && d.item_meta.lang_item.is_none()
        && d.body == "Opaque"
        && matches!(d.item_meta.name.as_slice(),[a,b,_,m]
            if a.ident()==Some("alloc") && b.ident()==Some("string") && m.ident()==Some(name))
}

pub(super) fn inherent(d: &l::Declaration, string: &Value, unit: Option<&Value>) -> Result<()> {
    let path = json!({"Impl":{"Ty":{"params":binders(0),"skip_binder":string,"kind":"InherentImplBlock"}}});
    let (name, tag, sig) = match unit {
        None => ("new", json!("string_new"), nominals::signature(&[], string)),
        Some(unit) => (
            "clear",
            Value::Null,
            nominals::signature(&[&loan(string, free(0), "Mut")], unit),
        ),
    };
    if !foreign(d, name)
        || d.item_meta.diagnostic_item != tag
        || !matches!(&d.item_meta.name[2],l::PathPart::Other(p) if p==&path)
        || d.src != json!({"InherentImpl":{"self_ty":string}})
        || json!(d.generics) != binders(usize::from(unit.is_some()))
        || d.signature != sig
    {
        return Err(CALL.into());
    }
    Ok(())
}

pub(super) fn add_assign(
    source: &l::Source,
    d: &l::Declaration,
    string: &Value,
    view: &Value,
    unit: &Value,
) -> Result<()> {
    let implementation = &d.src["TraitImpl"];
    let id = index(&implementation["trait_ref"]["id"])?;
    let imp = index(&implementation["impl_ref"]["id"])?;
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|t| t.def_id == id);
    let decl = traits.next().ok_or(CALL)?;
    let bound = json!({"Var":{"Bound":[0,0]}});
    let method = json!({"TraitMethod":[id,0]});
    let methods = decl.details.get("methods").ok_or(CALL)?;
    let lhs = json!({"Untagged":{"TypeVar":{"Free":0}}});
    let rhs = json!({"Untagged":{"TypeVar":{"Free":1}}});
    let mut trait_params = binders(0);
    trait_params["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"},
                                  {"index":1,"name":"Rhs","variance":"Unknown"}]);
    let mut method_params = binders(1);
    method_params["outlives"] =
        json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":lhs},{"Var":{"Bound":[1,0]}}]}]);
    if traits.next().is_some()
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.lang_item.as_deref() != Some("AddAssign")
        || decl.item_meta.name.iter().map(l::PathPart::ident).ne([
            "core",
            "ops",
            "arith",
            "AddAssign",
        ]
        .map(Some))
        || decl.details.get("src") != Some(&json!("Normal"))
        || decl.details.get("is_unsafe") != Some(&json!(false))
        || decl.details.get("is_auto") != Some(&json!(false))
        || decl.details.get("generics") != Some(&trait_params)
        || methods[0]["params"] != method_params
        || methods[0]["skip_binder"].get("default") != Some(&Value::Null)
        || methods.as_array().is_none_or(|m| m.len() != 1)
        || methods[0]["kind"] != method
        || methods[0]["skip_binder"]["name"] != "add_assign"
        || methods[0]["skip_binder"]["signature"]
            != nominals::signature(&[&loan(&lhs, bound.clone(), "Mut"), &rhs], unit)
    {
        return Err(CALL.into());
    }
    let mut implementations = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|t| t["def_id"] == imp);
    let linked = implementations.next().ok_or(CALL)?;
    let mut params = binders(1);
    params["regions"][0]["late_bound"] = json!(false);
    params["regions"][0]["variance"] = json!("Unknown");
    let mut scope = binders(2);
    scope["regions"][0] = params["regions"][0].clone();
    let reference = |r| json!({"id":id,"generics":{"regions":[],"types":[string,loan(view,r,"Shared")],"const_generics":[],"trait_refs":[]}});
    let path = json!({"Impl":{"Trait":{"impl_id":imp,"is_negative":false,
        "impl_trait":{"Untagged":{"params":params,"skip_binder":reference(bound.clone()),"kind":"TraitImplBlock"}}}}});
    let trait_ref = reference(free(0));
    if implementations.next().is_some()
        || !foreign(d, "add_assign")
        || !d.item_meta.diagnostic_item.is_null()
        || !matches!(&d.item_meta.name[2],l::PathPart::Other(p) if p==&path)
        || linked["item_meta"]["name"] != json!([{"Ident":["alloc",0]},{"Ident":["string",0]},path])
        || linked["item_meta"]["is_local"] != false
        || linked["item_meta"]["is_extern"] != false
        || linked["src"] != "Normal"
        || linked["is_negative"] != false
        || linked["is_unsafe"] != false
        || linked["generics"] != params
        || linked["impl_trait"] != trait_ref
        || linked["methods"]
            != json!([{"params":binders(1),"skip_binder":{"id":d.def_id,"generics":args(json!([free(0),bound]))},"kind":method}])
        || d.src
            != json!({"TraitImpl":{"impl_ref":{"id":imp,"generics":args(json!([free(0)]))},"trait_ref":trait_ref,"item_id":0,"reuses_default":false}})
        || json!(d.generics) != scope
        || d.signature
            != nominals::signature(
                &[
                    &loan(string, free(1), "Mut"),
                    &loan(view, free(0), "Shared"),
                ],
                unit,
            )
    {
        return Err(CALL.into());
    }
    Ok(())
}
