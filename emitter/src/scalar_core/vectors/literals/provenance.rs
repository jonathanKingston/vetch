//! Check the standard allocation and scalar Clone declarations independently
//! of the selected function's operand and storage flow.
use super::*;
use crate::scalar_core::{ranges::evidence, vectors::parameters};

fn foreign<'a>(
    source: &'a l::Source,
    id: usize,
    path: &str,
    diagnostic: Option<&str>,
) -> Result<(&'a l::Declaration, Value)> {
    let t = &source.translated;
    let d = t.fun_decls.get(id).and_then(Option::as_ref).ok_or(BAD)?;
    let path = evidence::foreign(&d.item_meta, path, None, diagnostic).ok_or(BAD)?;
    evidence::indexed(t, json!({"Fun":id}), &path).ok_or(BAD)?;
    if d.def_id != id || d.body != "Opaque" {
        return Err(BAD.into());
    }
    Ok((d, path))
}

fn standard_type(source: &l::Source, lang: &str, path: &str, src: Value) -> Result<usize> {
    let t = &source.translated;
    let mut declarations = t.type_decls.iter().enumerate().filter_map(|(i, d)| {
        d.as_ref()
            .filter(|d| d.item_meta.lang_item.as_deref() == Some(lang))
            .map(|d| (i, d))
    });
    let (id, d) = declarations.next().ok_or(BAD)?;
    let path = evidence::foreign(&d.item_meta, path, Some(lang), None).ok_or(BAD)?;
    evidence::indexed(t, json!({"Type":id}), &path).ok_or(BAD)?;
    if declarations.next().is_some()
        || d.def_id != id
        || d.src != src
        || d.kind != "Opaque"
        || json!(d.generics) != parameters("Covariant")
    {
        return Err(BAD.into());
    }
    Ok(id)
}

pub(super) struct Allocation {
    pub boxed: usize,
    pub uninit: usize,
    pub drop: usize,
}

fn inherent(d: &l::Declaration, path: &Value, free: &Value, bound: Value) -> bool {
    d.src == json!({"InherentImpl":{"self_ty":free}})
        && path[2]
            == json!({"Impl":{"Ty":{"params":parameters("Unknown"),"skip_binder":bound,"kind":"InherentImplBlock"}}})
}

pub(super) fn list(
    source: &l::Source,
    vector: usize,
    new: usize,
    into: usize,
) -> Result<Allocation> {
    let boxed = standard_type(
        source,
        "OwnedBox",
        "alloc::boxed::Box",
        json!({"Builtin":"Box"}),
    )?;
    let uninit = standard_type(
        source,
        "MaybeUninit",
        "core::mem::maybe_uninit::MaybeUninit",
        json!("Normal"),
    )?;
    let var = json!({"Untagged":{"TypeVar":{"Free":0}}});
    let bound = json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}});
    let owner = boxed_ty(boxed, &var);
    let (create, create_path) = foreign(source, new, "alloc::boxed::impl::new", Some("box_new"))?;
    let (convert, convert_path) = foreign(source, into, "alloc::slice::impl::into_vec", None)?;
    let slice = |t: &Value| json!({"Untagged":{"Slice":[t,null]}});
    let mut generics = parameters("Unknown");
    generics["types"]
        .as_array_mut()
        .unwrap()
        .push(json!({"index":1,"name":"A","variance":"Invariant"}));
    if json!(create.generics) != parameters("Unknown")
        || !inherent(create, &create_path, &owner, boxed_ty(boxed, &bound))
        || create.signature != nominals::signature(&[&var], &owner)
        || !inherent(convert, &convert_path, &slice(&var), slice(&bound))
        || json!(convert.generics) != generics
        || convert.signature
            != nominals::signature(
                &[&boxed_ty(boxed, &slice(&var))],
                &super::super::vector(vector, var),
            )
    {
        return Err(BAD.into());
    }
    let mut glue = source
        .translated
        .trait_impls
        .as_ref()
        .ok_or(BAD)?
        .iter()
        .filter(|i| i["src"] == "Builtin" && i["impl_trait"]["generics"] == args(&[&owner]));
    let drop = l::generated_destruct::check_box(source, glue.next().ok_or(BAD)?, boxed)?;
    if glue.next().is_some() {
        return Err(BAD.into());
    }
    Ok(Allocation {
        boxed,
        uninit,
        drop,
    })
}

pub(super) fn repeat(
    source: &l::Source,
    vector: usize,
    id: usize,
    element: &Value,
) -> Result<Value> {
    let (d, _) = foreign(
        source,
        id,
        "alloc::vec::from_elem_global",
        Some("vec_from_elem"),
    )?;
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|t| t.item_meta.lang_item.as_deref() == Some("Clone"));
    let clone = traits.next().ok_or(BAD)?;
    let var = json!({"Untagged":{"TypeVar":{"Free":0}}});
    let mut params = parameters("Invariant");
    params["trait_clauses"] = json!([{"clause_id":0,"origin":"WhereClauseOnFn","trait_":{
        "regions":[],"outlives":[],"skip_binder":{"id":clone.def_id,"generics":args(&[&var])}}}]);
    let mut actual = json!(d.generics);
    if let Some(item) = actual
        .pointer_mut("/trait_clauses/0")
        .and_then(Value::as_object_mut)
    {
        item.remove("span");
    }
    evidence::checked_trait(
        &source.translated,
        clone.def_id,
        "core::clone::Clone",
        Some("Clone"),
        "Clone",
    )
    .ok_or(BAD)?;
    if traits.next().is_some()
        || d.src != "Normal"
        || actual != params
        || d.signature
            != nominals::signature(&[&var, &size()], &super::super::vector(vector, var.clone()))
    {
        return Err(BAD.into());
    }
    // The only admitted Clone operation copies a primitive. Never run an
    // arbitrary user Clone or ignore an implementation's effects.
    let concrete = json!({"id":clone.def_id,"generics":args(&[element])});
    let mut impls = source
        .translated
        .trait_impls
        .as_ref()
        .ok_or(BAD)?
        .iter()
        .filter(|i| i["impl_trait"] == concrete);
    let impl_id = index(&impls.next().ok_or(BAD)?["def_id"])?;
    let imp = evidence::implementation(&source.translated, impl_id, &concrete).ok_or(BAD)?;
    let (method, path) = foreign(
        source,
        index(&imp["methods"][0]["skip_binder"]["id"])?,
        "core::clone::impls::impl::clone",
        None,
    )?;
    let impl_ref = json!({"id":impl_id,"generics":args(&[])});
    let input = json!({"Untagged":{"Ref":[{"Var":{"Free":0}},element,"Shared"]}});
    let mut bound_args = args(&[]);
    bound_args["regions"] = json!([{"Var":{"Bound":[0,0]}}]);
    let binder = &path[3]["Impl"]["Trait"]["impl_trait"]["Untagged"];
    if impls.next().is_some()
        || imp["generics"] != nominals::binders(false)
        || imp["item_meta"]["name"] != json!([path[0], path[1], path[2], path[3]])
        || binder["params"] != nominals::binders(false)
        || binder["skip_binder"] != concrete
        || imp["methods"]
            != json!([{"params":nominals::binders(true),"kind":{"TraitMethod":[clone.def_id,0]},
            "skip_binder":{"id":method.def_id,"generics":bound_args}}])
        || json!(method.generics) != nominals::binders(true)
        || method.signature != nominals::signature(&[&input], element)
        || method.src
            != json!({"TraitImpl":{"impl_ref":impl_ref,"trait_ref":concrete,"item_id":0,"reuses_default":false}})
    {
        return Err(BAD.into());
    }
    let mut generics = args(&[element]);
    generics["trait_refs"] = json!([{"regions":[],"outlives":[],"skip_binder":{
        "Untagged":{"kind":{"TraitImpl":impl_ref},"trait_decl_ref":concrete}}}]);
    Ok(generics)
}
