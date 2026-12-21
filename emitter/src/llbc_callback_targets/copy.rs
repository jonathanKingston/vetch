//! The LLBC operand carries a built-in Copy proof with a Clone parent. Both
//! must name the same function pointer, including its bound state region.
use super::{Result, Value, json, l};

fn standard_trait(source: &l::Source, module: &str, name: &str) -> Result<l::Id> {
    let mut matches = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some(name));
    let wrong = "invalid standard callback Copy/Clone identity";
    let (Some(decl), None) = (matches.next(), matches.next()) else {
        return Err(wrong.into());
    };
    let meta = &decl.item_meta;
    if meta.is_local || meta.is_extern || meta.diagnostic_item != name
        || meta.opacity != "Foreign" || meta.name.len() != 3
        || !meta.name.iter().zip(["core", module, name]).all(|(part, expected)| {
            matches!(part, l::PathPart::Ident { ident:(n, d) } if n == expected && *d == 0)
        })
        || decl.details.get("src") != Some(&json!("Normal"))
        || decl.details.get("is_unsafe") != Some(&json!(false))
        || decl.details.get("is_auto") != Some(&json!(false))
        || source.translated.trait_decls.iter().flatten().filter(|d| d.def_id == decl.def_id).count() != 1
    {
        return Err(wrong.into());
    }
    Ok(decl.def_id)
}

fn arguments(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}

// The generated implementation abstracts the state, each extra argument,
// and the result. The path has one more binder than the implementation.
fn generic_pointer(arity: usize, bound: bool) -> Value {
    let var = |i, depth| {
        let index = if bound {
            json!({"Bound":[depth,i]})
        } else {
            json!({"Free":i})
        };
        json!({"Untagged":{"TypeVar":index}})
    };
    let mut inputs = vec![json!({"Untagged":{"Ref":[{"Var":{"Bound":[0,0]}},var(0,1),"Mut"]}})];
    inputs.extend((1..arity).map(|i| var(i, 1)));
    json!({"Untagged":{"FnPtr":{
        "regions":[{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":false}],
        "outlives":[{"regions":[],"outlives":[],"skip_binder":[{"Llo":var(0,2)},{"Var":{"Bound":[1,0]}}]}],
        "skip_binder":{"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":var(arity,1)}
    }}})
}

/// Recognize only a generated implementation of core::clone::Clone for
/// fn(&mut A, ...) -> R. No user method or body is admitted by this check.
pub(crate) fn pointer_clone(source: &l::Source, entry: &Value) -> Result<usize> {
    let bad = "invalid generated callback Clone metadata";
    let id = super::types::id(&entry["def_id"])?;
    let clone = standard_trait(source, "clone", "Clone")?;
    let params = &entry["generics"];
    let count = params["types"].as_array().ok_or(bad)?.len();
    if !(2..=26).contains(&count) {
        return Err(bad.into());
    }
    let arity = count - 1;
    let types: Vec<_> = (0..count)
        .zip('A'..='Z')
        .map(|(i, name)| json!({"index":i,"name":name,"variance":"Unknown"}))
        .collect();
    let mut expected = super::types::params(1);
    expected["types"] = json!(types);
    let trait_ref = |bound| json!({"id":clone,"generics":arguments(json!([]), json!([generic_pointer(arity,bound)]))});
    let meta = &entry["item_meta"];
    let name = json!({"Impl":{"Trait":{"impl_id":id,"is_negative":false,
        "impl_trait":{"Untagged":{"params":params,"skip_binder":trait_ref(true),"kind":"TraitImplBlock"}}}}});
    let method = super::types::id(&entry["methods"][0]["skip_binder"]["id"])?;
    let vars: Vec<_> = (0..count)
        .map(|i| json!({"Untagged":{"TypeVar":{"Free":i}}}))
        .collect();
    let method_args = arguments(
        json!([{"Var":{"Free":0}},{"Var":{"Bound":[0,0]}}]),
        json!(vars),
    );
    if entry["src"] != "Builtin"
        || entry["is_unsafe"] != false
        || entry["is_negative"] != false
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["name"] != json!([name])
        || !["implied_trait_refs", "consts", "types"]
            .iter()
            .all(|k| entry[*k] == json!([]))
        || *params != expected
        || entry["impl_trait"] != trait_ref(false)
        || entry["methods"]
            != json!([{"params":super::types::params(1),
            "skip_binder":{"id":method,"generics":method_args},"kind":{"TraitMethod":[clone,0]}},null])
    {
        return Err(bad.into());
    }
    let mut methods = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| f.def_id == method);
    let (Some(f), None) = (methods.next(), methods.next()) else {
        return Err(bad.into());
    };
    if f.item_meta.is_local
        || f.item_meta.is_extern
        || !matches!(&f.item_meta.name[..], [l::PathPart::Other(path),l::PathPart::Ident{ident:(leaf,index)}] if *path==name && leaf=="clone" && *index == 0)
        || f.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,
            "generics":arguments(json!([{"Var":{"Free":0}}]),json!(vars))},
            "trait_ref":entry["impl_trait"],"item_id":0,"reuses_default":false}})
    {
        return Err(bad.into());
    }
    Ok(arity)
}

pub(super) fn checked_use(
    source: &l::Source,
    input: l::Id,
    pointer: &Value,
    operand: &Value,
    bound: u64,
) -> Result<Value> {
    let bad = "invalid callback Clone instantiation";
    let instance = &operand["Use"][0]["Copy"][1]["Untagged"]["kind"]["BuiltinOrAuto"]["parent_trait_refs"]
        [0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"];
    let id = super::types::id(&instance["id"])?;
    let region = &instance["generics"]["regions"][0];
    let mut entries = source
        .translated
        .trait_impls
        .as_ref()
        .ok_or(bad)?
        .iter()
        .filter(|e| e["def_id"] == id);
    let (Some(entry), None) = (entries.next(), entries.next()) else {
        return Err(bad.into());
    };
    let signature = &pointer["Untagged"]["FnPtr"]["skip_binder"];
    let inputs = signature["inputs"].as_array().ok_or(bad)?;
    if inputs.len() != pointer_clone(source, entry)? || !super::types::body_region(region, bound) {
        return Err(bad.into());
    }
    let mut types = inputs.clone();
    types[0] = inputs[0]["Untagged"]["Ref"][1].clone();
    types.push(signature["output"].clone());
    let reference = |id, kind| {
        json!({"Untagged":{"kind":kind,
        "trait_decl_ref":{"id":id,"generics":arguments(json!([]),json!([pointer]))}}})
    };
    let clone = reference(
        entry["impl_trait"]["id"].clone(),
        json!({"TraitImpl":{"id":id,
        "generics":arguments(json!([region]),json!(types))}}),
    );
    let copy = reference(
        json!(standard_trait(source, "marker", "Copy")?),
        json!({"BuiltinOrAuto":{
        "builtin_data":"Copy","parent_trait_refs":[{"regions":[],"outlives":[],"skip_binder":clone}],
        "types":[],"vtable":null}}),
    );
    Ok(json!({"Use":[{"Copy":[{"kind":{"Local":input},"ty":pointer},copy]},"Yes"]}))
}
