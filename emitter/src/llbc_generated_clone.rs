//! Charon generates Clone implementations for function pointers and ().
//! These implement the parent obligation of a built-in Copy witness.
use crate::llbc as l;
use serde_json::{Value, json};
type Result<T> = std::result::Result<T, String>;

pub(crate) fn standard_trait(source: &l::Source, module: &str, name: &str) -> Result<l::Id> {
    let mut matches = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some(name));
    let wrong = "invalid standard Copy/Clone identity";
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

pub(crate) fn arguments(regions: Value, types: Value) -> Value {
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

fn params(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}

fn id(value: &Value) -> Result<l::Id> {
    value
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| "invalid generated Clone ID".into())
}

/// Check the generated implementation, trait application, binder, and unique
/// method declaration together. This never authorizes executing a Clone body.
fn check(source: &l::Source, entry: &Value, pointer_arity: Option<usize>) -> Result<l::Id> {
    let bad = "invalid generated Clone metadata";
    let impl_id = id(&entry["def_id"])?;
    let clone = standard_trait(source, "clone", "Clone")?;
    let region = json!({"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true});
    let late = json!({"Var":{"Bound":[0,0]}});
    let free = json!({"Var":{"Free":0}});
    let (expected, impl_regions, method_regions, vars, self_ty, bound_ty) =
        if let Some(arity) = pointer_arity {
            let types: Vec<_> = (0..=arity)
                .zip('A'..='Z')
                .map(|(i, name)| json!({"index":i,"name":name,"variance":"Unknown"}))
                .collect();
            let vars: Vec<_> = (0..=arity)
                .map(|i| json!({"Untagged":{"TypeVar":{"Free":i}}}))
                .collect();
            (
                params(json!([region]), json!(types)),
                json!([free]),
                json!([free, late]),
                json!(vars),
                generic_pointer(arity, false),
                generic_pointer(arity, true),
            )
        } else {
            let unit = &entry["impl_trait"]["generics"]["types"][0];
            if !crate::scalar_core::vectors::external_remove::canonical_unit(source, unit) {
                return Err(bad.into());
            }
            (
                params(json!([]), json!([])),
                json!([]),
                json!([late]),
                json!([]),
                unit.clone(),
                unit.clone(),
            )
        };
    let trait_ref = |ty: &Value| json!({"id":clone,"generics":arguments(json!([]), json!([ty]))});
    let meta = &entry["item_meta"];
    let name = json!({"Impl":{"Trait":{"impl_id":impl_id,"is_negative":false,
        "impl_trait":{"Untagged":{"params":expected,"skip_binder":trait_ref(&bound_ty),"kind":"TraitImplBlock"}}}}});
    let mut path = if pointer_arity.is_some() {
        vec![]
    } else {
        vec![json!({"Ident":["core",0]}), json!({"Ident":["clone",0]})]
    };
    path.push(name);
    let method = id(&entry["methods"][0]["skip_binder"]["id"])?;
    let method_args = arguments(method_regions, vars.clone());
    // The unused default clone_from slot is either null or trimmed by Charon.
    let methods = entry["methods"].as_array().ok_or(bad)?;
    if !matches!(methods.as_slice(), [_] | [_, Value::Null])
        || entry["src"] != "Builtin"
        || entry["is_unsafe"] != false
        || entry["is_negative"] != false
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["name"] != json!(path)
        || !["implied_trait_refs", "consts", "types"]
            .iter()
            .all(|k| entry[*k] == json!([]))
        || entry["generics"] != expected
        || entry["impl_trait"] != trait_ref(&self_ty)
        || methods[0]
            != json!({"params":params(json!([region]),json!([])),
            "skip_binder":{"id":method,"generics":method_args},"kind":{"TraitMethod":[clone,0]}})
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
    path.push(json!({"Ident":["clone",0]}));
    if f.item_meta.is_local
        || f.item_meta.is_extern
        || f.item_meta.name.len() != path.len()
        || !f.item_meta.name.iter().zip(&path).all(|(a, b)| match a {
            l::PathPart::Other(v) => v == b,
            l::PathPart::Ident { ident: (s, n) } => *b == json!({"Ident":[s,n]}),
            _ => false,
        })
        || f.src
            != json!({"TraitImpl":{"impl_ref":{"id":impl_id,
            "generics":arguments(impl_regions,vars)},
            "trait_ref":entry["impl_trait"],"item_id":0,"reuses_default":false}})
    {
        return Err(bad.into());
    }
    Ok(impl_id)
}

pub(crate) fn pointer(source: &l::Source, entry: &Value) -> Result<usize> {
    let count = entry["generics"]["types"].as_array().map_or(0, Vec::len);
    // One type per input followed by the return type. The expected Charon
    // binder above uses single uppercase identifiers.
    if !(2..=26).contains(&count) {
        return Err("invalid generated callback Clone parameters".into());
    }
    check(source, entry, Some(count - 1))?;
    Ok(count - 1)
}

pub(crate) fn unit(source: &l::Source, reference: &Value) -> Result<l::Id> {
    let bad = "invalid generated unit Clone implementation";
    let entries = source.translated.trait_impls.as_ref().ok_or(bad)?;
    let mut candidates = entries
        .iter()
        .filter(|entry| entry["impl_trait"] == *reference);
    let (Some(entry), None) = (candidates.next(), candidates.next()) else {
        return Err(bad.into());
    };
    let id = check(source, entry, None)?;
    if entries.iter().filter(|e| e["def_id"] == id).count() != 1 {
        return Err(bad.into());
    }
    Ok(id)
}
