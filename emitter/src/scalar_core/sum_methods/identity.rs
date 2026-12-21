//! Pin the inherent impl, method signature and monomorphized witnesses.
//! The method's terminal name alone never grants intrinsic authority.
use super::{Method, Result, l};
use serde_json::{Value, json};

fn path(unit: &l::Translated, id: l::Id) -> Option<(&str, &str)> {
    let decl = unit.fun_decls.get(id)?.as_ref()?;
    let [root, module, l::PathPart::Other(_), name] = decl.item_meta.name.as_slice() else {
        return None;
    };
    (root.ident() == Some("core")).then_some((module.ident()?, name.ident()?))
}

pub(super) fn candidate(unit: &l::Translated, id: l::Id) -> Option<(Method, bool)> {
    let (module, name) = path(unit, id)?;
    let result = match module {
        "result" => true,
        "option" => false,
        _ => return None,
    };
    let method = match name {
        "unwrap" => Method::Unwrap,
        "expect" => Method::Expect,
        "unwrap_or" => Method::Or,
        _ => return None,
    };
    Some((method, result))
}

pub(crate) fn predicate(unit: &l::Translated, id: l::Id, option: l::Id) -> Result<Option<bool>> {
    let is_some = match path(unit, id) {
        Some(("option", "is_some")) => true,
        Some(("option", "is_none")) => false,
        _ => return Ok(None),
    };
    if !declaration(unit, id, option, vec![], None) {
        return Err("invalid standard Option predicate".into());
    }
    Ok(Some(is_some))
}

fn indexed(unit: &l::Translated, key: Value, path: &Value) -> bool {
    let mut names = unit
        .item_names
        .as_array()
        .into_iter()
        .flatten()
        .filter(|x| x["key"] == key || &x["value"] == path);
    names
        .next()
        .is_some_and(|x| x["key"] == key && &x["value"] == path)
        && names.next().is_none()
}

fn args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}

fn variable(index: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":index}}})
}

fn params() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}

fn declaration(
    unit: &l::Translated,
    id: l::Id,
    owner: l::Id,
    clauses: Vec<Value>,
    message: Option<Value>,
) -> bool {
    let Some((module, method)) = path(unit, id) else {
        return false;
    };
    let d = unit.fun_decls[id].as_ref().unwrap();
    let meta = &d.item_meta;
    let [krate, module_part, l::PathPart::Other(binder), name] = meta.name.as_slice() else {
        return false;
    };
    let mut parameters = params();
    let mut template = vec!["T"];
    if module == "result" {
        template.push("E")
    }
    parameters["types"] = Value::Array(
        template
            .iter()
            .enumerate()
            .map(|(i, n)| json!({"index":i,"name":n,"variance":"Unknown"}))
            .collect(),
    );
    let receiver = |bound: bool| {
        let types = template
            .iter()
            .enumerate()
            .map(|(i, _)| {
                if bound {
                    json!({"Untagged":{"TypeVar":{"Bound":[0,i]}}})
                } else {
                    variable(i)
                }
            })
            .collect();
        json!({"Untagged":{"Adt":{"id":owner,"generics":args(Value::Array(types)),"builtin":null}}})
    };
    let inherent = json!({"Impl":{"Ty":{"params":parameters,"skip_binder":receiver(true),"kind":"InherentImplBlock"}}});
    let full_path =
        json!([{"Ident":["core",0]},{"Ident":[module,0]},inherent,{"Ident":[method,0]}]);
    let canonical = |part: &l::PathPart| matches!(part,l::PathPart::Ident{ident:(_,n)} if n==0);
    let diagnostic = match (module, method) {
        ("option", "unwrap") => json!("option_unwrap"),
        ("option", "expect") => json!("option_expect"),
        _ => Value::Null,
    };
    if d.def_id != id
        || meta.is_local
        || meta.is_extern
        || !meta.attr_info.public
        || meta.opacity != "Foreign"
        || meta.lang_item.is_some()
        || meta.diagnostic_item != diagnostic
        || ![krate, module_part, name].into_iter().all(canonical)
        || *binder != inherent
        || d.src != json!({"InherentImpl":{"self_ty":receiver(false)}})
        || d.body != "Opaque"
        || !indexed(unit, json!({"Fun":id}), &full_path)
    {
        return false;
    }
    let predicate = matches!(method, "is_some" | "is_none");
    let region = json!({"Var":{"Free":0}});
    let shared = |ty| json!({"Untagged":{"Ref":[region,ty,"Shared"]}});
    if predicate || method == "expect" {
        parameters["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
    }
    let (inputs, output) = if predicate {
        parameters["outlives"] =
            json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":variable(0)},region]}]);
        (
            vec![shared(receiver(false))],
            json!({"Untagged":{"Scalar":"Bool"}}),
        )
    } else {
        let mut inputs = vec![receiver(false)];
        if let Some(ty) = message {
            inputs.push(shared(ty))
        }
        if method == "unwrap_or" {
            inputs.push(variable(0))
        }
        (inputs, variable(0))
    };
    parameters["trait_clauses"] = Value::Array(clauses);
    let mut actual = json!(d.generics);
    if let Some(clauses) = actual["trait_clauses"].as_array_mut() {
        for clause in clauses {
            if let Some(fields) = clause.as_object_mut() {
                fields.remove("span");
            }
        }
    }
    actual == parameters
        && d.signature
            == json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
}

fn trait_id(unit: &l::Translated, debug: bool) -> Option<l::Id> {
    let (module, name) = if debug {
        ("fmt", "Debug")
    } else {
        ("marker", "Destruct")
    };
    let mut matches = unit
        .trait_decls
        .iter()
        .flatten()
        .filter(|t| t.item_meta.lang_item.as_deref() == Some(name));
    let decl = matches.next()?;
    let meta = &decl.item_meta;
    let path = json!([{"Ident":["core",0]},{"Ident":[module,0]},{"Ident":[name,0]}]);
    (matches.next().is_none()
        && !meta.is_local
        && !meta.is_extern
        && meta.attr_info.public
        && meta.opacity == "Foreign"
        && decl.details.get("src") == Some(&json!("Normal"))
        && decl.details.get("is_unsafe") == Some(&json!(false))
        && decl.details.get("is_auto") == Some(&json!(false))
        && meta
            .name
            .iter()
            .zip(["core", module, name])
            .all(|(p, n)| matches!(p,l::PathPart::Ident{ident:(s,i)} if s==n && i==0))
        && meta.name.len() == 3
        && indexed(unit, json!({"TraitDecl":decl.def_id}), &path))
    .then_some(decl.def_id)
}

// Result::unwrap and expect require Debug. Only standard primitive impls can
// be ignored when mapping the formatting panic to Core's explicit trap.
fn debug_impl(unit: &l::Translated, reference: &Value, bound: &Value) -> Option<Value> {
    let id = reference["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"].as_u64()? as usize;
    let implementation = unit.trait_impls.as_ref()?.get(id)?;
    let mut path = json!([{"Ident":["core",0]},{"Ident":["fmt",0]}]);
    let parts = path.as_array_mut()?;
    let ty = &bound["generics"]["types"][0]["Untagged"]["Scalar"];
    if ty.get("Integer").is_some() {
        parts.push(json!({"Ident":["num",0]}));
    } else if ty != "Bool" {
        return None;
    }
    parts.push(
        json!({"Impl":{"Trait":{"impl_id":id,"impl_trait":{"Untagged":{
        "params":params(),"skip_binder":bound,"kind":"TraitImplBlock"}},"is_negative":false}}}),
    );
    let meta = &implementation["item_meta"];
    if implementation["def_id"] != id
        || implementation["src"] != "Normal"
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["opacity"] != "Foreign"
        || meta["name"] != path
        || implementation["is_negative"] != false
        || implementation["is_unsafe"] != false
        || implementation["impl_trait"] != *bound
        || implementation["generics"] != params()
        || !indexed(unit, json!({"TraitImpl":id}), &path)
    {
        return None;
    }
    Some(json!({"TraitImpl":{"id":id,"generics":args(json!([]))}}))
}

fn witnesses(
    unit: &l::Translated,
    refs: &[Value],
    types: &[Value],
    method: Method,
    result: bool,
) -> Option<Vec<Value>> {
    let debug = method != Method::Or;
    let start = usize::from(debug);
    let expected = if debug {
        usize::from(result)
    } else {
        types.len()
    };
    if refs.len() != expected {
        return None;
    }
    let mut clauses = vec![];
    for (i, reference) in refs.iter().enumerate() {
        let id = trait_id(unit, debug)?;
        let argument = i + start;
        let bound = |ty: Value| json!({"id":id,"generics":args(json!([ty]))});
        let actual = bound(types.get(argument)?.clone());
        let kind = if debug {
            debug_impl(unit, reference, &actual)?
        } else {
            json!({"BuiltinOrAuto":{"builtin_data":"NoopDestruct","parent_trait_refs":[],"types":[],"vtable":null}})
        };
        if *reference
            != json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{"kind":kind,"trait_decl_ref":actual}}})
        {
            return None;
        }
        clauses.push(json!({"clause_id":i,"origin":"WhereClauseOnFn",
            "trait_":{"regions":[],"outlives":[],"skip_binder":bound(variable(argument))}}));
    }
    Some(clauses)
}

pub(super) fn extraction(
    unit: &l::Translated,
    target: &l::FunctionRef,
    adt: &l::Adt,
    method: Method,
    result: bool,
    extra: &[l::Operand],
) -> bool {
    let l::FunctionKind::Fun(id) = target.kind;
    let args_in = &target.generics;
    let (Some(regions), Some(refs), Some(types)) = (
        args_in.get("regions"),
        args_in.get("trait_refs"),
        args_in.get("types"),
    ) else {
        return false;
    };
    if args_in.len() != 4
        || adt.generics.get("types") != Some(types)
        || !args_in.get("const_generics").is_some_and(Vec::is_empty)
        || regions.len() != usize::from(method == Method::Expect)
    {
        return false;
    }
    let Some(clauses) = witnesses(unit, refs, types, method, result) else {
        return false;
    };
    let message = if method == Method::Expect {
        let [message] = extra else { return false };
        let l::Type::Ref(_, inner, l::Mutability::Shared) = message.ty() else {
            return false;
        };
        let l::Type::Adt(string) = inner.get() else {
            return false;
        };
        let Some(decl) = unit.type_decls.get(string.id).and_then(Option::as_ref) else {
            return false;
        };
        if decl.def_id != string.id
            || decl.src != json!({"Builtin":"Str"})
            || decl.ptr_metadata != "Length"
        {
            return false;
        }
        Some(
            json!({"Untagged":{"Adt":{"id":string.id,"generics":args(json!([])),"builtin":"Str"}}}),
        )
    } else {
        None
    };
    declaration(unit, id, adt.id, clauses, message)
}
