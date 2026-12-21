//! Resolve the standard `[T; N] -> [T] -> usize` indexing chain. The two
//! Index implementations have different where clauses. Only the terminal
//! SliceIndex operation is shared with byte slices.
use super::*;
use crate::scalar_core::ranges;

const STANDARD: &str = "fixed array requires the standard array and slice Index implementations";

fn id(value: &Value) -> Result<l::Id> {
    source_id(value).ok_or_else(|| STANDARD.into())
}

fn index_path(path: &[l::PathPart], array: bool) -> Option<&Value> {
    match path {
        [a, b, l::PathPart::Other(p)]
            if array && a.ident() == Some("core") && b.ident() == Some("array") =>
        {
            Some(p)
        }
        [a, b, c, l::PathPart::Other(p)]
            if !array
                && a.ident() == Some("core")
                && b.ident() == Some("slice")
                && c.ident() == Some("index") =>
        {
            Some(p)
        }
        _ => None,
    }
}

// Validate the method signature, impl metadata and the back-link from
// the trait table to this precise declaration. Only spans are irrelevant.
fn implementation(
    source: &l::Source,
    array: bool,
    index: l::Id,
    constraint: l::Id,
    inherited: Option<&l::Declaration>,
) -> Result<(l::Id, l::Id)> {
    let writing = inherited.is_some();
    let mut candidates = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            let (method, path) = decl.item_meta.name.split_last()?;
            let path = index_path(path, array)?;
            (method.ident() == Some(if writing { "index_mut" } else { "index" })
                && source_id(&decl.src["TraitImpl"]["trait_ref"]["id"]) == Some(index))
            .then_some((decl, path))
        });
    let (decl, path) = candidates.next().ok_or(STANDARD)?;
    if candidates.next().is_some()
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.body != "Opaque"
        || decl.item_meta.opacity != "Foreign"
    {
        return Err(STANDARD.into());
    }
    let owner = id(&decl.src["TraitImpl"]["impl_ref"]["id"])?;
    let length = |var| tagged(json!({"kind":{"Var":var},"ty":uint()}));
    let container = |element, var| {
        if array {
            tagged(json!({"Array":[element,length(var),null]}))
        } else {
            slice(element)
        }
    };
    let requirement = |element, idx, output| {
        if array {
            json!([slice(element), idx, output])
        } else {
            json!([idx, slice(element), output])
        }
    };
    let constraint_types = requirement(free(0), free(1), free(2));
    let output = if writing && array {
        "Clause0_Clause0_Output"
    } else {
        "Clause0_Output"
    };
    let mut params = parameters(json!([]), type_params(&["T", "I", output]));
    if array {
        params["const_generics"] = json!([{"index":0,"name":"N","ty":uint()}]);
    }
    params["trait_clauses"] = json!([where_clause(constraint, constraint_types.clone())]);
    let mut bound_params = params.clone();
    bound_params["trait_clauses"] = json!([where_clause(
        constraint,
        requirement(bound(1, 0), bound(1, 1), bound(1, 2))
    )]);
    let expected_path = json!({"Impl":{"Trait":{"impl_id":owner,"is_negative":false,
    "impl_trait":{"Untagged":{"params":bound_params,"kind":"TraitImplBlock",
        "skip_binder":{"id":index,"generics":args(json!([
            container(bound(0,0),json!({"Bound":[0,0]})),bound(0,1),bound(0,2)
        ]))}}}}}});
    let path_ok = |p: &Value| {
        without_span(
            p.clone(),
            "/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0",
        ) == expected_path
    };
    let normalized = |p: Value| without_span(p, "/trait_clauses/0");
    let mut method_params = params.clone();
    let r = json!({"Var":{"Free":0}});
    method_params["regions"] = method_regions();
    method_params["outlives"] = outlives(&[0, 2], r.clone());
    let method_ref = |regions| {
        let clause = binder_value(
            json!({"Clause":[{"Free":0},{"regions":[]}]}),
            constraint,
            args(constraint_types.clone()),
        );
        let mut generics = arguments(regions, json!([free(0), free(1), free(2)]), json!([clause]));
        if array {
            generics["const_generics"] = json!([length(json!({"Free":0}))]);
        }
        generics
    };
    let receiver = container(free(0), json!({"Free":0}));
    let used = json!({"id":index,"generics":args(json!([receiver,free(1),free(2)]))});
    let borrow = |region, ty| {
        if writing {
            tagged(json!({"Ref":[region,ty,"Mut"]}))
        } else {
            reference(region, ty)
        }
    };
    if !path_ok(path)
        || normalized(serde_json::to_value(&decl.generics).map_err(|_| STANDARD)?) != method_params
        || decl.signature
            != signature(
                json!([borrow(r.clone(), receiver), free(1)]),
                borrow(r, free(2)),
            )
        || decl.src
            != json!({"TraitImpl":{"impl_ref":{"id":owner,"generics":method_ref(json!([]))},
            "trait_ref":used,"item_id":0,"reuses_default":false}})
    {
        return Err(STANDARD.into());
    }
    let mut matching = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|entry| source_id(&entry["def_id"]) == Some(owner));
    let imp = matching.next().ok_or(STANDARD)?;
    let meta: l::ItemMeta =
        serde_json::from_value(imp["item_meta"].clone()).map_err(|_| STANDARD)?;
    let implied = if let Some(base) = inherited {
        let mut base_ref = base.src["TraitImpl"]["impl_ref"].clone();
        if array {
            // [T; N] IndexMut is conditional on [T] IndexMut. The parent's
            // Index proof must be a projection of precisely that same clause.
            let proof = &mut base_ref["generics"]["trait_refs"][0]["skip_binder"]["Untagged"];
            let parent =
                &decl.src["TraitImpl"]["impl_ref"]["generics"]["trait_refs"][0]["skip_binder"];
            proof["kind"] = json!({"ParentClause":[parent,0,{"regions":[]}]});
        }
        json!([{"regions":[],"outlives":[],"skip_binder":{"Untagged":{
            "kind":{"TraitImpl":base_ref},"trait_decl_ref":base.src["TraitImpl"]["trait_ref"]
        }}}])
    } else {
        json!([])
    };
    if matching.next().is_some()
        || meta.is_local
        || meta.is_extern
        || !index_path(&meta.name, array).is_some_and(path_ok)
        || imp["src"] != "Normal"
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || imp["impl_trait"] != used
        || normalized(imp["generics"].clone()) != params
        || imp["types"] != if writing { json!([]) } else { json!([null]) }
        || imp["consts"] != json!([])
        || imp["implied_trait_refs"] != implied
        || imp["methods"]
            != json!([{"params":parameters(method_regions(),json!([])),
            "skip_binder":{"id":decl.def_id,"generics":method_ref(json!([{"Var":{"Bound":[0,0]}}]))},
            "kind":{"TraitMethod":[index,0]}}])
    {
        return Err(STANDARD.into());
    }
    Ok((decl.def_id, owner))
}

/// Produce the complete original call reference, including both nested proofs.
pub(crate) fn target(
    source: &l::Source,
    entries: &byte_slices::Intrinsics,
    element: &Value,
    extent: &Value,
) -> Result<Value> {
    call(source, entries, element, extent, false, None)
}

pub(crate) fn range_target(
    source: &l::Source,
    element: &Value,
    extent: &Value,
    range: &Value,
    region: Value,
) -> Result<Value> {
    ranges::usize_index(source, range).ok_or(STANDARD)?;
    let entries = byte_slices::identify_index(source, Some(range))?;
    call(
        source,
        &entries,
        element,
        extent,
        false,
        Some((range, region)),
    )
}

pub(crate) fn mutable_target(
    source: &l::Source,
    entries: &byte_slices::Intrinsics,
    element: &Value,
    extent: &Value,
) -> Result<Value> {
    call(source, entries, element, extent, true, None)
}

fn call(
    source: &l::Source,
    entries: &byte_slices::Intrinsics,
    element: &Value,
    extent: &Value,
    writing: bool,
    range: Option<(&Value, Value)>,
) -> Result<Value> {
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some("Index"));
    let index = traits.next().ok_or(STANDARD)?.def_id;
    check_index_trait(source, index)?;
    let mut methods = source.translated.fun_decls.iter().flatten().filter(|decl| {
        matches!(
            entries.get(&decl.def_id),
            Some(Ok(byte_slices::Intrinsic::Index))
        )
    });
    let method = methods.next().ok_or(STANDARD)?;
    let terminal = &method.src["TraitImpl"];
    if traits.next().is_some() || methods.next().is_some() {
        return Err(STANDARD.into());
    }
    let trait_id = id(&terminal["trait_ref"]["id"])?;
    let owner = id(&terminal["impl_ref"]["id"])?;
    let (read_slice, slice_owner) = implementation(source, false, index, trait_id, None)?;
    let (read_array, _) = implementation(source, true, index, index, None)?;
    let (target, slice_owner, index) = if writing {
        let mut muts = source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .filter(|t| t.item_meta.lang_item.as_deref() == Some("IndexMut"));
        let write = muts.next().ok_or(STANDARD)?.def_id;
        if write == index || muts.next().is_some() {
            return Err(STANDARD.into());
        }
        crate::scalar_core::vectors::bounded_map::set_all::index_mut::check_trait(
            source, index, write,
        )
        .map_err(|_| STANDARD)?;
        let get = |n: usize| {
            source
                .translated
                .fun_decls
                .get(n)
                .and_then(Option::as_ref)
                .filter(|d| d.def_id == n)
                .ok_or(STANDARD)
        };
        terminal_mut(source, method, owner, trait_id)?;
        let (_, mut_slice) =
            implementation(source, false, write, trait_id, Some(get(read_slice)?))?;
        let (mut_array, _) = implementation(source, true, write, write, Some(get(read_array)?))?;
        (mut_array, mut_slice, write)
    } else {
        (read_array, slice_owner, index)
    };
    let slice = slice(element.clone());
    let (key, result, region) = match range {
        Some((range, region)) => (range.clone(), &slice, region),
        None => (uint(), element, json!("Erased")),
    };
    let types = json!([element, key, result]);
    let proof = binder_value(
        json!({"TraitImpl":{"id":owner,"generics":args(json!([element]))}}),
        trait_id,
        args(json!([key, slice, result])),
    );
    let shared = binder_value(
        json!({"TraitImpl":{"id":slice_owner,
        "generics":arguments(json!([]),types.clone(),json!([proof]))}}),
        index,
        args(json!([slice, key, result])),
    );
    Ok(json!({"Regular":{"kind":{"Fun":target},"generics":{
        "regions":[region],"types":types,"const_generics":[extent],"trait_refs":[shared]}}}))
}

// The mutable terminal is the sibling of the already authenticated safe
// usize SliceIndex method. No get_unchecked operation can substitute for it.
fn terminal_mut(
    source: &l::Source,
    read: &l::Declaration,
    owner: l::Id,
    trait_id: l::Id,
) -> Result<()> {
    let imp = source
        .translated
        .trait_impls
        .as_deref()
        .and_then(|a| a.get(owner))
        .ok_or(STANDARD)?;
    let decl = source
        .translated
        .trait_decls
        .get(trait_id)
        .and_then(Option::as_ref)
        .ok_or(STANDARD)?;
    let methods = decl.details.get("methods").ok_or(STANDARD)?;
    let id = id(&imp["methods"][5]["skip_binder"]["id"])?;
    let wr = source
        .translated
        .fun_decls
        .get(id)
        .and_then(Option::as_ref)
        .ok_or(STANDARD)?;
    let mut target = imp["methods"][4].clone();
    let trait_method = methods[4].clone();
    if imp["def_id"] != owner
        || decl.def_id != trait_id
        || !target.is_object()
        || !trait_method.is_object()
        || target["skip_binder"]["id"] != read.def_id
        || trait_method["kind"] != json!({"TraitMethod":[trait_id,4]})
        || target["kind"] != json!({"TraitMethod":[trait_id,4]})
        || trait_method["skip_binder"]["name"] != "index"
    {
        return Err(STANDARD.into());
    }
    let kind = json!({"TraitMethod":[trait_id,5]});
    target["kind"] = kind.clone();
    target["skip_binder"]["id"] = json!(id);
    let mut src = read.src.clone();
    src["TraitImpl"]["item_id"] = json!(5);
    let borrow = |signature: &Value| {
        let mut signature = signature.clone();
        signature["inputs"][1]["Untagged"]["Ref"][2] = json!("Mut");
        signature["output"]["Untagged"]["Ref"][2] = json!("Mut");
        signature
    };
    let [a, b, c, l::PathPart::Other(path), method] = wr.item_meta.name.as_slice() else {
        return Err(STANDARD.into());
    };
    let l::PathPart::Other(read_path) = &read.item_meta.name[3] else {
        return Err(STANDARD.into());
    };
    if wr.def_id != id
        || wr.item_meta.is_local
        || wr.item_meta.is_extern
        || wr.body != "Opaque"
        || wr.item_meta.opacity != "Foreign"
        || a.ident() != Some("core")
        || b.ident() != Some("slice")
        || c.ident() != Some("index")
        || method.ident() != Some("index_mut")
        || path != read_path
        || wr.src != src
        || wr.signature != borrow(&read.signature)
        || wr.generics != read.generics
        || imp["methods"][5] != target
        || methods[5]["kind"] != kind
        || methods[5]["params"] != trait_method["params"]
        || methods[5]["skip_binder"]["name"] != "index_mut"
        || methods[5]["skip_binder"].get("default") != Some(&Value::Null)
        || methods[5]["skip_binder"]["signature"]
            != borrow(&trait_method["skip_binder"]["signature"])
    {
        return Err(STANDARD.into());
    }
    Ok(())
}
