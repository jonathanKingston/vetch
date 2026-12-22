//! Authenticate the default Clone for primitive bytes, array Copy, and the
//! standard repeat constructor. Never substitute an arbitrary Clone call.
use super::*;

fn bind(value: Value) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":value})
}
fn trait_ref(trait_id: usize, ty: &Value) -> Value {
    let mut generics = args();
    generics["types"] = json!([ty]);
    json!({"id":trait_id,"generics":generics})
}
fn proof(kind: Value, trait_id: usize, ty: &Value) -> Value {
    json!({"Untagged":{"kind":kind,"trait_decl_ref":trait_ref(trait_id,ty)}})
}
fn clause(trait_id: usize, ty: &Value, origin: &str) -> Value {
    json!({"clause_id":0,"origin":origin,"trait_":bind(trait_ref(trait_id,ty))})
}
fn stripped(mut v: Value) -> Value {
    if let Some(e) = v
        .pointer_mut("/trait_clauses/0")
        .and_then(Value::as_object_mut)
    {
        e.remove("span");
    }
    v
}
fn free() -> Value {
    json!({"Untagged":{"TypeVar":{"Free":0}}})
}
fn count(bound: bool) -> Value {
    let var = if bound {
        json!({"Bound":[0,0]})
    } else {
        json!({"Free":0})
    };
    json!({"Untagged":{"kind":{"Var":var},"ty":size()}})
}
fn array_ty(bound: bool) -> Value {
    let ty = if bound {
        json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}})
    } else {
        free()
    };
    json!({"Untagged":{"Array":[ty,count(bound),null]}})
}
fn generic(trait_id: usize, bound: bool, repeat: bool) -> Value {
    let mut p = params();
    let ty = if bound {
        json!({"Untagged":{"TypeVar":{"Bound":[1,0]}}})
    } else {
        free()
    };
    p["types"] = json!([{"index":0,"name":"T","variance":if repeat{"Invariant"}else{"Unknown"}}]);
    p["const_generics"] = json!([{"index":0,"name":"N","ty":size()}]);
    p["trait_clauses"] = json!([clause(
        trait_id,
        &ty,
        if repeat {
            "WhereClauseOnFn"
        } else {
            "WhereClauseOnImpl"
        }
    )]);
    p
}
fn apply(ty: &Value, n: &Value, witness: &Value) -> Value {
    json!({"regions":[],"types":[ty],"const_generics":[n],"trait_refs":[bind(witness.clone())]})
}
fn signature(arg: Value, output: &Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[arg],"output":output})
}

fn foreign(source: &l::Translated, n: usize) -> Result<&l::Declaration> {
    source
        .fun_decls
        .get(n)
        .and_then(Option::as_ref)
        .filter(|d| {
            let m = &d.item_meta;
            d.def_id == n
                && m.attr_info.public
                && indexed(source, json!({"Fun":n}), m).is_ok()
                && !m.is_local
                && !m.is_extern
                && m.opacity == "Foreign"
                && d.body == "Opaque"
                && m.lang_item.is_none()
                && m.diagnostic_item.is_null()
        })
        .ok_or_else(|| EVIDENCE.into())
}
fn implementation(
    source: &l::Translated,
    trait_id: usize,
    is_copy: bool,
    array: bool,
) -> Result<&Value> {
    let ty = if array { array_ty(false) } else { byte() };
    let proof = trait_ref(trait_id, &ty);
    let all = source.trait_impls.as_deref().ok_or(EVIDENCE)?;
    let mut matching = all.iter().filter(|e| e["impl_trait"] == proof);
    let imp = matching.next().ok_or(EVIDENCE)?;
    let owner = id(&imp["def_id"])?;
    let p = if array {
        generic(trait_id, false, false)
    } else {
        params()
    };
    let bound = if array {
        generic(trait_id, true, false)
    } else {
        params()
    };
    let index = if array || is_copy { 2 } else { 3 };
    let mut path = imp["item_meta"]["name"].clone();
    if let Some(info) = path
        .pointer_mut(&format!(
            "/{index}/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0"
        ))
        .and_then(Value::as_object_mut)
    {
        info.remove("span");
    }
    let mut expected = if array {
        json!([{"Ident":["core",0]},{"Ident":["array",0]}])
    } else if is_copy {
        json!([{"Ident":["core",0]},{"Ident":["marker",0]}])
    } else {
        json!([{"Ident":["core",0]},{"Ident":["clone",0]},{"Ident":["impls",0]}])
    };
    let bound_ty = if array { array_ty(true) } else { byte() };
    expected.as_array_mut().ok_or(EVIDENCE)?.push(
        json!({"Impl":{"Trait":{"impl_id":owner,"is_negative":false,"impl_trait":{"Untagged":{
        "params":bound,"skip_binder":trait_ref(trait_id,&bound_ty),"kind":"TraitImplBlock"}}}}}),
    );
    require(
        matching.next().is_none()
            && all.get(owner) == Some(imp)
            && all.iter().filter(|d| d["def_id"] == owner).count() == 1
            && path == expected
            && imp["src"] == "Normal"
            && imp["is_negative"] == false
            && imp["is_unsafe"] == false
            && imp["item_meta"]["is_local"] == false
            && imp["item_meta"]["is_extern"] == false
            && imp["item_meta"]["opacity"] == "Foreign"
            && imp["consts"] == json!([])
            && imp["types"] == json!([])
            && stripped(imp["generics"].clone()) == p,
        EVIDENCE,
    )?;
    if is_copy {
        require(imp["methods"] == json!([]), EVIDENCE)?;
        return Ok(imp);
    }
    method(source, owner, 0, "clone")?;
    let n = id(&imp["methods"][0]["skip_binder"]["id"])?;
    let method = foreign(source, n)?;
    let mut generics = if array {
        apply(
            &free(),
            &count(false),
            &self::proof(
                json!({"Clause":[{"Free":0},{"regions":[]}]}),
                trait_id,
                &free(),
            ),
        )
    } else {
        args()
    };
    let mut region = params();
    region["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
    let mut method_params = p;
    method_params["regions"] = region["regions"].clone();
    if array {
        method_params["outlives"] = json!([bind(json!([{"Lub":free()},{"Var":{"Free":0}}]))]);
    }
    require(
        imp["implied_trait_refs"] == json!([])
            && method.src
                == json!({"TraitImpl":{"impl_ref":{"id":owner,"generics":generics},"trait_ref":proof,"item_id":0,"reuses_default":false}})
            && method.signature
                == signature(reference(json!({"Var":{"Free":0}}), &ty, "Shared"), &ty)
            && stripped(json!(method.generics)) == method_params
            && method.item_meta.name.last().and_then(l::PathPart::ident) == Some("clone"),
        EVIDENCE,
    )?;
    generics["regions"] = json!([{"Var":{"Bound":[0,0]}}]);
    let mut methods = json!([{"kind":{"TraitMethod":[trait_id,0]},"params":region,"skip_binder":{"id":n,"generics":generics}}]);
    if array {
        methods.as_array_mut().ok_or(EVIDENCE)?.push(Value::Null);
    }
    require(imp["methods"] == methods, EVIDENCE)?;
    Ok(imp)
}

pub(super) fn array(table: &Table<'_>) -> Result<(Value, Value)> {
    let src = &table.source.translated;
    let copy = id(&table.copy_byte["Untagged"]["trait_decl_ref"]["id"])?;
    let mut clones = src
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some("Clone"));
    let trait_ = clones.next().ok_or(EVIDENCE)?;
    let clone = trait_.def_id;
    let m = &trait_.item_meta;
    let p = self_params();
    let decl = &trait_.details;
    let sig = signature(
        reference(json!({"Var":{"Bound":[0,0]}}), &free(), "Shared"),
        &free(),
    );
    let methods = decl.get("methods").ok_or(EVIDENCE)?;
    require(
        clones.next().is_none()
            && !m.is_local
            && !m.is_extern
            && matches!(m.name.as_slice(),[a,b,c] if a.ident()==Some("core")&&b.ident()==Some("clone")&&c.ident()==Some("Clone"))
            && decl.get("is_auto") == Some(&json!(false))
            && decl.get("is_unsafe") == Some(&json!(false))
            && decl.get("src") == Some(&json!("Normal"))
            && decl.get("generics") == Some(&p)
            && methods[0]["kind"] == json!({"TraitMethod":[clone,0]})
            && methods[0]["skip_binder"]["name"] == "clone"
            && methods[0]["skip_binder"]["signature"] == sig,
        EVIDENCE,
    )?;
    let parent = src
        .trait_decls
        .get(copy)
        .and_then(Option::as_ref)
        .ok_or(EVIDENCE)?;
    let mut implied = parent
        .details
        .get("implied_clauses")
        .ok_or(EVIDENCE)?
        .clone();
    if let Some(obj) = implied.pointer_mut("/0").and_then(Value::as_object_mut) {
        obj.remove("span");
    }
    require(
        implied == json!([clause(clone, &free(), "WhereClauseOnTrait")]),
        EVIDENCE,
    )?;
    let primitive = implementation(src, copy, true, false)?;
    let primitive_clone = implementation(src, clone, false, false)?;
    let clone_byte = proof(
        json!({"TraitImpl":{"id":primitive_clone["def_id"],"generics":args()}}),
        clone,
        &byte(),
    );
    require(
        primitive["implied_trait_refs"] == json!([bind(clone_byte.clone())]),
        EVIDENCE,
    )?;
    let array = implementation(src, copy, true, true)?;
    let array_clone = implementation(src, clone, false, true)?;
    let inherited = proof(json!({"Clause":[{"Free":0},{"regions":[]}]}), copy, &free());
    let parent = proof(
        json!({"ParentClause":[inherited,0,{"regions":[]}]}),
        clone,
        &free(),
    );
    let expected = proof(
        json!({"TraitImpl":{"id":array_clone["def_id"],"generics":apply(&free(),&count(false),&parent)}}),
        clone,
        &array_ty(false),
    );
    require(
        array["implied_trait_refs"] == json!([bind(expected)]),
        EVIDENCE,
    )?;
    let mut repeats=src.fun_decls.iter().flatten().filter(|d|matches!(d.item_meta.name.as_slice(),[a,b,c] if a.ident()==Some("core")&&b.ident()==Some("array")&&c.ident()==Some("repeat")));
    let n = repeats.next().ok_or(EVIDENCE)?.def_id;
    let repeat = foreign(src, n)?;
    require(
        repeats.next().is_none()
            && repeat.src == "Normal"
            && repeat.signature == signature(free(), &array_ty(false))
            && stripped(json!(repeat.generics)) == generic(clone, false, true),
        EVIDENCE,
    )?;
    let repeat =
        json!({"Regular":{"kind":{"Fun":n},"generics":apply(&byte(),&table.extent,&clone_byte)}});
    let copy = proof(
        json!({"TraitImpl":{"id":array["def_id"],"generics":apply(&byte(),&table.extent,&table.copy_byte)}}),
        copy,
        &table.array,
    );
    Ok((repeat, copy))
}

const SOURCE: &str = "constant byte table requires indexed, error-free declarations";

/// Resolve the independent Charon item-name row for every selected definition.
pub(super) fn indexed<'a>(
    source: &'a l::Translated,
    key: Value,
    m: &l::ItemMeta,
) -> Result<&'a Value> {
    let mut candidates = source
        .item_names
        .as_array()
        .ok_or(SOURCE)?
        .iter()
        .filter(|e| e["key"] == key);
    let name = &candidates.next().ok_or(SOURCE)?["value"];
    require(
        candidates.next().is_none()
            && m.has_errors == Some(false)
            && const_items::same_name(name, &m.name)
            && m.name
                .iter()
                .all(|part| !matches!(part,l::PathPart::Ident{ident} if ident.1!=0)),
        SOURCE,
    )?;
    Ok(name)
}

fn self_params() -> Value {
    let mut p = params();
    p["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"}]);
    p
}

/// Names alone do not authorize a method. Its owner, trait, item index and
/// concrete declaration must describe the very same implementation.
pub(super) fn owner(source: &l::Translated, n: usize) -> Result<(&Value, &l::TraitDeclaration)> {
    let imp = source
        .trait_impls
        .as_deref()
        .and_then(|rows| rows.get(n))
        .ok_or(SOURCE)?;
    let m: l::ItemMeta = serde_json::from_value(imp["item_meta"].clone()).map_err(|_| SOURCE)?;
    let t = id(&imp["impl_trait"]["id"])?;
    let decl = source
        .trait_decls
        .get(t)
        .and_then(Option::as_ref)
        .ok_or(SOURCE)?;
    require(
        imp["def_id"] == n
            && decl.def_id == t
            && !m.is_local
            && !m.is_extern
            && m.opacity == "Foreign"
            && m.lang_item.is_none()
            && m.diagnostic_item.is_null()
            && !decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.opacity == "Foreign"
            && decl.item_meta.attr_info.public,
        SOURCE,
    )?;
    indexed(source, json!({"TraitImpl":n}), &m)?;
    indexed(source, json!({"TraitDecl":t}), &decl.item_meta)?;
    Ok((imp, decl))
}

pub(super) fn copies(table: &Table<'_>) -> Result<()> {
    for witness in [&table.copy_byte, &table.copy_size] {
        let (_, decl) = owner(
            &table.source.translated,
            id(&witness["Untagged"]["kind"]["TraitImpl"]["id"])?,
        )?;
        require(
            decl.details.get("generics") == Some(&self_params())
                && decl.details.get("methods") == Some(&json!([])),
            EVIDENCE,
        )?;
    }
    Ok(())
}

fn method(source: &l::Translated, n: usize, slot: usize, name: &str) -> Result<()> {
    let (imp, decl) = owner(source, n)?;
    let kind = json!({"TraitMethod":[decl.def_id,slot]});
    let methods = decl.details.get("methods").ok_or(SOURCE)?;
    for entries in [methods, &imp["methods"]] {
        require(
            entries[slot]["kind"] == kind
                && entries
                    .as_array()
                    .ok_or(SOURCE)?
                    .iter()
                    .filter(|m| m["kind"] == kind)
                    .count()
                    == 1,
            SOURCE,
        )?;
    }
    let implementation = foreign(source, id(&imp["methods"][slot]["skip_binder"]["id"])?)?;
    let with_name = |prefix: &Value| -> Result<Value> {
        let mut path = prefix.clone();
        path.as_array_mut()
            .ok_or(SOURCE)?
            .push(json!({"Ident":[name,0]}));
        Ok(path)
    };
    let signature = &methods[slot]["skip_binder"];
    let meta = &signature["item_meta"];
    let clone = name == "clone";
    let mut p = params();
    p["regions"] = json!([{"index":0,"name":null,"variance":if clone{"Covariant"}else{"Invariant"},"mutability":"Unknown","late_bound":true}]);
    let indices: &[usize] = if clone {
        &[0]
    } else if slot == 0 {
        &[0, 2]
    } else {
        &[1, 2]
    };
    p["outlives"] = Value::Array(
        indices
            .iter()
            .map(|i| {
                bind(json!([{"Lub":{"Untagged":{"TypeVar":{"Free":i}}}},{"Var":{"Bound":[1,0]}}]))
            })
            .collect(),
    );
    let prefix = indexed(source, json!({"TraitDecl":decl.def_id}), &decl.item_meta)?;
    require(
        const_items::same_name(
            &with_name(&imp["item_meta"]["name"])?,
            &implementation.item_meta.name,
        ) && methods[slot]["params"] == p
            && signature.get("default") == Some(&Value::Null)
            && meta["name"] == with_name(prefix)?
            && meta["has_errors"] == false
            && meta["is_local"] == false
            && meta["is_extern"] == false
            && meta["opacity"] == "Foreign"
            && meta["attr_info"]["public"] == true
            && meta["diagnostic_item"].is_null()
            && meta["lang_item"] == if clone { json!("CloneFn") } else { Value::Null },
        SOURCE,
    )
}

/// The fixed-array validator reconstructs both nested proofs. Check their
/// slots against the source index before erasing the checked access.
pub(super) fn index(table: &Table<'_>, call: &Value, writing: bool) -> Result<()> {
    let s = &table.source.translated;
    let f = &call["Regular"];
    let d = foreign(s, id(&f["kind"]["Fun"])?)?;
    let name = if writing { "index_mut" } else { "index" };
    method(s, id(&d.src["TraitImpl"]["impl_ref"]["id"])?, 0, name)?;
    let mut owner = &f["generics"];
    for slot in [0, if writing { 5 } else { 4 }] {
        let imp = &owner["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"];
        method(s, id(&imp["id"])?, slot, name)?;
        owner = &imp["generics"];
    }
    Ok(())
}
