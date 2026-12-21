//! Authenticate standard methods by owner, signature, declaration index,
//! trait slot and the concrete primitive implementation chosen at the call.
use super::{BAD, FORMAT, PARSE, Result, Value, adt, args, id, json, l, nominals, shared};

mod strings;
pub(super) use strings::{equality, mixed_equality, operation};

fn ident(name: &str) -> Value {
    json!({"Ident":[name,0]})
}
fn path(names: &[&str]) -> Vec<Value> {
    names.iter().map(|name| ident(name)).collect()
}
fn indexed(source: &l::Source, key: Value, parts: &[Value]) -> bool {
    let mut rows = source
        .translated
        .item_names
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| e["key"] == key || e["value"].as_array().map(Vec::as_slice) == Some(parts));
    rows.next()
        .is_some_and(|e| e["key"] == key && e["value"].as_array().map(Vec::as_slice) == Some(parts))
        && rows.next().is_none()
}
fn foreign(meta: &l::ItemMeta, parts: &[Value]) -> bool {
    foreign_lang(meta, parts, None)
}
fn foreign_lang(meta: &l::ItemMeta, parts: &[Value], lang: Option<&str>) -> bool {
    !meta.is_local
        && !meta.is_extern
        && meta.attr_info.public
        && meta.opacity == "Foreign"
        && meta.lang_item.as_deref() == lang
        && meta.name.len() == parts.len()
        && meta.name.iter().zip(parts).all(|(p, v)| match p {
            l::PathPart::Ident { ident: (name, n) } => n == 0 && *v == ident(name),
            l::PathPart::Other(owner) => v == owner,
            _ => false,
        })
}

fn declaration<'a>(
    source: &'a l::Source,
    index: usize,
    parts: &[Value],
) -> Result<&'a l::Declaration> {
    let d = nominals::function(source, index)?;
    if !source
        .translated
        .fun_decls
        .get(index)
        .and_then(Option::as_ref)
        .is_some_and(|x| std::ptr::eq(x, d))
        || !foreign(&d.item_meta, parts)
        || !d.item_meta.diagnostic_item.is_null()
        || d.body != "Opaque"
        || !indexed(source, json!({"Fun":index}), parts)
    {
        return Err(BAD.into());
    }
    Ok(d)
}
fn standard_trait<'a>(
    source: &'a l::Source,
    names: &[&str],
    method: &str,
    diagnostic: Value,
) -> Result<&'a l::TraitDeclaration> {
    let parts = path(names);
    let lang = names
        .last()
        .copied()
        .filter(|name| matches!(*name, "Deref" | "Clone" | "PartialEq"));
    let table = &source.translated.trait_decls;
    let mut candidates = table
        .iter()
        .flatten()
        .filter(|d| foreign_lang(&d.item_meta, &parts, lang));
    let d = candidates.next().ok_or(BAD)?;
    let slot = &d.details.get("methods").ok_or(BAD)?[0];
    if candidates.next().is_some()
        || !table
            .get(d.def_id)
            .and_then(Option::as_ref)
            .is_some_and(|x| std::ptr::eq(x, d))
        || table
            .iter()
            .flatten()
            .filter(|x| x.def_id == d.def_id)
            .count()
            != 1
        || d.item_meta.diagnostic_item != diagnostic
        || d.details.get("src") != Some(&json!("Normal"))
        || d.details.get("is_auto") != Some(&json!(false))
        || d.details.get("is_unsafe") != Some(&json!(false))
        || slot["kind"] != json!({"TraitMethod":[d.def_id,0]})
        || slot["skip_binder"]["name"] != method
        || !indexed(source, json!({"TraitDecl":d.def_id}), &parts)
    {
        return Err(BAD.into());
    }
    Ok(d)
}
fn tyvar(n: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":n}}})
}
fn variable(n: usize, name: &str, variance: &str) -> Value {
    json!({"index":n,"name":name,"variance":variance})
}
fn bind(ty: Value) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":ty})
}
fn bound(trait_id: usize, types: &[&Value]) -> Value {
    json!({"id":trait_id,"generics":args(types)})
}
fn implementation(n: usize, params: Value, head: Value) -> Value {
    json!({"Impl":{"Trait":{"impl_id":n,"impl_trait":{"Untagged":{"params":params,
        "skip_binder":head,"kind":"TraitImplBlock"}},"is_negative":false}}})
}
fn clause(span: &Value, origin: &str, head: Value) -> Value {
    json!({"clause_id":0,"span":span,"origin":origin,"trait_":bind(head)})
}
fn trait_arg(kind: Value, head: &Value) -> Value {
    bind(json!({"Untagged":{"kind":kind,"trait_decl_ref":head}}))
}
fn trait_source(n: usize, generics: &Value, head: &Value) -> Value {
    json!({"TraitImpl":{"impl_ref":{"id":n,"generics":generics},"trait_ref":head,"item_id":0,"reuses_default":false}})
}

/// Check both the concrete numeric trait witness and the blanket ToString
/// method. In each case a unique impl must point back to the same function.
fn implementation_target<'a>(
    source: &'a l::Source,
    n: usize,
    parts: &[Value],
    head: &Value,
    params: &Value,
) -> Result<&'a Value> {
    let items = source.translated.trait_impls.as_ref().ok_or(BAD)?;
    let d = items.get(n).ok_or(BAD)?;
    let meta = &d["item_meta"];
    let target = &d["methods"][0];
    if d["def_id"] != n
        || items
            .iter()
            .filter(|t| t["def_id"] == n || t["impl_trait"] == *head)
            .count()
            != 1
        || d["src"] != "Normal"
        || d["is_negative"] != false
        || d["is_unsafe"] != false
        || d["impl_trait"] != *head
        || d["generics"] != *params
        || meta["name"].as_array().map(Vec::as_slice) != Some(parts)
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["opacity"] != "Foreign"
        || target["kind"] != json!({"TraitMethod":[head["id"],0]})
        || !indexed(source, json!({"TraitImpl":n}), parts)
    {
        return Err(BAD.into());
    }
    Ok(&target["skip_binder"])
}

fn primitive<'a>(
    source: &'a l::Source,
    generics: &Value,
    trait_id: usize,
    types: &[&Value],
    call_region: usize,
) -> Result<&'a l::Declaration> {
    let parse = types.len() == 2;
    let head = bound(trait_id, types);
    let n = id(&generics["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"])?;
    let arg = trait_arg(json!({"TraitImpl":{"id":n,"generics":args(&[])}}), &head);
    let mut expected = args(types);
    expected["regions"] = json!([{"Body":call_region}]);
    expected["trait_refs"] = json!([arg]);
    if generics != &expected {
        return Err(BAD.into());
    }
    let mut parts = if parse {
        path(&["core", "num"])
    } else if types[0]["Untagged"]["Adt"]["builtin"] == "Str" {
        path(&["core", "fmt"])
    } else {
        path(&["core", "fmt", "num", "imp"])
    };
    let params = nominals::binders(false);
    parts.push(implementation(n, params.clone(), head.clone()));
    let target = implementation_target(source, n, &parts, &head, &params)?;
    parts.push(ident(if parse { "from_str" } else { "fmt" }));
    let f = declaration(source, id(&target["id"])?, &parts)?;
    let mut target_args = args(&[]);
    target_args["regions"] = if parse {
        json!([{"Var":{"Bound":[0,0]}}])
    } else {
        json!([{"Var":{"Bound":[0,0]}},{"Var":{"Bound":[0,1]}},{"Var":{"Bound":[0,2]}}])
    };
    if target["generics"] != target_args || f.src != trait_source(n, &args(&[]), &head) {
        return Err(BAD.into());
    }
    Ok(f)
}

fn standard_type<'a>(source: &'a l::Source, names: &[&str]) -> Result<&'a l::TypeDeclaration> {
    let parts = path(names);
    let table = &source.translated.type_decls;
    let mut matches = table
        .iter()
        .flatten()
        .filter(|t| foreign(&t.item_meta, &parts));
    let d = matches.next().ok_or(BAD)?;
    if matches.next().is_some()
        || d.src != "Normal"
        || d.ptr_metadata != "None"
        || table
            .get(d.def_id)
            .and_then(Option::as_ref)
            .is_none_or(|x| !std::ptr::eq(x, d))
        || table
            .iter()
            .flatten()
            .filter(|x| x.def_id == d.def_id)
            .count()
            != 1
        || !indexed(source, json!({"Type":d.def_id}), &parts)
    {
        return Err(BAD.into());
    }
    Ok(d)
}

pub(super) fn parse_error(source: &l::Source) -> Result<Value> {
    let d = standard_type(source, &["core", "num", "error", "ParseIntError"])?;
    if d.kind != "Opaque"
        || json!(d.generics) != nominals::binders(false)
        || !d.item_meta.diagnostic_item.is_null()
    {
        return Err(PARSE.into());
    }
    Ok(adt(d.def_id, None, &[]))
}

pub(super) fn parse(
    source: &l::Source,
    (method, generics, region): (usize, &Value, usize),
    word: &Value,
    view: &Value,
    result: usize,
    error: &Value,
) -> Result<()> {
    let from = standard_trait(
        source,
        &["core", "str", "traits", "FromStr"],
        "from_str",
        Value::Null,
    )?;
    let mut parts = path(&["core", "str"]);
    parts.push(json!({"Impl":{"Ty":{"params":nominals::binders(false),"skip_binder":view,"kind":"InherentImplBlock"}}}));
    parts.push(ident("parse"));
    let d = declaration(source, method, &parts)?;
    let types = [&tyvar(0), &tyvar(1)];
    let output = adt(result, None, &types);
    let mut params = nominals::binders(true);
    params["types"] = json!([
        variable(0, "F", "Invariant"),
        variable(1, "Clause0_Err", "Invariant")
    ]);
    let actual = json!(d.generics);
    params["trait_clauses"] = json!([clause(
        &actual["trait_clauses"][0]["span"],
        "WhereClauseOnFn",
        bound(from.def_id, &types)
    )]);
    if d.src != json!({"InherentImpl":{"self_ty":view}})
        || actual != params
        || d.signature != nominals::signature(&[&shared(json!({"Var":{"Free":0}}), view)], &output)
        || from.details["methods"][0]["skip_binder"]["signature"]
            != nominals::signature(&[&shared(json!({"Var":{"Bound":[0,0]}}), view)], &output)
    {
        return Err(PARSE.into());
    }
    let from_str = primitive(source, generics, from.def_id, &[word, error], region)?;
    if json!(from_str.generics) != nominals::binders(true)
        || from_str.signature
            != nominals::signature(
                &[&shared(json!({"Var":{"Free":0}}), view)],
                &adt(result, None, &[word, error]),
            )
    {
        return Err(PARSE.into());
    }
    Ok(())
}

pub(super) fn format(
    source: &l::Source,
    method: usize,
    generics: &Value,
    word: &Value,
    string: &Value,
    call_region: usize,
) -> Result<()> {
    let display = standard_trait(source, &["core", "fmt", "Display"], "fmt", json!("Display"))?;
    let convert = standard_trait(
        source,
        &["alloc", "string", "ToString"],
        "to_string",
        json!("ToString"),
    )?;
    let d = nominals::function(source, method)?;
    let n = id(&d.src["TraitImpl"]["impl_ref"]["id"])?;
    let t = tyvar(0);
    let head = bound(convert.def_id, &[&t]);
    let actual = json!(d.generics);
    let span = &actual["trait_clauses"][0]["span"];
    let mut params = nominals::binders(false);
    params["types"] = json!([variable(0, "T", "Unknown")]);
    let predicate = |ty: &Value| clause(span, "WhereClauseOnImpl", bound(display.def_id, &[ty]));
    params["trait_clauses"] = json!([predicate(&json!({"Untagged":{"TypeVar":{"Bound":[1,0]}}}))]);
    let mut parts = path(&["alloc", "string"]);
    let owner = bound(
        convert.def_id,
        &[&json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}})],
    );
    parts.push(implementation(n, params.clone(), owner));
    params["trait_clauses"] = json!([predicate(&t)]);
    let target = implementation_target(source, n, &parts, &head, &params)?;
    parts.push(ident("to_string"));
    declaration(source, method, &parts)?;
    let mut args = args(&[&t]);
    args["trait_refs"] = json!([trait_arg(
        json!({"Clause":[{"Free":0},{"regions":[]}]}),
        &bound(display.def_id, &[&t])
    )]);
    let bound_region = json!({"Var":{"Bound":[0,0]}});
    let region = json!({"Var":{"Free":0}});
    params["regions"] = nominals::binders(true)["regions"].clone();
    params["outlives"] = json!([bind(json!([{"Lub":t},region]))]);
    if actual != params
        || d.src != trait_source(n, &args, &head)
        || d.signature != nominals::signature(&[&shared(region, &t)], string)
        || convert.details["methods"][0]["skip_binder"]["signature"]
            != nominals::signature(&[&shared(bound_region.clone(), &t)], string)
    {
        return Err(FORMAT.into());
    }
    args["regions"] = json!([bound_region]);
    if target != &json!({"id":method,"generics":args}) {
        return Err(FORMAT.into());
    }
    let fmt = primitive(source, generics, display.def_id, &[word], call_region)?;
    let formatter = standard_type(source, &["core", "fmt", "Formatter"])?;
    let error = standard_type(source, &["core", "fmt", "Error"])?;
    let result = l::result_schema::identify(source)?.ok_or(FORMAT)?;
    let unit = &fmt.signature["output"]["Untagged"]["Adt"]["generics"]["types"][0];
    nominals::unit(source, unit)?;
    let output = adt(result.def_id, None, &[unit, &adt(error.def_id, None, &[])]);
    let signature = |receiver: &Value, generic: bool| {
        let region = |i: usize| {
            if generic {
                json!({"Var":{"Bound":[0,i]}})
            } else {
                json!({"Var":{"Free":i}})
            }
        };
        let mut writer = adt(formatter.def_id, None, &[]);
        writer["Untagged"]["Adt"]["generics"]["regions"] = json!([region(2)]);
        let borrowed = json!({"Untagged":{"Ref":[region(1),writer,"Mut"]}});
        nominals::signature(&[&shared(region(0), receiver), &borrowed], &output)
    };
    let mut fmt_params = nominals::binders(false);
    let region = |i: usize, variance: &str| json!({"index":i,"name":null,"variance":variance,"mutability":"Unknown","late_bound":true});
    fmt_params["regions"] = json!([
        region(0, "Covariant"),
        region(1, "Covariant"),
        region(2, "Invariant")
    ]);
    fmt_params["outlives"] = json!([bind(json!([{"Var":{"Free":2}},{"Var":{"Free":1}}]))]);
    if formatter.kind != "Opaque"
        || formatter.item_meta.diagnostic_item != "Formatter"
        || error.kind != json!({"Struct":[]})
        || json!(fmt.generics) != fmt_params
        || fmt.signature != signature(word, false)
        || display.details["methods"][0]["skip_binder"]["signature"] != signature(&t, true)
    {
        return Err(FORMAT.into());
    }
    Ok(())
}
