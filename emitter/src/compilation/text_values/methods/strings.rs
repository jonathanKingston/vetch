//! Standard immutable String operations and the two distinct PartialEq
//! dispatches. Authenticate the primitive implementation even when Charon
//! reports a blanket reference adapter or a reused default ne method.
use super::*;
use crate::scalar_core::owned_text::{bytes, prefix};

const METHOD: &str = "invalid standard text method";
const EQUALITY: &str = "invalid standard string comparison";

fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
fn late(i: usize) -> Value {
    json!({"Var":{"Bound":[0,i]}})
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn regions(mut generics: Value, rs: Value) -> Value {
    generics["regions"] = rs;
    generics
}
fn inputs_valid(g: &Value, count: usize, base: Value) -> bool {
    let r = &g["regions"];
    r.as_array().is_some_and(|r| r.len() == count) && *g == regions(base, r.clone())
}
fn params(count: usize) -> Value {
    let mut p = nominals::binders(false);
    p["regions"] = Value::Array(
        (0..count)
            .map(|i| {
                let mut r = nominals::binders(true)["regions"][0].clone();
                r["index"] = json!(i);
                r
            })
            .collect(),
    );
    p
}

fn concrete<'s>(
    source: &'s l::Source,
    implementation_id: usize,
    prefix: &[&str],
    head: &Value,
    name: &str,
    scope: &Value,
) -> Result<&'s l::Declaration> {
    let mut parts = path(prefix);
    let empty = nominals::binders(false);
    parts.push(implementation(
        implementation_id,
        empty.clone(),
        head.clone(),
    ));
    let target = implementation_target(source, implementation_id, &parts, head, &empty)?;
    let index = id(&target["id"])?;
    let n = scope["regions"].as_array().ok_or(METHOD)?.len();
    let args_out = regions(args(&[]), Value::Array((0..n).map(late).collect()));
    parts.push(ident(name));
    let d = declaration(source, index, &parts)?;
    if target != &json!({"id":index,"generics":args_out})
        || json!(d.generics) != *scope
        || d.src != trait_source(implementation_id, &args(&[]), head)
    {
        return Err(METHOD.into());
    }
    Ok(d)
}

pub(in crate::compilation::text_values) fn operation(
    source: &l::Source,
    d: &l::Declaration,
    g: &Value,
    view: &Value,
    string: &Value,
    name: &str,
) -> Result<()> {
    if !inputs_valid(g, 1, args(&[])) {
        return Err(METHOD.into());
    }
    let module = if name == "to_owned" { "str" } else { "string" };
    let [_, _, l::PathPart::Other(owner), _] = d.item_meta.name.as_slice() else {
        return Err(METHOD.into());
    };
    declaration(
        source,
        d.def_id,
        &[ident("alloc"), ident(module), owner.clone(), ident(name)],
    )?;
    match name {
        "to_owned" => bytes::check_to_owned(source, d, view, string),
        "add" => prefix::check_add(source, d, string, view),
        "clone" | "deref" => {
            let mut scope = params(1);
            let (head, output) = if name == "clone" {
                let clone =
                    standard_trait(source, &["core", "clone", "Clone"], "clone", json!("Clone"))?;
                (bound(clone.def_id, &[string]), string.clone())
            } else {
                let deref = standard_trait(
                    source,
                    &["core", "ops", "deref", "Deref"],
                    "deref",
                    json!("Deref"),
                )?;
                scope["regions"][0]["variance"] = json!("Invariant");
                (bound(deref.def_id, &[string, view]), shared(free(0), view))
            };
            let imp = id(&d.src["TraitImpl"]["impl_ref"]["id"])?;
            let target = concrete(source, imp, &["alloc", "string"], &head, name, &scope)?;
            if d.def_id != target.def_id
                || d.signature != nominals::signature(&[&shared(free(0), string)], &output)
            {
                return Err(METHOD.into());
            }
            Ok(())
        }
        _ => Err(METHOD.into()),
    }
}

fn reference_adapter(
    source: &l::Source,
    d: &l::Declaration,
    trait_id: usize,
    slot: usize,
) -> Result<()> {
    let imp = id(&d.src["TraitImpl"]["impl_ref"]["id"])?;
    let actual = json!(d.generics);
    let span = &actual["trait_clauses"][0]["span"];
    let var = |depth: usize, n: usize| json!({"Untagged":{"TypeVar":{"Bound":[depth,n]}}});
    let lifetime = |depth: usize, n: usize| json!({"Var":{"Bound":[depth,n]}});
    let shape = |abstracted: bool| {
        let mut scope = nominals::binders(false);
        let mut rs = Vec::new();
        for i in 0..2 {
            rs.push(json!({"index":i,"name":null,"variance":"Unknown","mutability":"Unknown","late_bound":false}));
        }
        let field = |n| if abstracted { var(1, n) } else { tyvar(n) };
        let lifetime = |n| if abstracted { lifetime(1, n) } else { free(n) };
        scope["regions"] = json!(rs);
        scope["types"] = json!([variable(0, "A", "Unknown"), variable(1, "B", "Unknown")]);
        scope["trait_clauses"] = json!([clause(
            span,
            "WhereClauseOnImpl",
            bound(trait_id, &[&field(0), &field(1)])
        )]);
        scope["outlives"] = json!([
            bind(json!([{"Llo":field(0)},lifetime(1)])),
            bind(json!([{"Llo":field(1)},lifetime(0)]))
        ]);
        scope
    };
    let owner_head = bound(
        trait_id,
        &[&shared(late(1), &var(0, 0)), &shared(late(0), &var(0, 1))],
    );
    let mut parts = path(&["core", "cmp", "impls"]);
    parts.push(implementation(imp, shape(true), owner_head));
    let a = shared(free(1), &tyvar(0));
    let b = shared(free(0), &tyvar(1));
    let head = bound(trait_id, &[&a, &b]);
    let mut scope = shape(false);
    implementation_target(source, imp, &parts, &head, &scope)?;
    parts.push(ident(if slot == 0 { "eq" } else { "ne" }));
    declaration(source, d.def_id, &parts)?;
    let mut impl_args = regions(args(&[&tyvar(0), &tyvar(1)]), json!([free(0), free(1)]));
    impl_args["trait_refs"] = json!([trait_arg(
        json!({"Clause":[{"Free":0},{"regions":[]}]}),
        &bound(trait_id, &[&tyvar(0), &tyvar(1)])
    )]);
    let mut src = trait_source(imp, &impl_args, &head);
    src["TraitImpl"]["item_id"] = json!(slot);
    impl_args["regions"] = json!([free(0), free(1), late(0), late(1)]);
    scope["regions"]
        .as_array_mut()
        .unwrap()
        .extend_from_slice(&params(4)["regions"].as_array().unwrap()[2..]);
    scope["outlives"] = json!([
        bind(json!([free(1), free(2)])),
        scope["outlives"][0],
        bind(json!([free(0), free(3)])),
        scope["outlives"][1]
    ]);
    let entry = &source.translated.trait_impls.as_ref().ok_or(EQUALITY)?[imp]["methods"][slot];
    if d.src != src
        || actual != scope
        || d.signature
            != nominals::signature(&[&shared(free(2), &a), &shared(free(3), &b)], &boolean())
        || *entry
            != json!({"kind":{"TraitMethod":[trait_id,slot]},"params":params(2),"skip_binder":{"id":d.def_id,"generics":impl_args}})
    {
        return Err(EQUALITY.into());
    }
    Ok(())
}

fn default_ne(source: &l::Source, d: &l::Declaration, trait_id: usize) -> Result<()> {
    let parts = path(&["core", "cmp", "PartialEq", "ne"]);
    let head = bound(trait_id, &[&tyvar(0), &tyvar(1)]);
    let actual = json!(d.generics);
    let mut scope = params(2);
    scope["types"] = json!([
        variable(0, "Self", "Unknown"),
        variable(1, "Rhs", "Unknown")
    ]);
    scope["trait_clauses"] = json!([clause(
        &actual["trait_clauses"][0]["span"],
        "TraitSelf",
        head.clone()
    )]);
    scope["outlives"] = json!([
        bind(json!([{"Llo":tyvar(0)},free(0)])),
        bind(json!([{"Llo":tyvar(1)},free(1)]))
    ]);
    if !foreign(&d.item_meta, &parts)
        || !indexed(source, json!({"Fun":d.def_id}), &parts)
        || d.item_meta.diagnostic_item != "cmp_partialeq_ne"
        || d.body != "Opaque"
        || actual != scope
        || d.src != json!({"TraitDefault":{"trait_ref":head,"item_id":1}})
        || d.signature
            != nominals::signature(
                &[&shared(free(0), &tyvar(0)), &shared(free(1), &tyvar(1))],
                &boolean(),
            )
    {
        return Err(EQUALITY.into());
    }
    Ok(())
}

fn comparison(source: &l::Source, name: &str) -> Result<(usize, usize)> {
    let trait_ = standard_trait(
        source,
        &["core", "cmp", "PartialEq"],
        "eq",
        json!("PartialEq"),
    )?;
    let slot = usize::from(name == "ne");
    let tid = trait_.def_id;
    let method = &trait_.details["methods"][slot];
    if method["kind"] != json!({"TraitMethod":[tid,slot]})
        || method["skip_binder"]["name"] != name
        || method["skip_binder"]["signature"]
            != nominals::signature(
                &[&shared(late(0), &tyvar(0)), &shared(late(1), &tyvar(1))],
                &boolean(),
            )
    {
        return Err(EQUALITY.into());
    }
    Ok((tid, slot))
}

/// String and &str use two different foreign implementations, each with
/// its own explicit eq and ne method and an early-bound view lifetime.
pub(in crate::compilation::text_values) fn mixed_equality(
    source: &l::Source,
    d: &l::Declaration,
    g: &Value,
    view: &Value,
    string: &Value,
    borrowed_left: bool,
    name: &str,
) -> Result<()> {
    let (tid, slot) = comparison(source, name)?;
    let imp = id(&d.src["TraitImpl"]["impl_ref"]["id"])?;
    let mut scope = params(1);
    scope["regions"][0]["variance"] = json!("Unknown");
    scope["regions"][0]["late_bound"] = json!(false);
    let pair = |r| {
        let view = shared(r, view);
        if borrowed_left {
            [view, string.clone()]
        } else {
            [string.clone(), view]
        }
    };
    let trait_head = |[a, b]: [Value; 2]| bound(tid, &[&a, &b]);
    let mut parts = path(&["alloc", "string"]);
    parts.push(implementation(
        imp,
        scope.clone(),
        trait_head(pair(late(0))),
    ));
    let [a, b] = pair(free(0));
    let head = bound(tid, &[&a, &b]);
    implementation_target(source, imp, &parts, &head, &scope)?;
    parts.push(ident(name));
    declaration(source, d.def_id, &parts)?;
    let mut expected = params(3);
    expected["regions"][0] = scope["regions"][0].clone();
    expected["outlives"] = json!([bind(json!([
        free(0),
        free(if borrowed_left { 1 } else { 2 })
    ]))]);
    let mut src = trait_source(imp, &regions(args(&[]), json!([free(0)])), &head);
    src["TraitImpl"]["item_id"] = json!(slot);
    let target = &source.translated.trait_impls.as_ref().ok_or(EQUALITY)?[imp]["methods"][slot];
    let payload = regions(args(&[]), json!([free(0), late(0), late(1)]));
    if !inputs_valid(g, 3, args(&[]))
        || d.src != src
        || json!(d.generics) != expected
        || d.signature
            != nominals::signature(&[&shared(free(1), &a), &shared(free(2), &b)], &boolean())
        || *target
            != json!({"kind":{"TraitMethod":[tid,slot]},"params":params(2),
            "skip_binder":{"id":d.def_id,"generics":payload}})
    {
        return Err(EQUALITY.into());
    }
    Ok(())
}

pub(in crate::compilation::text_values) fn equality(
    source: &l::Source,
    d: &l::Declaration,
    g: &Value,
    ty: &Value,
    borrowed: bool,
    name: &str,
) -> Result<()> {
    let (tid, slot) = comparison(source, name)?;
    let head = bound(tid, &[ty, ty]);
    let direct = !borrowed && slot == 0;
    let imp = if direct {
        id(&d.src["TraitImpl"]["impl_ref"]["id"])?
    } else {
        id(&g["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"])?
    };
    let prefix: &[&str] = if borrowed {
        &["core", "str", "traits"]
    } else {
        &["alloc", "string"]
    };
    let eq = concrete(source, imp, prefix, &head, "eq", &params(2))?;
    if eq.signature
        != nominals::signature(&[&shared(free(0), ty), &shared(free(1), ty)], &boolean())
    {
        return Err(EQUALITY.into());
    }
    let mut expected = args(&[ty, ty]);
    expected["trait_refs"] = json!([trait_arg(
        json!({"TraitImpl":{"id":imp,"generics":args(&[])}}),
        &head
    )]);
    if !inputs_valid(
        g,
        if borrowed { 4 } else { 2 },
        if direct { args(&[]) } else { expected.clone() },
    ) {
        return Err(EQUALITY.into());
    }
    if slot == 1 {
        let target = &source.translated.trait_impls.as_ref().ok_or(EQUALITY)?[imp]["methods"][1];
        let reused = nominals::function(source, id(&target["skip_binder"]["id"])?)?;
        expected["regions"] = json!([late(0), late(1)]);
        if *target
            != json!({"kind":{"TraitMethod":[tid,1]},"params":params(2),
            "skip_binder":{"id":reused.def_id,"generics":expected}})
            || (!borrowed && d.def_id != reused.def_id)
        {
            return Err(EQUALITY.into());
        }
        default_ne(source, reused, tid)?;
    } else if direct && eq.def_id != d.def_id {
        return Err(EQUALITY.into());
    }
    if borrowed {
        reference_adapter(source, d, tid, slot)?;
    }
    Ok(())
}
