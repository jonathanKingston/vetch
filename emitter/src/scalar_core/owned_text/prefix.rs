//! Checked, content-only string expressions for the shared LLBC frontend.
//!
//! Build `Plan` from the same structured body and raw declaration used
//! for lowering. `method(call)` checks exact Pattern/StrSearcher identities,
//! instantiation and payload access. `origin(call)` identifies the owner,
//! optional field and temporaries of an adjacent literal strip. Neither
//! lookup alone authorizes erasing a borrow or a cleanup.
//!
//! The local String path combines this with `Owners` and `view::Plan`.
//! For projected owners the enclosing storage plan must establish that
//! the selected field remains initialized, disjoint from other moves and
//! unchanged until the last derived view use. It must account for both
//! normal and unwind drops of partially moved products. No projected move
//! or vector mutation is authorized here.
use super::{Result, adt, arguments, l, named, parameters, tag};
use crate::scalar_core::wire_views;
use serde_json::{Value, json};
use std::collections::BTreeMap;
#[cfg(test)]
mod aeneas;
mod lower;
mod method;
pub(crate) use method::check_add;
mod owners;
pub(crate) mod search;
pub(crate) use owners::Owners;
mod plan;
pub(crate) use plan::Plan;

const DECL: &str = "expected the standard str method and &str Pattern implementation";
const CALL: &str = "expected the exact literal str pattern instantiation";
const FLOW: &str = "expected a scoped, immediately matched optional text view";

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub(crate) enum Method {
    Search(core_ir::TextSearch),
    Prefix,
    Suffix,
    Split,
    Replace,
    Add,
    New,
}
#[derive(Debug)]
pub(crate) struct Target<C = CopyEvidence> {
    pub(super) method: Method,
    string: l::Id,
    pattern: l::Id,
    implementation: l::Id,
    searcher: l::Id,
    reverse: Option<(l::Id, l::Id)>,
    copy: C,
}

// Ordinary pattern plans can project a copied &str. A separate direct
// replace call with only moves cannot supply such a witness to a plan.
#[derive(Debug)]
pub(crate) struct CopyEvidence {
    trait_id: l::Id,
    implementation: l::Id,
}
fn shared(region: &Value, ty: &Value) -> Value {
    tag(json!({"Ref":[region,ty,"Shared"]}))
}
fn reference(id: l::Id, ty: &Value) -> Value {
    json!({"id":id,"generics":arguments(json!([]),json!([ty]))})
}
fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
fn params(name: Value) -> Value {
    parameters(
        json!([{"index":0,"name":name,"variance":"Unknown","mutability":"Unknown","late_bound":false}]),
    )
}
fn bound(i: usize) -> Value {
    json!({"Var":{"Bound":[i,0]}})
}
fn late() -> Value {
    parameters(
        json!([{"index":0,"name":null,"variance":"Invariant","mutability":"Unknown","late_bound":true}]),
    )
}

fn unique<T>(mut iter: impl Iterator<Item = T>) -> Result<T> {
    let first = iter.next().ok_or(DECL)?;
    if iter.next().is_some() {
        return Err(DECL.into());
    }
    Ok(first)
}

pub(crate) fn identify(
    source: &l::Source,
    string: l::Id,
    owned: l::Id,
    unit: Option<l::Id>,
) -> BTreeMap<l::Id, Result<Target>> {
    let mut methods = BTreeMap::new();
    for (package, module, name, kind) in [
        ("core", "str", "strip_prefix", Method::Prefix),
        ("core", "str", "strip_suffix", Method::Suffix),
        ("core", "str", "split_once", Method::Split),
        ("alloc", "str", "replace", Method::Replace),
        ("alloc", "string", "add", Method::Add),
        ("alloc", "string", "new", Method::New),
    ] {
        let candidates:Vec<_>=source.translated.fun_decls.iter().flatten()
            .filter(|d|matches!(d.item_meta.name.as_slice(),[a,b,_,m] if a.ident()==Some(package)&&b.ident()==Some(module)&&m.ident()==Some(name)))
            .collect();
        for &d in &candidates {
            let result = if candidates.len() == 1 {
                check(source, d, kind, string, owned, unit)
            } else {
                Err(DECL.into())
            };
            methods.insert(d.def_id, result);
        }
    }
    methods
}

fn implementation<'a>(
    source: &'a l::Source,
    expected: &Value,
    is_unsafe: bool,
) -> Result<(l::Id, &'a Value)> {
    let implementations = source.translated.trait_impls.as_deref().ok_or(DECL)?;

    let entry = unique(
        implementations
            .iter()
            .filter(|m| m["impl_trait"] == *expected),
    )?;
    let id = usize::try_from(entry["def_id"].as_u64().ok_or(DECL)?).map_err(|_| DECL)?;
    let meta = &entry["item_meta"];
    if entry["src"] != "Normal"
        || entry["is_unsafe"] != is_unsafe
        || entry["is_negative"] != false
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["opacity"] != "Foreign"
        || implementations.iter().filter(|m| m["def_id"] == id).count() != 1
    {
        return Err(DECL.into());
    }
    Ok((id, entry))
}

fn check(
    source: &l::Source,
    d: &l::Declaration,
    kind: Method,
    string: l::Id,
    owned: l::Id,
    unit: Option<l::Id>,
) -> Result<Target> {
    let traits = || source.translated.trait_decls.iter().flatten();
    let generic = tag(json!({"TypeVar":{"Free":0}}));
    let copy = unique(traits().filter(|t| {
        named(&t.item_meta, &["core", "marker", "Copy"])
            && t.item_meta.lang_item.as_deref() == Some("Copy")
            && t.details.get("src") == Some(&json!("Normal"))
            && t.details.get("is_auto") == Some(&json!(false))
            && t.details.get("is_unsafe") == Some(&json!(false))
    }))?;
    let (copy_impl, copy_entry) = implementation(
        source,
        &reference(copy.def_id, &shared(&free(0), &generic)),
        false,
    )?;
    let mut copy_params = params(Value::Null);
    copy_params["types"] = json!([{"index":0,"name":"T","variance":"Unknown"}]);
    copy_params["outlives"] =
        json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":generic},free(0)]}]);
    if copy_entry["generics"] != copy_params
        || copy_entry["methods"] != json!([])
        || traits().filter(|t| t.def_id == copy.def_id).count() != 1
    {
        return Err(DECL.into());
    }

    let copy = CopyEvidence {
        trait_id: copy.def_id,
        implementation: copy_impl,
    };
    method_target(source, d, kind, string, Some(owned), unit, copy)
}

/// The caller has checked an adjacent move-only pattern and replacement.
/// Authenticate the method and &str implementation without authorizing a
/// Copy projection or a general pattern plan.
pub(crate) fn direct_replace(
    source: &l::Source,
    target: &l::FunctionRef,
    string: l::Id,
    owned: l::Id,
    limit: u64,
) -> Result<()> {
    let d=unique(source.translated.fun_decls.iter().flatten().filter(|d|
        matches!(d.item_meta.name.as_slice(),[a,b,_,m] if a.ident()==Some("alloc")&&b.ident()==Some("str")&&m.ident()==Some("replace"))))?;
    let l::FunctionKind::Fun(id) = target.kind;
    if id != d.def_id {
        return Err(DECL.into());
    }
    method_target(source, d, Method::Replace, string, Some(owned), None, ())?
        .check_args(target, limit)
}

fn method_target<C>(
    source: &l::Source,
    d: &l::Declaration,
    kind: Method,
    string: l::Id,
    owned: Option<l::Id>,
    unit: Option<l::Id>,
    copy: C,
) -> Result<Target<C>> {
    let view = adt(string, Some("Str"));
    let input = shared(&free(0), &view);
    let traits = || source.translated.trait_decls.iter().flatten();
    let pattern =
        unique(traits().filter(|t| named(&t.item_meta, &["core", "str", "pattern", "Pattern"])))?;
    let mut trait_params = parameters(json!([]));
    trait_params["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"}]);
    let details = json!(pattern.details);
    if details["src"] != "Normal"
        || details["is_auto"] != false
        || details["is_unsafe"] != true
        || details["generics"] != trait_params
        || pattern.item_meta.opacity != "Foreign"
        || details["impl_restriction"] != "Unrestricted"
        || traits().filter(|t| t.def_id == pattern.def_id).count() != 1
    {
        return Err(DECL.into());
    }
    let pattern = pattern.def_id;
    let target = reference(pattern, &input);
    let (id, entry) = implementation(source, &target, true)?;
    let binder = params(json!("'b"));
    let path = json!([{"Ident":["core",0]},{"Ident":["str",0]},{"Ident":["pattern",0]},
        {"Impl":{"Trait":{"impl_id":id,"is_negative":false,"impl_trait":tag(json!({
        "params":binder,"skip_binder":reference(pattern,&shared(&bound(0),&view)),"kind":"TraitImplBlock"}))}}}]);
    let method_id = entry["methods"][0]["skip_binder"]["id"]
        .as_u64()
        .ok_or(DECL)?;
    let method = unique(
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|m| m.def_id as u64 == method_id),
    )?;
    let searcher = unique(
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|t| named(&t.item_meta, &["core", "str", "pattern", "StrSearcher"])),
    )?;
    let lifetimes = ["'a","'b"].into_iter().enumerate().map(|(index,name)|json!({
        "index":index,"name":name,"variance":"Covariant","mutability":"Shared","late_bound":false
    })).collect::<Vec<_>>();
    if searcher.kind != "Opaque"
        || searcher.src != "Normal"
        || searcher.item_meta.opacity != "Foreign"
        || json!(searcher.generics) != parameters(json!(lifetimes))
        || searcher.ptr_metadata != "None"
    {
        return Err(DECL.into());
    }
    let mut output = adt(searcher.def_id, None);
    output["Untagged"]["Adt"]["generics"]["regions"] = json!([free(1), free(0)]);
    let mut associated = output.clone();
    associated["Untagged"]["Adt"]["generics"]["regions"] = json!([bound(0), free(0)]);
    if entry["generics"] != binder
        || entry["item_meta"]["name"] != path
        || entry["consts"] != json!([])
        || entry["implied_trait_refs"] != json!([])
        || entry["vtable"] != "NotDynCompatible"
        || entry["types"].as_array().is_none_or(|a| a.len() != 1)
        || entry["types"][0]["params"] != params(json!("'a"))
        || entry["types"][0]["kind"] != json!({"TraitType":[pattern,0]})
        || entry["types"][0]["skip_binder"]["value"] != associated
        || entry["methods"]
            != json!([{"params":late(),"skip_binder":{"id":method_id,"generics":
            arguments(json!([free(0),bound(0)]),json!([]))},"kind":{"TraitMethod":[pattern,0]}},null,null,null,null,null,null])
        || method.item_meta.is_local
        || method.item_meta.is_extern
        || method.body != "Opaque"
        || method.item_meta.name.last().and_then(l::PathPart::ident) != Some("into_searcher")
        || method.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":arguments(json!([free(0)]),json!([]))},
            "trait_ref":target,"item_id":0,"reuses_default":false}})
        || method.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[input,shared(&free(1),&view)],"output":output})
    {
        return Err(DECL.into());
    }

    let mut witness = Target {
        method: kind,
        string,
        pattern,
        implementation: id,
        searcher: searcher.def_id,
        reverse: None,
        copy,
    };
    witness.check_declaration(source, d, owned, unit)?;
    Ok(witness)
}
