//! Specialize closed, host-free local generic calls before shared Core
//! discovery. The ordinary decoder still validates the original envelope,
//! and only the checked monomorphic result reaches the existing lowerer.
mod closures;
pub(crate) use closures::check_text_option;
pub(crate) mod local_loans;
#[path = "monomorphise.rs"]
mod monomorphise;
mod readonly;
mod traits;
use crate::llbc;
use monomorphise::{Arguments, empty_generics, generic, local, mentions, substitute};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;

/// A closure's RustCall argument pack is not a user payload tuple. Only
/// route an actual call to a local closure body here. Conversion still
/// checks the full state, impl, signature, capture and argument evidence.
pub(crate) fn closure_argument(t: &llbc::Translated, d: &llbc::Declaration, id: usize) -> bool {
    let Some(statements) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    statements.iter().any(|s| {
        let call = &s["kind"]["Call"]["call"];
        if call["args"][1]["Move"]["kind"]["Local"] != id {
            return false;
        }
        let Ok(target) = index(&call["func"]["Regular"]["kind"]["Fun"]) else {
            return false;
        };
        let Some(Some(method)) = t.fun_decls.get(target) else {
            return false;
        };
        let receiver = &method.src["TraitImpl"]["trait_ref"]["generics"]["types"][0];
        let Ok(state) = index(&receiver["Untagged"]["Adt"]["id"]) else {
            return false;
        };
        method.item_meta.is_local
            && method.signature["abi"] == "RustCall"
            && t.type_decls
                .get(state)
                .and_then(Option::as_ref)
                .is_some_and(|def| {
                    def.item_meta.is_local
                        && def.src["Closure"]["info"]["closure_body"]["id"] == target
                })
    })
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|id| usize::try_from(id).ok())
        .ok_or_else(|| "invalid specialization identity".into())
}

fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "missing specialization metadata".into())
}

fn keys(value: &Value, keys: &[&str]) -> bool {
    value
        .as_object()
        .is_some_and(|map| map.len() == keys.len() && keys.iter().all(|k| map.contains_key(*k)))
}

fn checked_item(decl: &Value) -> Result<()> {
    let meta = &decl["item_meta"];
    if !local(decl)
        || meta["opacity"] != "Transparent"
        || meta["has_errors"] != false
        || !meta["lang_item"].is_null()
        || !meta["diagnostic_item"].is_null()
    {
        return Err(
            "specialization requires transparent local items without compiler hooks".into(),
        );
    }
    Ok(())
}

pub(crate) fn direct_calls(node: &Value, pending: &mut Vec<usize>) {
    if let Some(f) = node.get("func")
        && let Ok(id) = index(&f["Regular"]["kind"]["Fun"])
    {
        pending.push(id);
    }
    match node {
        Value::Object(m) => m.values().for_each(|v| direct_calls(v, pending)),
        Value::Array(v) => v.iter().for_each(|v| direct_calls(v, pending)),
        _ => {}
    }
}

// The presence of an unrelated generic declaration must not redirect a
// nongeneric root to this narrower source admission path.
fn targets(source: &llbc::Source, roots: &[String]) -> (bool, BTreeSet<usize>) {
    let local: BTreeMap<_, _> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| f.item_meta.is_local && !f.item_meta.is_extern)
        .map(|f| (f.def_id, f))
        .collect();
    let polymorphic = |d: &llbc::Declaration| {
        ["types", "trait_clauses", "const_generics"]
            .iter()
            .any(|k| d.generics.get(*k).is_some_and(|v| !v.is_empty()))
    };
    let states: BTreeSet<_> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|d| d.src.get("Closure").is_some())
        .map(|d| d.def_id)
        .collect();
    let mut closures = BTreeSet::new();
    if states.is_empty() && !local.values().any(|d| polymorphic(d)) {
        return (false, closures);
    }
    let mut pending: Vec<_> = local
        .values()
        .filter(|f| {
            f.src == "Normal"
                && f.item_meta
                    .name
                    .last()
                    .and_then(llbc::PathPart::ident)
                    .is_some_and(|n| roots.iter().any(|root| root == n))
        })
        .map(|d| d.def_id)
        .collect();
    let mut visited = BTreeSet::new();
    let mut generic = false;
    while let Some(id) = pending.pop() {
        if visited.insert(id)
            && let Some(decl) = local.get(&id)
        {
            generic |= polymorphic(decl);
            if !states.is_empty()
                && decl.src == "Normal"
                && decl.body["Structured"]["locals"]["locals"]
                    .as_array()
                    .is_some_and(|locals| {
                        locals.iter().any(|l| {
                            index(&l["ty"]["Untagged"]["Adt"]["id"])
                                .is_ok_and(|state| states.contains(&state))
                        })
                    })
            {
                closures.insert(id);
            }
            direct_calls(&decl.body, &mut pending);
        }
    }
    (generic, closures)
}

fn check_slots(t: &Value) -> Result<()> {
    // Reject duplicate, sparse-forged and oversized identities *before*
    // the shared bounded pass indexes or allocates fresh declarations.
    for table in ["fun_decls", "type_decls", "trait_decls", "trait_impls"] {
        for (id, item) in array(&t[table])?.iter().enumerate() {
            if !item.is_null() && item["def_id"] != id {
                return Err(format!("noncanonical {table} identity"));
            }
        }
    }
    Ok(())
}

pub(crate) fn specialize_procedures(t: &mut Value) -> Result<()> {
    check_slots(t)?;
    monomorphise::run(t)
}

pub(super) fn prepare(
    source: llbc::Source,
    input: &[u8],
    roots: &[String],
) -> Result<llbc::Source> {
    // Do not reinterpret ordinary nongeneric crates, host intrinsics or
    // methods merely because they carry lifetime arguments.
    let (generic_calls, owners) = targets(&source, roots);
    if !generic_calls && owners.is_empty() {
        return Ok(source);
    }
    let mut doc: llbc::wire::File = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    let t = &mut doc.translated;
    check_slots(t)?;
    let mut public = BTreeSet::new();
    for root in roots {
        let matches: Vec<_> = array(&t["fun_decls"])?
            .iter()
            .filter(|d| {
                local(d)
                    && d["src"] == "Normal"
                    && d["item_meta"]["name"]
                        .as_array()
                        .and_then(|n| n.last())
                        .is_some_and(|part| part["Ident"][0] == root.as_str())
            })
            .collect();
        let [decl] = matches.as_slice() else {
            return Err("LLBC root must resolve uniquely".into());
        };
        if generic(decl) || decl["item_meta"]["attr_info"]["public"] != true {
            return Err("generic units require public monomorphic roots".into());
        }
        public.insert(index(&decl["def_id"])?);
    }
    if !owners.is_empty() {
        closures::lower(t, &owners)?;
        let converted = llbc::Source::try_from(doc).map_err(|e| format!("converted LLBC: {e}"))?;
        if generic_calls && targets(&converted, roots).0 {
            return Err("unresolved generic call in closure unit".into());
        }
        return Ok(converted);
    }
    if generic_calls {
        traits::validate(t)?;
        monomorphise::run(t)?;
        readonly::lower(t, &public)?;
    }
    llbc::Source::try_from(doc).map_err(|err| format!("specialized LLBC: {err}"))
}
