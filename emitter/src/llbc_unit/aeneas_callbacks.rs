//! Explicit defunctionalization sites for a proof-only Aeneas extraction.
//! A token names a declaration or an ordered factory site in this input.
//! It is never a browser handle.
//! Only the resolver's named-item casts and their single-use transfers are
//! permitted to change. Preserve argument, region and cleanup evidence in the
//! original live input. No production emitter accepts the projected document.
use super::*;
use serde_json::{Value, json};
#[cfg(test)]
use std::{env, fs, path::PathBuf};

const REFUSE: &str = "callback projection differs from the checked live transfer";

pub(crate) fn projection(original: &Value, bindings: &[u8]) -> Result<Value> {
    let source: l::Source = serde_json::from_value(original.clone()).map_err(|e| e.to_string())?;
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
    {
        return Err(REFUSE.into());
    }
    let callbacks = crate::llbc_callback_targets::resolve(&source, bindings)?;
    let hosts = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let records = source_records(&source, source.translated.pointer_width()?, &hosts, true)?;
    let functions = &source.translated.fun_decls;
    let get = |id: usize| {
        functions
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| d.def_id == id)
            .ok_or(REFUSE)
    };
    let root = get(callbacks.state_export)?;
    let plan =
        vectors::external_remove::fixed::registration::check(&source, root, &records, &callbacks)?;
    if plan.registrations.len() != callbacks.sites.len() {
        return Err(REFUSE.into());
    }
    let edits = transfer_edits(original, &source, &callbacks, Prototypes::Listener)?;
    let mut sites = Vec::new();
    for (site, registration) in callbacks.sites.iter().zip(&plan.registrations) {
        let target = get(site.target)?;
        let code = u32::try_from(site.target).map_err(|_| REFUSE)?;
        if registration.target != site.target || registration.host != site.host {
            return Err(REFUSE.into());
        }
        let path = target
            .item_meta
            .name
            .iter()
            .map(|part| part.ident().ok_or(REFUSE))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        sites.push(
            json!({"target":code,"name":path,"kind":registration.attach.text,
            "factory":registration.attach.receiver.is_some()}),
        );
    }
    Ok(json!({"edits":edits,"sites":sites,"focus":plan.initial.selector,"root":plan.selector}))
}

// DOM requires a single listener signature. Distinct named factories may
// have distinct signatures, but every hop must agree with its own factory.
// The original typed resolver and registration validator run first.
#[derive(Clone, Copy)]
enum Prototypes {
    Listener,
    PerFactory,
}

fn transfer_edits(
    original: &Value,
    source: &l::Source,
    callbacks: &l::callback_routes::Callbacks,
    prototypes: Prototypes,
) -> Result<BTreeMap<String, Value>> {
    let functions = &source.translated.fun_decls;
    let get = |id: usize| {
        functions
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| d.def_id == id)
            .ok_or(REFUSE)
    };
    let selected: BTreeSet<_> = original["translated"]["ordered_decls"]
        .as_array()
        .ok_or(REFUSE)?
        .iter()
        .filter_map(|d| d["Fun"]["NonRec"].as_u64())
        .collect();
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let mut edits = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    for (ordinal, site) in callbacks.sites.iter().enumerate() {
        let target = get(site.target)?;
        let code = u32::try_from(site.target).map_err(|_| REFUSE)?;
        if !selected.contains(&u64::from(code)) || target.body.get("Structured").is_none() {
            return Err(REFUSE.into());
        }
        let key = match prototypes {
            Prototypes::Listener => None,
            Prototypes::PerFactory => Some(site.host),
        };
        // A pure model may combine two registrations of the same target
        // into one call. The factory token denotes the *occurrence*. Its
        // target and actual handler identity come from the original route.
        let token = match prototypes {
            Prototypes::Listener => code,
            Prototypes::PerFactory => u32::try_from(ordinal).map_err(|_| REFUSE)?,
        };
        let signature = signatures.entry(key).or_insert(None);
        for edge in &site.transfers {
            let caller = edge.caller;
            let callee = edge.callee;
            get(caller)?;
            get(callee)?;
            if !selected.contains(&(caller as u64)) || !selected.contains(&(callee as u64)) {
                return Err(REFUSE.into());
            }
            let body = format!("/translated/fun_decls/{caller}/Ok/body/Structured");
            let local = |n| format!("{body}/locals/locals/{n}/ty");
            let assign = format!("{body}/body/statements/{}/kind/Assign", edge.assignment);
            let moved = format!(
                "{body}/body/statements/{}/kind/Call/call/args/{}/Move/ty",
                edge.assignment + 1,
                edge.argument
            );
            let input = format!(
                "/translated/fun_decls/{callee}/Ok/signature/inputs/{}",
                edge.argument
            );
            let mut pointers = vec![
                local(edge.temporary),
                format!("{assign}/0/ty"),
                moved,
                input,
            ];
            if let Some(formal) = edge.input {
                let copy = format!("{assign}/1/Use/0/Copy");
                let evidence = format!("{copy}/1/Untagged");
                let ty = "/trait_decl_ref/generics/types/0";
                pointers.extend([
                    local(formal),
                    format!("{copy}/0/ty"),
                    format!("{evidence}{ty}"),
                    format!(
                        "{evidence}/kind/BuiltinOrAuto/parent_trait_refs/0/skip_binder/Untagged{ty}"
                    ),
                ]);
            } else {
                let key = format!("{assign}/1");
                let old = original.pointer(&key).ok_or(REFUSE)?;
                if old["UnaryOp"][1]["Const"]["Untagged"]["kind"]["FnDef"]["kind"]["Fun"] != code
                    || edits.contains_key(&key)
                {
                    return Err(REFUSE.into());
                }
                let new = json!({"Use":[{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",token.to_string()]}},"ty":word}}},"Yes"]});
                edits.insert(key, json!([old, new]));
            }
            for key in pointers {
                let old = original.pointer(&key).ok_or(REFUSE)?;
                if old["Untagged"].get("FnPtr").is_none() || old != *signature.get_or_insert(old) {
                    return Err(REFUSE.into());
                }
                edits.insert(key, json!([old, word]));
            }
        }
    }
    Ok(edits)
}

#[test]
#[ignore = "requires real selected Charon, full host bindings and an isolated projection path"]
fn checked_named_extraction() {
    let read = |key| fs::read(env::var_os(key).unwrap()).unwrap();
    let document: Value = serde_json::from_slice(&read("AENEAS_NAMED_INPUT")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let checked = projection(&document, &bindings).unwrap();
    let sites = checked["sites"].as_array().unwrap();
    let mut missing = document.clone();
    let id = sites[0]["target"].clone();
    missing["translated"]["ordered_decls"]
        .as_array_mut()
        .unwrap()
        .retain(|d| d["Fun"]["NonRec"] != id);
    assert_eq!(projection(&missing, &bindings).unwrap_err(), REFUSE);
    let mut altered = document;
    let cast = checked["edits"]
        .as_object()
        .unwrap()
        .keys()
        .find(|k| k.ends_with("/Assign/1"))
        .unwrap();
    altered.pointer_mut(cast).unwrap()["UnaryOp"][0]["Cast"] = json!("Other");
    assert!(projection(&altered, &bindings).is_err());
    let path = PathBuf::from(env::var_os("AENEAS_NAMED_PLAN").unwrap());
    assert!(!path.exists());
    fs::write(path, serde_json::to_vec(&checked).unwrap()).unwrap();
}

/// Only prepares the functional projection. The checked document is
/// still validated against the original input before any target is emitted.
pub(crate) fn factory_plan(input: &[u8], manifest: &[u8], bindings: &[u8]) -> Result<Value> {
    // This projection grants no publishing authority. Validate even the
    // constructor and the getter before exposing any pointer edits.
    let _checked = crate::compilation::named_callbacks::compile(input, manifest, bindings)?;
    let doc: Value = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    let source: l::Source = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    let routes = crate::llbc_callback_targets::resolve(&source, bindings)?;
    let edits = transfer_edits(&doc, &source, &routes, Prototypes::PerFactory)?;
    let sites = routes
        .sites
        .iter()
        .map(|s| json!([s.target, s.host]))
        .collect::<Vec<_>>();
    Ok(json!({"edits":edits, "sites":sites}))
}

#[test]
#[ignore = "requires original Charon, approved factory policy and a fresh plan path"]
fn checked_factory_extraction() {
    let read = |key| fs::read(env::var_os(key).unwrap()).unwrap();
    let raw = read("AENEAS_NAMED_INPUT");
    let bindings = read("AENEAS_NAMED_AUTHORITY");
    let manifest = read("AENEAS_NAMED_SELECTION");
    let prepare = |input: &[u8]| factory_plan(input, &manifest, &bindings);
    let plan = prepare(&raw).unwrap();
    let mut changed: Value = serde_json::from_slice(&raw).unwrap();
    let cast = plan["edits"]
        .as_object()
        .unwrap()
        .keys()
        .find(|k| k.ends_with("/Assign/1"))
        .unwrap();
    changed.pointer_mut(cast).unwrap()["UnaryOp"][0]["Cast"] = json!("Other");
    assert!(prepare(&serde_json::to_vec(&changed).unwrap()).is_err());
    let path = PathBuf::from(env::var_os("AENEAS_NAMED_PLAN").unwrap());
    assert!(!path.exists());
    fs::write(path, serde_json::to_vec(&plan).unwrap()).unwrap();
}
