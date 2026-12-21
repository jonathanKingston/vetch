//! Closed specialization inputs for the checked Aeneas projection. Reuse
//! the ordinary Pattern/StrSearcher authority and validate every occurrence
//! against the caller's own region table before emitting any evidence.
use super::*;
use crate::scalar_core::owned_text::Intrinsics;
#[cfg(test)]
use std::{env, fs, path::PathBuf};

const REFUSE: &str = "expected a closed standard borrowed string call";

fn references(
    node: &Value,
    owner: l::Id,
    bound: u64,
    methods: &BTreeMap<l::Id, &Target>,
    sites: &mut Vec<Value>,
) -> Result<()> {
    match node {
        Value::Array(values) => {
            for v in values {
                references(v, owner, bound, methods, sites)?;
            }
        }
        Value::Object(fields) => {
            if let Some(n) = node
                .pointer("/Call/call/func/Regular/kind/Fun")
                .and_then(Value::as_u64)
            {
                let id = usize::try_from(n).map_err(|_| REFUSE)?;
                if let Some(target) = methods.get(&id) {
                    let raw = &node["Call"]["call"]["func"]["Regular"];
                    let reference: l::FunctionRef =
                        serde_json::from_value(raw.clone()).map_err(|_| REFUSE)?;
                    target.check_args(&reference, bound)?;
                    if *raw != json!({"kind":{"Fun":n},"generics":reference.generics}) {
                        return Err(REFUSE.into());
                    }
                    sites.push(json!({"owner":owner,"call":raw}));
                }
            }
            for v in fields.values() {
                references(v, owner, bound, methods, sites)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn project(source: &l::Source, selected: &[l::Id]) -> Result<Value> {
    let authority = Intrinsics::identify(source)?;
    let mut methods = BTreeMap::new();
    let mut roles = BTreeMap::new();
    let mut sites = Vec::new();
    for (&id, target) in &authority.patterns {
        if !selected.contains(&id) {
            continue;
        }
        let target = target.as_ref().map_err(Clone::clone)?;
        let role = match target.method {
            Method::Prefix => "prefix",
            Method::Suffix => "suffix",
            Method::Split => "split",
            Method::Replace => "replace",
            Method::New | Method::Add | Method::Search(_) => continue,
        };
        if roles.insert(role, id).is_some() {
            return Err(REFUSE.into());
        }
        methods.insert(id, target);
    }
    if roles.len() != 4 {
        return Err(REFUSE.into());
    }
    for &id in selected {
        let d = source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|f| f.def_id == id)
            .ok_or(REFUSE)?;
        if let Some(body) = d.body.get("Structured") {
            let bound = body["bound_body_regions"].as_u64().ok_or(REFUSE)?;
            references(&body["body"], id, bound, &methods, &mut sites)?;
        }
    }
    Ok(json!({"roles":roles,"sites":sites}))
}

// A standalone replace with moved arguments can omit Copy entirely. Use
// the direct-only checker from the LLBC text boundary. Its witness never
// authorizes a copy, an indirect call, or a general-purpose pattern plan.
#[cfg(test)]
fn direct(source: &l::Source, selected: &[l::Id]) -> Result<Value> {
    let text = Intrinsics::identify(source)?;
    let mut method = None;
    let mut sites = Vec::new();
    let mut owners = std::collections::BTreeSet::new();
    for &owner in selected {
        let f = source
            .translated
            .fun_decls
            .get(owner)
            .and_then(Option::as_ref)
            .filter(|f| f.def_id == owner)
            .ok_or(REFUSE)?;
        let Some(body) = f.body.get("Structured") else {
            continue;
        };
        let steps = body["body"]["statements"].as_array().ok_or(REFUSE)?;
        for step in steps {
            let Some(call) = step.pointer("/kind/Call/call") else {
                continue;
            };
            let Some(id) = call
                .pointer("/func/Regular/kind/Fun")
                .and_then(Value::as_u64)
            else {
                continue;
            };
            let id = usize::try_from(id).map_err(|_| REFUSE)?;
            if !text.patterns.contains_key(&id) {
                continue;
            }
            let raw = &call["func"]["Regular"];
            let target: l::FunctionRef = serde_json::from_value(raw.clone()).map_err(|_| REFUSE)?;
            direct_replace(
                source,
                &target,
                text.str_view.ok_or(REFUSE)?,
                text.string.ok_or(REFUSE)?,
                body["bound_body_regions"].as_u64().ok_or(REFUSE)?,
            )?;
            let moved = call["args"].as_array().ok_or(REFUSE)?;
            if !selected.contains(&id)
                || method.is_some_and(|prior| prior != id)
                || !owners.insert(owner)
                || !f.item_meta.is_local
                || *raw != json!({"kind":{"Fun":id},"generics":target.generics})
                || moved.len() != 3
                || !moved.iter().all(|arg| {
                    arg.as_object().is_some_and(|map| {
                        map.len() == 1 && arg.pointer("/Move/kind/Local").is_some_and(Value::is_u64)
                    })
                })
            {
                return Err(REFUSE.into());
            }
            let moved_ids = moved
                .iter()
                .map(|arg| arg["Move"]["kind"]["Local"].as_u64().ok_or(REFUSE))
                .collect::<std::result::Result<std::collections::BTreeSet<_>, _>>()?;
            if moved_ids.len() != 3 {
                return Err(REFUSE.into());
            }
            method = Some(id);
            sites.push(json!({"owner":owner,"call":raw}));
        }
    }
    let id = method.ok_or(REFUSE)?;
    Ok(json!({"roles":{"replace":id},"sites":sites}))
}

#[test]
#[ignore = "requires selected original Charon, not the projected declarations"]
fn exact_borrowed_patterns() {
    check_patterns(project, false);
}

#[test]
#[ignore = "requires original Charon with a direct borrowed replacement"]
fn exact_borrowed_replace() {
    check_patterns(direct, true);
}

#[cfg(test)]
fn check_patterns(project: fn(&l::Source, &[l::Id]) -> Result<Value>, check_moves: bool) {
    let raw = fs::read(env::var_os("AENEAS_NAMED_INPUT").unwrap()).unwrap();
    let document: Value = serde_json::from_slice(&raw).unwrap();
    let source: l::Source = serde_json::from_slice(&raw).unwrap();
    assert_eq!(source.charon_version, "0.1.336");
    assert_eq!(source.translated.preset, "Aeneas");
    assert!(!source.has_errors);
    let selected: Vec<_> = document["translated"]["ordered_decls"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|d| d["Fun"]["NonRec"].as_u64())
        .map(|i| usize::try_from(i).unwrap())
        .collect();
    let checked = project(&source, &selected).unwrap();
    if !check_moves {
        let bytes = llbc_emit_js::compilation::borrowed_pattern_projection(&raw).unwrap();
        assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap(), checked);
    }
    let sites = checked["sites"].as_array().unwrap();
    let id = sites[0]["owner"].as_u64().unwrap() as usize;
    if check_moves {
        for duplicate in [false, true] {
            let mut forgery: l::Source = serde_json::from_slice(&raw).unwrap();
            let body = &mut forgery.translated.fun_decls[id].as_mut().unwrap().body;
            let step = body["Structured"]["body"]["statements"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|s| s.pointer("/kind/Call/call/func/Regular") == Some(&sites[0]["call"]))
                .unwrap();
            let args = &mut step["kind"]["Call"]["call"]["args"];
            args[1] = if duplicate {
                args[0].clone()
            } else {
                json!({"Copy":args[1]["Move"]})
            };
            assert_eq!(direct(&forgery, &selected).unwrap_err(), REFUSE);
        }
    }
    let mut forged = source;
    forged.translated.fun_decls[id].as_mut().unwrap().body["Structured"]["bound_body_regions"] =
        json!(0);
    assert_eq!(project(&forged, &selected).unwrap_err(), CALL);
    let file = PathBuf::from(env::var_os("AENEAS_PATTERN_PLAN").unwrap());
    assert!(!file.exists());
    fs::write(file, serde_json::to_vec(&checked).unwrap()).unwrap();
}
