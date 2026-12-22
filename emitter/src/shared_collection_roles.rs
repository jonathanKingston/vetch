// Recognize a closed constructor, four mutators, two projections and
// a restoring constructor by their Rust types. This only selects a proof
// protocol. The functional reader checks every role, including borrowed
// state and effects, against the original Charon bodies before emission.
pub(super) fn model(source: &super::llbc::Source) -> bool {
    let sigs = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| {
            d.item_meta.is_local
                && !d.item_meta.is_extern
                && d.item_meta.attr_info.public
                && d.src == "Normal"
        })
        .map(|d| &d.signature)
        .collect::<Vec<_>>();
    let [
        init,
        dispatch,
        edit,
        apply,
        remove,
        view,
        snapshot,
        load,
        tail @ ..,
    ] = sigs.as_slice()
    else {
        return false;
    };
    let ty = &init["output"];
    let local = |ty: &serde_json::Value| {
        let adt = &ty["Untagged"]["Adt"];
        adt["id"].is_u64() && adt["builtin"].is_null()
    };
    let borrow = |sig: &serde_json::Value, kind: &str, target: &serde_json::Value, size| {
        let args = &sig["inputs"];
        let arg = &args[0]["Untagged"]["Ref"];
        args.as_array().is_some_and(|a| a.len() == size) && &arg[1] == target && arg[2] == kind
    };
    let word = serde_json::json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let flag = serde_json::json!({"Untagged":{"Scalar":"Bool"}});
    let text = |arg: &serde_json::Value| {
        let r = &arg["Untagged"]["Ref"];
        r[2] == "Shared" && r[1]["Untagged"]["Adt"]["builtin"] == "Str"
    };
    init["inputs"].as_array().is_some_and(Vec::is_empty)
        && local(ty)
        && [(*dispatch, 4), (*edit, 3), (*apply, 2), (*remove, 1)]
            .into_iter()
            .all(|(sig, arity)| borrow(sig, "Mut", ty, arity) && sig["output"] == flag)
        && dispatch["inputs"][1] == word
        && dispatch["inputs"][2] == word
        && text(&dispatch["inputs"][3])
        && edit["inputs"][1] == word
        && text(&edit["inputs"][2])
        && apply["inputs"][1] == flag
        && [*view, *snapshot]
            .into_iter()
            .all(|sig| borrow(sig, "Shared", ty, 1) && local(&sig["output"]))
        && borrow(load, "Shared", &snapshot["output"], 1)
        && &load["output"] == ty
        && match tail {
            [] => true,
            [writer, reader] => {
                borrow(writer, "Shared", &snapshot["output"], 1)
                    && local(&writer["output"])
                    && reader["inputs"].as_array().is_some_and(|a| a.len() == 1)
                    && text(&reader["inputs"][0])
                    && local(&reader["output"])
            }
            _ => false,
        }
}

pub(super) fn qualify(
    source: &super::llbc::Source,
    selected: &[String],
) -> super::Result<Vec<String>> {
    let public = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.item_meta.attr_info.public
            && d.src == "Normal"
    });
    let invalid = "unexpected collection root identity";
    let mut names = Vec::new();
    for d in public {
        let path = &d.item_meta.name;
        let leaf = path
            .last()
            .and_then(super::llbc::PathPart::ident)
            .ok_or(invalid)?;
        if selected.get(names.len()).map(String::as_str) != Some(leaf) {
            return Err(invalid.into());
        }
        names.push(match path.as_slice() {
            [_, _] => format!("Probe.{leaf}"),
            [_, module, _] => format!("Probe.{}.{leaf}", module.ident().ok_or(invalid)?),
            _ => return Err(invalid.into()),
        });
    }
    if names.len() != selected.len() {
        return Err(invalid.into());
    }
    Ok(names)
}

// A live collection uses Core capabilities for field observations and
// checked updates. Each slot must have exactly one local implementation.
// None can authorize an imported operation, even when the counts agree.
pub(super) fn local_effects(unit: &core_ir::CompilationUnit, targets: &super::HostTargets) -> bool {
    let Some(abi) = targets.external.as_ref() else {
        return false;
    };
    if unit.external_abi() != Some(abi)
        || !targets.imports.is_empty()
        || !targets.owned_imports.is_empty()
        || !targets.wire_imports.is_empty()
    {
        return false;
    }
    let mut ids: Vec<_> = abi
        .capabilities
        .iter()
        .map(|effect| effect.id.0)
        .chain(targets.wire_fields.iter().map(|field| field.capability.0))
        .collect();
    ids.sort_unstable();
    ids.into_iter().eq(0..unit.host_capabilities().len())
}
