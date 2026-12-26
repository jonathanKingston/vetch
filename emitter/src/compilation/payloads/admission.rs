//! Recheck erased metadata against the selected raw body. The ordinary
//! LLBC decoder discards Copy witnesses, so type checking the decoded
//! operand alone would not reject a forged trait substitution.
use super::*;
use scalar_core::readonly_host_leaf;

fn marker(source: &l::Source, name: &str, path: &[&str]) -> Result<usize> {
    let mut candidates = source.translated.trait_decls.iter().flatten().filter(|d| {
        d.item_meta.lang_item.as_deref() == Some(name) || conversion::path(&d.item_meta, path)
    });
    let d = candidates.next().ok_or("missing payload marker trait")?;
    if candidates.next().is_some()
        || d.item_meta.is_local
        || d.item_meta.is_extern
        || d.item_meta.lang_item.as_deref() != Some(name)
        || !conversion::path(&d.item_meta, path)
        || d.details.get("src") != Some(&json!("Normal"))
        || d.details.get("is_auto") != Some(&json!(false))
        || d.details.get("is_unsafe") != Some(&json!(false))
    {
        return Err("invalid payload marker identity".into());
    }
    Ok(d.def_id)
}
fn implementation(source: &l::Source, reference: &Value) -> Result<usize> {
    let mut candidates = source
        .translated
        .trait_impls
        .as_ref()
        .ok_or("missing Copy implementations")?
        .iter()
        .filter(|v| v["impl_trait"] == *reference);
    let imp = candidates
        .next()
        .ok_or("missing payload Copy implementation")?;
    if candidates.next().is_some()
        || imp["item_meta"]["is_local"] != false
        || imp["item_meta"]["is_extern"] != false
        || imp["src"] != "Normal"
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || imp["methods"] != json!([])
    {
        return Err("invalid payload Copy implementation".into());
    }
    imp["def_id"]
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| "missing Copy identity".into())
}

fn copy(source: &l::Source, ty: &Value) -> Result<Value> {
    if *ty == json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) {
        return readonly_host_leaf::copy_u32(source);
    }
    if *ty == json!({"Untagged":{"Scalar":"Bool"}}) {
        return readonly_host_leaf::copy_bool(source);
    }
    if *ty == json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}) {
        return readonly_host_leaf::copy_i32(source);
    }
    if *ty == json!({"Untagged":{"Scalar":{"Float":"F64"}}}) {
        return readonly_host_leaf::copy_f64(source);
    }
    let id = marker(source, "Copy", &["core", "marker", "Copy"])?;
    let reference = |v: &Value| json!({"id":id,"generics":args(json!([v]))});
    let binder = |v: Value| json!({"regions":[],"outlives":[],"skip_binder":v});
    let kind = if scalar_core::vectors::external_remove::canonical_unit(source, ty) {
        let clone = marker(source, "Clone", &["core", "clone", "Clone"])?;
        let trait_ref = json!({"id":clone,"generics":args(json!([ty]))});
        let implementation = crate::llbc_generated_clone::unit(source, &trait_ref)?;
        let parent = json!({"Untagged":{"kind":{"TraitImpl":{"id":implementation,"generics":args(json!([]))}},"trait_decl_ref":trait_ref}});
        json!({"BuiltinOrAuto":{"builtin_data":"Copy","parent_trait_refs":[binder(parent)],"types":[],"vtable":null}})
    } else {
        let result = l::result_schema::identify(source)?
            .ok_or("copy of non-Copy payload")?
            .def_id;
        let never = json!({"Untagged":"Never"});
        let err = &ty["Untagged"]["Adt"]["generics"]["types"][1];
        if *ty != conversion::adt(result, json!([never, err]))
            || err["Untagged"].get("Scalar").is_none()
        {
            return Err("copy of non-Copy payload".into());
        }
        let var = |n| json!({"Untagged":{"TypeVar":{"Free":n}}});
        let generic = conversion::adt(result, json!([var(0), var(1)]));
        let imp = implementation(source, &reference(&generic))?;
        let empty = args(json!([]));
        let bottom = json!({"Untagged":{"kind":{"TraitImpl":{"id":implementation(source,&reference(&never))?,"generics":empty}},"trait_decl_ref":reference(&never)}});
        let mut actual = args(json!([never, err]));
        actual["trait_refs"] = json!([binder(bottom), binder(copy(source, err)?)]);
        json!({"TraitImpl":{"id":imp,"generics":actual}})
    };
    Ok(json!({"Untagged":{"kind":kind,"trait_decl_ref":reference(ty)}}))
}

pub(super) fn check(source: &l::Source, node: &Value, locals: &Value) -> Result<()> {
    match node {
        Value::Array(v) => {
            for child in v {
                check(source, child, locals)?;
            }
        }
        Value::Object(o) => {
            if let Some(operand) = o.get("Copy")
                && operand[1] != copy(source, &operand[0]["ty"])?
            {
                return Err("payload Copy witness mismatch".into());
            }
            if let Some(n) = node["kind"]["Local"].as_u64() {
                let id = usize::try_from(n).map_err(|_| "payload local index")?;
                if node["ty"] != locals[id]["ty"] {
                    return Err("payload local annotation mismatch".into());
                }
            }
            if let Some(steps) = o.get("statements").and_then(Value::as_array) {
                for (i, s) in steps.iter().enumerate() {
                    let k = &s["kind"];
                    if (k == "Return" || k.get("Panic").is_some()) && i + 1 < steps.len() {
                        return Err("unreachable payload statements after exit".into());
                    }
                }
            }
            for child in o.values() {
                check(source, child, locals)?;
            }
        }
        _ => {}
    }
    Ok(())
}

// Recursion is outside this finite value fragment. Check the actual
// selected graph, including statically resolved conversions.
pub(super) fn acyclic(functions: &[c::Function]) -> Result<()> {
    let mut incoming = vec![0usize; functions.len()];
    let callees: Vec<Vec<_>> = functions
        .iter()
        .map(|f| {
            f.blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter_map(|i| {
                    if let Op::Call { function, .. } = i.operation {
                        Some(function.0)
                    } else {
                        None
                    }
                })
                .collect()
        })
        .collect();
    for &callee in callees.iter().flatten() {
        *incoming
            .get_mut(callee)
            .ok_or("unknown payload call target")? += 1;
    }
    let mut ready: Vec<_> = (0..functions.len()).filter(|&i| incoming[i] == 0).collect();
    while let Some(i) = ready.pop() {
        for &next in &callees[i] {
            incoming[next] -= 1;
            if incoming[next] == 0 {
                ready.push(next);
            }
        }
    }
    if incoming.into_iter().any(|n| n != 0) {
        return Err("recursive payload call graph".into());
    }
    Ok(())
}
