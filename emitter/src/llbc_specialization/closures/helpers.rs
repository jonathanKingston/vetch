//! Specialize a private helper with one F: Fn(...) or F: FnOnce(...)
//! argument. Only the exact supplied state and its checked RustCall method
//! can discharge the trait clause. The closure itself is never a Core value.
use super::*;

fn variable() -> Value {
    json!({"Untagged":{"TypeVar":{"Free":0}}})
}

// F is now a product of scalars and immutable borrows. Discard only the
// compiler's conditional, untracked Destruct call on that exact parameter.
fn drop_ok(t: &Value, d: &Value, locals: &[Value], bound: usize, unwind: bool) -> Result<()> {
    let p = &d["place"];
    let id = index(&p["kind"]["Local"])?;
    let f = &d["fn_ptr"];
    let kind = &f["kind"]["Trait"];
    let trait_id = index(&kind[0]["Untagged"]["trait_decl_ref"]["id"])?;
    let meta = &t["trait_decls"][trait_id]["item_meta"];
    let mut args = empty_generics();
    args["types"] = json!([variable()]);
    if !keys(f, &["kind", "generics"])
        || !keys(&f["kind"], &["Trait"])
        || !keys(&p["kind"], &["Local"])
        || d["kind"] != "Conditional"
        || p["ty"] != variable()
        || locals.get(id).is_none_or(|l| l["ty"] != variable())
        || meta["lang_item"] != "Destruct"
        || meta["is_local"] != false
        || meta["is_extern"] != false
        || meta["name"]
            != json!([{"Ident":["core",0]},{"Ident":["marker",0]},{"Ident":["Destruct",0]}])
        || !regions(&f["generics"], 1, bound)
        || kind
            != &json!([{"Untagged":{
            "kind":{"BuiltinOrAuto":{"builtin_data":"UntrackedDestruct","parent_trait_refs":[],"types":[],"vtable":null}},
            "trait_decl_ref":{"id":trait_id,"generics":args}
        }},0])
    {
        return Err("expected untracked destruction of the closure parameter".into());
    }
    let Some((end, rest)) = array(&d["on_unwind"]["statements"])?.split_last() else {
        return Err("missing closure cleanup".into());
    };
    let terminate = &end["kind"]["UnwindTerminate"];
    let valid_end = if unwind {
        terminate[0] == "InCleanup"
            && terminate[1]["generics"] == empty_generics()
            && t["fun_decls"][index(&terminate[1]["id"])?]["item_meta"]["lang_item"]
                == "PanicInCleanup"
    } else {
        end["kind"] == "UnwindResume"
    };
    if !valid_end
        || rest
            .iter()
            .any(|s| !index(&s["kind"]["StorageDead"]).is_ok_and(|id| id < locals.len()))
    {
        return Err("unsupported closure destructor cleanup".into());
    }
    Ok(())
}

fn strip(t: &Value, block: &mut Value, locals: &[Value], bound: usize, unwind: bool) -> Result<()> {
    let stmts = block["statements"]
        .as_array_mut()
        .ok_or("missing generic closure statements")?;
    for mut s in std::mem::take(stmts) {
        let k = &mut s["kind"];
        if let Some(d) = k.get("Drop") {
            if !keys(k, &["Drop"]) {
                return Err("ambiguous closure destructor".into());
            }
            drop_ok(t, d, locals, bound, unwind)?;
        } else {
            if !unwind && let Some(loop_body) = k.get_mut("Loop") {
                strip(t, loop_body, locals, bound, false)?;
            }
            if !unwind && let Some(c) = k.get_mut("Call") {
                strip(t, &mut c["on_unwind"], locals, bound, true)?;
            }
            stmts.push(s);
        }
    }
    Ok(())
}

fn instance(
    t: &Value,
    template: &Value,
    state: usize,
    closure: &Closure,
    id: usize,
) -> Result<Value> {
    checked_item(template)?;
    let params = &template["generics"];
    let clause = &params["trait_clauses"][0];
    let mut expected = t["fun_decls"][closure.method]["src"]["TraitImpl"]["trait_ref"].clone();
    expected["generics"]["types"][0] = variable();
    if template["src"] != "Normal"
        || template["item_meta"]["attr_info"]["public"] != false
        || template["signature"]["inputs"][0] != variable()
        || template["signature"]["abi"] != "Rust"
        || ![
            "regions",
            "outlives",
            "const_generics",
            "trait_type_constraints",
        ]
        .iter()
        .all(|k| params[*k] == json!([]))
        || array(&params["types"])?.len() != 1
        || params["types"][0]["index"] != 0
        || array(&params["trait_clauses"])?.len() != 1
        || clause["clause_id"] != 0
        || clause["trait_"] != json!({"regions":[],"outlives":[],"skip_binder":expected})
    {
        return Err("expected a private helper with one closure bound".into());
    }
    let mut d = template.clone();
    let b = &mut d["body"]["Structured"];
    let old = index(&b["bound_body_regions"])?;
    let new = old
        .checked_add(closure.lifetimes)
        .ok_or("too many closure regions")?;
    let lifetimes: Vec<_> = (old..new).map(|i| json!({"Body":i})).collect();
    b["bound_body_regions"] = json!(new);
    let locals = b["locals"]["locals"].clone();
    strip(t, &mut b["body"], array(&locals)?, old, false)?;
    let mut calls = 0;
    let mut blocks = vec![&mut b["body"]];
    while let Some(block) = blocks.pop() {
        for stmt in block["statements"]
            .as_array_mut()
            .ok_or("missing closure helper body")?
        {
            if closure.mutable && stmt["kind"].get("Loop").is_some() {
                blocks.push(&mut stmt["kind"]["Loop"]);
                continue;
            }
            let Some(call) = stmt["kind"].get_mut("Call") else {
                continue;
            };
            let f = &mut call["call"]["func"]["Regular"];
            if f["kind"].get("Trait").is_none() {
                continue;
            }
            let clause = json!({"Untagged":{"kind":{"Clause":[{"Free":0},{"regions":[]}]},"trait_decl_ref":expected}});
            if f["kind"] != json!({"Trait":[clause,0]})
                || !regions(&f["generics"], usize::from(closure.borrowed), old)
            {
                return Err("mismatched closure trait argument".into());
            }
            calls += 1;
            f["kind"] = json!({"Fun":closure.method});
            let r = f["generics"]["regions"]
                .as_array_mut()
                .ok_or("invalid closure regions")?;
            r.splice(..0, lifetimes.iter().cloned());
        }
    }
    if calls == 0 || (!closure.borrowed && calls != 1) {
        return Err("invalid use of closure call bound".into());
    }
    let mut g = empty_generics();
    g["regions"] = json!(lifetimes);
    let ty = json!({"Untagged":{"Adt":{"id":state,"generics":g,"builtin":null}}});
    let arguments = Arguments::from_value(&json!({"types":[ty]}))?;
    d["body"] = substitute(&d["body"], &arguments, false)?;
    d["signature"] = substitute(&d["signature"], &arguments, false)?;
    d["def_id"] = json!(id);
    d["item_meta"]["name"] = json!([{"Ident":[format!("$closure_{id}"),0]}]);
    d["generics"]["types"] = json!([]);
    d["generics"]["trait_clauses"] = json!([]);
    Ok(d)
}

pub(super) fn specialize(
    t: &mut Value,
    owners: &BTreeSet<usize>,
    states: &BTreeMap<usize, Closure>,
) -> Result<BTreeMap<usize, usize>> {
    let original_len = array(&t["fun_decls"])?.len();
    let mut result = BTreeMap::new();
    let mut cache = BTreeMap::new();
    for &id in owners {
        let mut d = t["fun_decls"][id].clone();
        let b = &mut d["body"]["Structured"];
        let bound = index(&b["bound_body_regions"])?;
        for stmt in b["body"]["statements"]
            .as_array_mut()
            .ok_or("missing closure caller body")?
        {
            let Some(c) = stmt["kind"].get_mut("Call") else {
                continue;
            };
            let f = &mut c["call"]["func"]["Regular"];
            let target = index(&f["kind"]["Fun"])?;
            if target >= original_len {
                return Err("unknown closure helper call target".into());
            }
            let callee = &t["fun_decls"][target];
            if !local(callee) || !generic(callee) {
                continue;
            }
            let args = &f["generics"];
            let ty = &args["types"][0];
            let adt = &ty["Untagged"]["Adt"];
            let state = index(&adt["id"])?;
            let closure = states
                .get(&state)
                .ok_or("expected a concrete closure argument")?;
            let source = &t["fun_decls"][closure.method]["src"]["TraitImpl"];
            let mut declared = source["trait_ref"].clone();
            declared["generics"]["types"][0] = ty.clone();
            let witness = json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{
                "kind":{"TraitImpl":{"id":source["impl_ref"]["id"],"generics":adt["generics"]}},
                "trait_decl_ref":declared
            }}});
            if closure.by_ref
                || !regions(&adt["generics"], closure.lifetimes, bound)
                || !adt["builtin"].is_null()
                || args
                    != &json!({"regions":[],"types":[ty],"const_generics":[],"trait_refs":[witness]})
            {
                return Err("invalid closure implementation witness".into());
            }
            let new = match cache.entry((target, state)) {
                std::collections::btree_map::Entry::Occupied(e) => *e.get(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    if result.len() >= 512 {
                        return Err("too many specialized closure helpers".into());
                    }
                    let next = array(&t["fun_decls"])?.len();
                    let decl = instance(t, callee, state, closure, next)?;
                    t["fun_decls"]
                        .as_array_mut()
                        .ok_or("missing functions")?
                        .push(decl);
                    result.insert(next, state);
                    *e.insert(next)
                }
            };
            f["kind"] = json!({"Fun":new});
            f["generics"] = empty_generics();
        }
        t["fun_decls"][id] = d;
    }
    Ok(result)
}
