//! Check the slots that will lose their identity during substitution.
//! The scalar storage planner checks the resulting program independently.
use super::*;

// Check the original limits before allocating any fresh temporaries.
// Includes places in unwind blocks, even though the rewritten call cannot
// invoke a user destructor.
pub(super) fn slots(v: &Value, allowed: &impl Fn(usize) -> bool) -> Result<()> {
    match v {
        Value::Object(m) => {
            for (key, value) in m {
                if matches!(key.as_str(), "Local" | "StorageLive" | "StorageDead") {
                    if !index(value).is_ok_and(allowed) {
                        return Err(REFUSAL.into());
                    }
                } else {
                    slots(value, allowed)?;
                }
            }
        }
        Value::Array(a) => {
            for value in a {
                slots(value, allowed)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn primitive_copy(table: &Value, ty: &Value, proof: &Value) -> Result<()> {
    let witness = &proof["Untagged"];
    let trait_id = index(&witness["trait_decl_ref"]["id"]).map_err(|_| REFUSAL)?;
    let imp_id = index(&witness["kind"]["TraitImpl"]["id"]).map_err(|_| REFUSAL)?;
    let marker = &table["trait_decls"][trait_id];
    let imp = &table["trait_impls"][imp_id];
    let mut args = empty_generics();
    args["types"] = json!([ty]);
    let key = json!({"id":trait_id,"generics":args});
    if !simple(ty)
        || proof
            != &json!({"Untagged":{"kind":{"TraitImpl":{"id":imp_id,"generics":empty_generics()}},
            "trait_decl_ref":key}})
        || imp["impl_trait"] != key
        || imp["def_id"] != imp_id
        || imp["is_negative"] != false
        || generic(imp)
        || marker["def_id"] != trait_id
        || marker["item_meta"]["lang_item"] != "Copy"
        || marker["item_meta"]["diagnostic_item"] != "Copy"
        || marker["item_meta"]["name"]
            != json!([{"Ident":["core",0]},{"Ident":["marker",0]},{"Ident":["Copy",0]}])
        || [imp, marker].iter().any(|d| {
            d["src"] != "Normal"
                || d["is_unsafe"] != false
                || d["item_meta"]["has_errors"] != false
                || d["item_meta"]["is_local"] != false
                || d["item_meta"]["is_extern"] != false
        })
    {
        return Err(REFUSAL.into());
    }
    Ok(())
}

fn copies(table: &Value, value: &Value) -> Result<()> {
    match value {
        Value::Object(m) => {
            if let Some(pair) = m.get("Copy") {
                let [place, proof] = array(pair)? else {
                    return Err(REFUSAL.into());
                };
                primitive_copy(table, &place["ty"], proof)?;
            }
            for inner in m.values() {
                copies(table, inner)?;
            }
        }
        Value::Array(a) => {
            for inner in a {
                copies(table, inner)?;
            }
        }
        _ => {}
    }
    Ok(())
}

#[derive(Clone, PartialEq, Eq)]
struct Frame {
    live: BTreeSet<usize>,
    initialized: BTreeSet<usize>,
    returned: bool,
}

impl Frame {
    fn read(&self, value: &Value) -> Result<()> {
        slots(value, &|i| i != 0 && self.initialized.contains(&i))
    }

    fn block(&mut self, b: &Value, n: usize, allow_match: bool) -> Result<()> {
        let statements = array(&b["statements"])?;
        for (i, stmt) in statements.iter().enumerate() {
            let k = &stmt["kind"];
            if k == "Return" {
                if i + 1 != statements.len()
                    || self.live != BTreeSet::from([0])
                    || self.initialized != self.live
                {
                    return Err(REFUSAL.into());
                }
                self.returned = true;
            } else if let Some(id) = k.get("StorageDead") {
                let id = index(id)?;
                if id == 0 || !self.live.remove(&id) || id <= n && !self.initialized.contains(&0) {
                    return Err(REFUSAL.into());
                }
                self.initialized.remove(&id);
            } else if self.initialized.contains(&0) {
                return Err(REFUSAL.into());
            } else if let Some(id) = k.get("StorageLive") {
                let id = index(id)?;
                if (1..=n).contains(&id) || !self.live.insert(id) {
                    return Err(REFUSAL.into());
                }
            } else if let Some(assign) = k.get("Assign") {
                let [dest, rhs] = array(assign)? else {
                    return Err(REFUSAL.into());
                };
                self.read(rhs)?;
                if let Some(id) = dest["kind"].get("Local") {
                    let id = index(id)?;
                    if !self.live.contains(&id) || (1..=n).contains(&id) {
                        return Err(REFUSAL.into());
                    }
                    self.initialized.insert(id);
                } else {
                    // Only the receiver can be assigned through a projection.
                    slots(dest, &|id| id == 1 && self.live.contains(&1))?;
                }
            } else if let Some(sw) = k.get("Switch").filter(|_| allow_match) {
                self.read(&sw["data"]["scrutinee"])?;
                let mut join = None;
                for arm in array(&sw["branches"])? {
                    let mut next = self.clone();
                    next.block(arm, n, false)?;
                    if !next.returned && join.replace(next.clone()).is_some_and(|old| old != next) {
                        return Err(REFUSAL.into());
                    }
                }
                if let Some(continuation) = join {
                    *self = continuation;
                } else if i + 1 == statements.len() {
                    self.returned = true;
                } else {
                    return Err(REFUSAL.into());
                }
            } else {
                return Err(REFUSAL.into());
            }
        }
        Ok(())
    }
}

pub(super) fn helper(table: &Value, b: &Value, n: usize, count: usize) -> Result<()> {
    if b["statements"][0]["kind"] != json!({"StorageLive":0}) {
        return Err(REFUSAL.into());
    }
    slots(b, &|id| id < count)?;
    copies(table, b)?;
    let live: BTreeSet<_> = (1..=n).collect();
    let mut frame = Frame {
        initialized: live.clone(),
        live,
        returned: false,
    };
    frame.block(b, n, true)?;
    if !frame.returned {
        return Err(REFUSAL.into());
    }
    Ok(())
}
