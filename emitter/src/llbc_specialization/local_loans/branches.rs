//! For a two-arm choice of local scalar loans, specialize the short,
//! straight-line continuation in each arm. The original switch is still
//! evaluated exactly once, and either arm rejoins the same following code.
use super::*;
use site::occurrences;

fn binding(b: &Value) -> Option<(&Value, usize)> {
    let steps = b["statements"].as_array()?;
    let i = steps
        .iter()
        .rposition(|s| s["kind"].get("StorageDead").is_none())?;
    let a = &steps[i]["kind"]["Assign"];
    (a[1]["Ref"]["kind"] == "Mut").then_some((&a[0], i))
}

fn replace(v: &mut Value, alias: &Value, place: &Value) -> Result<()> {
    if v["kind"]["Projection"][0] == *alias {
        if v != &json!({"kind":{"Projection":[alias,"Deref"]},"ty":place["ty"]}) {
            return Err(REFUSAL.into());
        }
        *v = place.clone();
    } else if v == &json!({"Borrowck":{"FakeRead":alias}}) {
        *v = json!({"Borrowck":{"FakeRead":place}});
    } else {
        match v {
            Value::Array(a) => {
                for inner in a {
                    replace(inner, alias, place)?;
                }
            }
            Value::Object(o) => {
                for inner in o.values_mut() {
                    replace(inner, alias, place)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

impl Context<'_> {
    // A named &mut local with a linear continuation uses the same place
    // substitution as a chosen arm. FakeRead distinguishes it from a
    // temporary reborrow immediately consumed by the direct-call path.
    pub(super) fn named_loan(&mut self, kind: &Value, tail: &mut [Value]) -> Result<bool> {
        let a = &kind["Assign"];
        let r = &a[1]["Ref"];
        if r["kind"] != "Mut"
            || !simple(&r["place"]["ty"])
            || tail.is_empty()
            || tail[0]["kind"]["Borrowck"]["FakeRead"] != a[0]
        {
            return Ok(false);
        }
        let alias = &a[0];
        let id = slot(&self.locals, alias)?;
        let owner = &r["place"];
        let base = slot(&self.locals, owner)?;
        let end = tail
            .iter()
            .rposition(|s| occurrences(s, id) > 0)
            .ok_or(REFUSAL)?
            + 1;
        let uses = &mut tail[..end];
        if id <= self.formals
            || base == 0
            || base == id
            || self.locals[base]["mutable"] != true
            || !keys(r, &["place", "kind", "ptr_metadata"])
            || r["ptr_metadata"] != borrow_metadata()
            || !scoped(&alias["ty"], &owner["ty"], self.bound, "Mut")
            || !self.rewritten.insert(id)
            || !self.linear(uses, id, 1)
        {
            return Err(REFUSAL.into());
        }
        for stmt in uses {
            Self::substitute(&mut stmt["kind"], id, alias, base, owner)?;
        }
        Ok(true)
    }

    fn linear(&self, next: &[Value], id: usize, definitions: usize) -> bool {
        next.len() <= 128
            && occurrences(self.original, id)
                == definitions + next.iter().map(|s| occurrences(s, id)).sum::<usize>()
            && next.iter().all(|s| {
                let k = &s["kind"];
                (["Assign", "StorageLive", "StorageDead", "Borrowck"]
                    .iter()
                    .any(|tag| k.get(*tag).is_some())
                    || k.get("Call").is_some_and(|c| target(self.t, c).is_some()))
                    && k["StorageDead"] != id
                    && k["StorageLive"] != id
            })
    }

    fn substitute(
        k: &mut Value,
        id: usize,
        alias: &Value,
        base: usize,
        owner: &Value,
    ) -> Result<()> {
        if occurrences(k, base) != 0 || k["StorageDead"] == base || k["StorageLive"] == base {
            return Err(REFUSAL.into());
        }
        replace(k, alias, owner)?;
        if occurrences(k, id) != 0 {
            return Err(REFUSAL.into());
        }
        Ok(())
    }

    pub(super) fn split_loan(&mut self, arms: &mut [Value], tail: &[Value]) -> Result<usize> {
        let [a, b] = arms else { return Ok(0) };
        let (Some((x, _)), Some((y, _))) = (binding(a), binding(b)) else {
            return Ok(0);
        };
        if x != y || !simple(&x["ty"]["Untagged"]["Ref"][1]) {
            return Ok(0);
        }
        let alias = x.clone();
        let id = slot(&self.locals, &alias)?;
        let end = tail
            .iter()
            .rposition(|s| occurrences(s, id) != 0)
            .ok_or(REFUSAL)?
            + 1;
        let next = &tail[..end];
        if id <= self.formals || !self.rewritten.insert(id) || !self.linear(next, id, 2) {
            return Err(REFUSAL.into());
        }

        for arm in arms {
            let (_, i) = binding(arm).ok_or(REFUSAL)?;
            let steps = arm["statements"].as_array_mut().ok_or(REFUSAL)?;
            let r = &steps[i]["kind"]["Assign"][1]["Ref"];
            let ty = &r["place"]["ty"];
            if !scoped(&alias["ty"], ty, self.bound, "Mut")
                || !keys(r, &["place", "kind", "ptr_metadata"])
                || r["ptr_metadata"] != borrow_metadata()
            {
                return Err(REFUSAL.into());
            }
            let (start, owner) = if let Some(proj) = r["place"]["kind"].get("Projection") {
                if proj[1] != "Deref" || i == 0 || proj.as_array().is_none_or(|p| p.len() != 2) {
                    return Err(REFUSAL.into());
                }
                let (start, p) = self.loan(&steps[..i], &proj[0], "Mut")?;
                if start + 1 != i || p["ty"] != *ty {
                    return Err(REFUSAL.into());
                }
                (start, p.clone())
            } else {
                (i, r["place"].clone())
            };
            let base = slot(&self.locals, &owner)?;
            if base == 0
                || self.locals[base]["mutable"] != true
                || steps[i + 1..]
                    .iter()
                    .any(|s| s["kind"]["StorageDead"] == base || s["kind"]["StorageDead"] == id)
            {
                return Err(REFUSAL.into());
            }
            steps.drain(start..=i);
            for s in next {
                let mut copy = s.clone();
                Self::substitute(&mut copy["kind"], id, &alias, base, &owner)?;
                steps.push(copy);
            }
        }
        Ok(end)
    }
}
