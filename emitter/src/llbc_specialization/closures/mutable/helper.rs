//! Keep the original iterator declarations and loop. Only consume the
//! short-lived mutable borrow and argument pack at the checked trait call.
use super::*;

fn rebase(v: &mut Value, start: usize, count: usize) -> Result<()> {
    if keys(v, &["Body"]) {
        let i = index(&v["Body"])?;
        if i >= count {
            return Err(INVALID.into());
        }
        v["Body"] = json!(start + i);
    } else {
        match v {
            Value::Array(xs) => {
                for x in xs {
                    rebase(x, start, count)?;
                }
            }
            Value::Object(m) => {
                for x in m.values_mut() {
                    rebase(x, start, count)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

impl Builder<'_> {
    pub(super) fn helper(
        &mut self,
        helper: &Value,
        owner: &Scope<'_>,
        operands: &[Value],
        dest: &Value,
        bound: &mut usize,
        out: &mut Vec<Value>,
    ) -> Result<()> {
        let mut d = helper.clone();
        let count = index(&d["body"]["Structured"]["bound_body_regions"])?;
        let start = *bound;
        *bound = start.checked_add(count).ok_or(INVALID)?;
        rebase(&mut d, start, count)?;
        let locals = self.checked(&d)?;
        let b = &d["body"]["Structured"];
        let statements = array(&b["body"]["statements"])?;
        let inputs = array(&d["signature"]["inputs"])?;
        if inputs.is_empty()
            || operands.len() != inputs.len()
            || inputs[0] != locals[1]["ty"]
            || inputs[1..]
                .iter()
                .enumerate()
                .any(|(i, ty)| !scalar(ty) || locals[i + 2]["ty"] != *ty)
            || dest["ty"] != d["signature"]["output"]
            || statements.last().is_none_or(|s| s["kind"] != "Return")
        {
            return Err(INVALID.into());
        }
        let mut calls = Calls::new(statements, self.closure.method, *bound)?;
        if calls.remaining == 0 {
            return Err(INVALID.into());
        }
        let mut names = vec![Some(dest.clone()), None];
        for (i, op) in operands.iter().enumerate().skip(1) {
            let parameter = self.fresh(&locals[i + 1])?;
            let mut read = op.clone();
            owner.rename(&mut read)?;
            out.push(json!({"kind":{"StorageLive":parameter["kind"]["Local"]}}));
            out.push(json!({"kind":{"Assign":[parameter,{"Use":[read,"Yes"]}]}}));
            names.push(Some(parameter));
        }
        let env = &inputs[0]["Untagged"]["Adt"]["id"];
        for (i, l) in locals.iter().enumerate().skip(inputs.len() + 1) {
            let ty = &l["ty"];
            let erased = calls.pack(i) || &ty["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"] == env;
            names.push(if erased { None } else { Some(self.fresh(l)?) });
        }
        let scope = Scope {
            source: locals,
            names,
            formal: Some(inputs.len()),
        };
        for s in &statements[..statements.len() - 1] {
            let k = &s["kind"];
            if k == "Return" || k.get("Switch").is_some() {
                return Err(INVALID.into());
            }
            if let Some(inner) = k.get("Loop") {
                let mut repeated = vec![];
                for step in array(&inner["statements"])? {
                    let k = &step["kind"];
                    if k == "Return" || k.get("Loop").is_some() {
                        return Err(INVALID.into());
                    }
                    if !calls.step(self, &scope, 1, k, &mut repeated)? {
                        scope.statement(step, &mut repeated)?;
                    }
                }
                out.push(json!({"kind":{"Loop":{"statements":repeated}}}));
            } else if !calls.step(self, &scope, 1, k, out)? {
                scope.statement(s, out)?;
            }
        }
        if calls.remaining != 0 {
            return Err(INVALID.into());
        }
        for parameter in scope
            .names
            .iter()
            .take(inputs.len() + 1)
            .skip(2)
            .flatten()
            .rev()
        {
            out.push(json!({"kind":{"StorageDead":parameter["kind"]["Local"]}}));
        }
        Ok(())
    }
}
