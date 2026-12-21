//! Substitute only the projected argument and checked captured places.
//! Writable projections must lead to a mutable loan or a private copy.
use super::*;

struct Callback<'a> {
    cx: &'a Builder<'a>,
    scope: Scope<'a>,
    input: &'a [Value],
    bound: usize,
}

impl Callback<'_> {
    fn place(&self, p: &Value, write: bool) -> Result<Value> {
        if p["kind"].get("Local").is_some() {
            return self.scope.mapped(p);
        }
        let mut parts = vec![];
        let mut root = p;
        while let Some(proj) = root["kind"].get("Projection") {
            parts.push((&proj[1], &root["ty"]));
            root = &proj[0];
        }
        let origin = local_id(self.scope.source, root)?;
        parts.reverse();
        if origin == 2
            && !write
            && let [(op, _)] = parts.as_slice()
        {
            let n = index(&op["Field"][1])?;
            let input = self.input.get(n).ok_or(INVALID)?;
            if **op != json!({"Field":[null,n]}) || p["ty"] != input["ty"] {
                return Err(INVALID.into());
            }
            return Ok(input.clone());
        }
        let [(deref, state), (access, declared), rest @ ..] = parts.as_slice() else {
            return Err(ALIAS.into());
        };
        if origin != 1 || *deref != "Deref" || **state != root["ty"]["Untagged"]["Ref"][1] {
            return Err(ALIAS.into());
        }
        let i = index(&access["Field"][1])?;
        let ty = self.cx.closure.fields.get(i).ok_or(INVALID)?;
        let mut actual = self.cx.captures.get(i).ok_or(INVALID)?.clone();
        if **access != json!({"Field":[null,i]}) {
            return Err(ALIAS.into());
        }
        if scalar(ty) {
            if !rest.is_empty() || *declared != ty {
                return Err(ALIAS.into());
            }
        } else {
            let r = &ty["Untagged"]["Ref"];
            let f = &declared["Untagged"]["Ref"];
            let [(deref, loaded), tail @ ..] = rest else {
                return Err(ALIAS.into());
            };
            if *deref != "Deref"
                || **loaded != r[1]
                || f[1] != r[1]
                || f[2] != r[2]
                || !region(&f[0], self.bound)
                || (write && f[2] != "Mut")
            {
                return Err(ALIAS.into());
            }
            if let [(field_op, _)] = tail {
                let n = index(&field_op["Field"][1])?;
                if **field_op != json!({"Field":[null,n]}) {
                    return Err(ALIAS.into());
                }
                actual = field(self.cx.t, &actual, n)?;
            } else if !tail.is_empty() {
                return Err(ALIAS.into());
            }
        }
        if actual["ty"] != p["ty"] || !scalar(&p["ty"]) {
            return Err("invalid mutable capture projection".into());
        }
        Ok(actual)
    }

    fn read(&self, v: &mut Value) -> Result<()> {
        if v["kind"].get("Local").is_some() || v["kind"].get("Projection").is_some() {
            *v = self.place(v, false)?;
        } else {
            match v {
                Value::Array(xs) => {
                    for x in xs {
                        self.read(x)?;
                    }
                }
                Value::Object(m) => {
                    for x in m.values_mut() {
                        self.read(x)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn block(&self, stmts: &[Value], out: &mut Vec<Value>, branch: bool) -> Result<()> {
        for (i, s) in stmts.iter().enumerate() {
            let k = &s["kind"];
            if let Some(mark) = self.scope.storage(k)? {
                out.extend(mark);
            } else if let Some(a) = k.get("Assign") {
                let dest = self.place(&a[0], true)?;
                let mut value = a[1].clone();
                self.read(&mut value)?;
                out.push(json!({"kind":{"Assign":[dest,value]}}));
            } else if let Some(sw) = k.get("Switch") {
                // Only a guard with one exit and one empty fallthrough.
                // Place its tail on the continuing edge, leaving the helper's
                // loop latch reachable from both outcomes.
                if branch {
                    return Err("nested mutable closure guard".into());
                }
                let mut data = sw["data"].clone();
                self.read(&mut data)?;
                let mut branches = vec![];
                let mut fallthrough = 0;
                for b in array(&sw["branches"])? {
                    let mut statements = vec![];
                    let arm = array(&b["statements"])?;
                    if arm.is_empty() {
                        fallthrough += 1;
                        self.block(&stmts[i + 1..], &mut statements, true)?;
                    } else {
                        self.block(arm, &mut statements, true)?;
                    }
                    branches.push(json!({"statements":statements}));
                }
                if fallthrough != 1 || branches.len() != 2 {
                    return Err(INVALID.into());
                }
                out.push(json!({"kind":{"Switch":{"data":data,"branches":branches}}}));
                return Ok(());
            } else if k == "Return" && i + 1 == stmts.len() {
                return Ok(());
            } else {
                return Err("mutable closure must be a closed scalar callback".into());
            }
        }
        Err("missing mutable closure return".into())
    }
}
impl Builder<'_> {
    pub(super) fn callback(
        &mut self,
        dest: &Value,
        input: &[Value],
        out: &mut Vec<Value>,
    ) -> Result<()> {
        let d = &self.t["fun_decls"][self.closure.method];
        let b = &d["body"]["Structured"];
        let bound = index(&b["bound_body_regions"])?;
        let locals = self.checked(d)?;
        let r = &locals[1]["ty"]["Untagged"]["Ref"];
        if r[2] != "Mut"
            || !region(&r[0], bound)
            || r[1] != d["signature"]["inputs"][0]["Untagged"]["Ref"][1]
            || locals[2]["ty"] != self.closure.tuple
        {
            return Err(INVALID.into());
        }
        let mut names = vec![Some(dest.clone()), None, None];
        for l in &locals[3..] {
            if !scalar(&l["ty"]) {
                return Err(ALIAS.into());
            }
            names.push(Some(self.fresh(l)?));
        }
        let callback = Callback {
            cx: self,
            scope: Scope {
                source: locals,
                names,
                formal: Some(2),
            },
            input,
            bound,
        };
        callback.block(array(&b["body"]["statements"])?, out, false)
    }
}
