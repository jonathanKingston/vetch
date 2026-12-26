//! Inline the unique selected branch, alpha-renaming scalar temporaries.
//! The two formal slots can only occur as a dereference or a known field.
use super::*;

impl Context<'_> {
    pub(super) fn inline(
        &mut self,
        id: usize,
        owner: &Value,
        dest: &Value,
        arg: Option<&Argument>,
        out: &mut Vec<Value>,
    ) -> Result<()> {
        let d = &self.table["fun_decls"][id];
        checked_item(d)?;
        let inner = &owner["ty"];
        let mut inputs = vec![json!({"Untagged":{"Ref":[{"Var":{"Free":0}},inner,"Mut"]}})];
        let variant = match arg {
            Some(Argument::Variant(v)) => {
                inputs.push(v.ty.clone());
                Some(v)
            }
            Some(Argument::Scalar(p)) => {
                inputs.push(p["ty"].clone());
                None
            }
            None => None,
        };
        let n = inputs.len();
        if d["def_id"] != id
            || !(d["src"] == "Normal" || d["src"] == json!({"InherentImpl":{"self_ty":inner}}))
            || d["signature"]
                != json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
                "inputs":inputs,"output":dest["ty"]})
            || d["generics"] != lifetime_parameters()
        {
            return Err(REFUSAL.into());
        }
        let _: llbc::Body = serde_json::from_value(d["body"].clone()).map_err(|_| REFUSAL)?;
        let mut body = d["body"]["Structured"].clone();
        self.fold_reads(&mut body, inner)?;
        let locals = array(&body["locals"]["locals"])?;
        if locals.len() <= n
            || body["locals"]["arg_count"] != n
            || locals[0]["ty"] != dest["ty"]
            || !scoped(
                &locals[1]["ty"],
                inner,
                index(&body["bound_body_regions"])?,
                "Mut",
            )
            || n == 2 && locals[2]["ty"] != inputs[1]
            || locals.iter().enumerate().any(|(i, l)| l["index"] != i)
        {
            return Err(REFUSAL.into());
        }
        storage::helper(self.table, &body["body"], n, locals.len())?;
        let mut names = vec![Value::Null; n + 1];
        names[0] = dest.clone();
        if let Some(Argument::Scalar(p)) = arg {
            names[2] = p.clone();
        }
        for l in &locals[n + 1..] {
            names.push(self.fresh(&l["ty"])?);
        }
        let mut cx = Inline {
            locals,
            names,
            owner,
            variant,
            n,
            matched: false,
            returned: false,
        };
        cx.block(&body["body"], out)?;
        if !cx.returned || variant.is_some() != cx.matched {
            return Err(REFUSAL.into());
        }
        Ok(())
    }
}

struct Inline<'a> {
    locals: &'a [Value],
    names: Vec<Value>,
    owner: &'a Value,
    variant: Option<&'a Variant>,
    n: usize,
    matched: bool,
    returned: bool,
}

impl Inline<'_> {
    fn rename(&self, v: &mut Value) -> Result<()> {
        if v["kind"].get("Local").is_some() {
            let i = slot(self.locals, v)?;
            if self.names[i].is_null() {
                return Err(REFUSAL.into());
            }
            *v = self.names[i].clone();
        } else if let Some(proj) = v["kind"].get("Projection") {
            let [base, op] = array(proj)? else {
                return Err(REFUSAL.into());
            };
            if op == "Deref" {
                if slot(self.locals, base)? != 1 || v["ty"] != self.owner["ty"] {
                    return Err(REFUSAL.into());
                }
                *v = self.owner.clone();
            } else if let Some(tag) = op["Field"][0].as_u64() {
                let variant = self.variant.ok_or(REFUSAL)?;
                let field = index(&op["Field"][1])?;
                let p = variant.fields.get(field).ok_or(REFUSAL)?;
                if !self.matched
                    || slot(self.locals, base)? != 2
                    || tag != variant.tag as u64
                    || *op != json!({"Field":[tag,field]})
                    || v["ty"] != p["ty"]
                {
                    return Err(REFUSAL.into());
                }
                *v = p.clone();
            } else {
                self.rename(&mut v["kind"]["Projection"][0])?;
            }
        } else {
            match v {
                Value::Object(map) => {
                    if map.contains_key("Local") || map.contains_key("Ref") {
                        return Err(REFUSAL.into());
                    }
                    for inner in map.values_mut() {
                        self.rename(inner)?;
                    }
                }
                Value::Array(items) => {
                    for inner in items {
                        self.rename(inner)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn select<'b>(&mut self, sw: &'b Value) -> Result<&'b Value> {
        let v = self.variant.ok_or(REFUSAL)?;
        let data = &sw["data"];
        let cases = array(&data["branches"])?;
        let blocks = array(&sw["branches"])?;
        if self.matched
            || !keys(data, &["scrutinee", "branches", "fallback"])
            || data["scrutinee"] != json!({"Discriminant":place(2,&v.ty)})
            || !data["fallback"].is_null()
            || cases.len() != v.count
            || blocks.len() != cases.len()
        {
            return Err(REFUSAL.into());
        }
        let mut arms = BTreeMap::new();
        let mut used = BTreeSet::new();
        for case in cases {
            let [value, idx] = array(case)? else {
                return Err(REFUSAL.into());
            };
            let tag = index(&value["Untagged"]["kind"]["Discriminant"][1])?;
            if tag >= v.count
                || !used.insert(index(idx)?)
                || value
                    != &json!({"Untagged":{"kind":{"Discriminant":[v.ty["Untagged"]["Adt"],tag]},
                "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}})
                || arms
                    .insert(tag, blocks.get(index(idx)?).ok_or(REFUSAL)?)
                    .is_some()
            {
                return Err(REFUSAL.into());
            }
        }
        self.matched = true;
        arms.get(&v.tag).copied().ok_or_else(|| REFUSAL.into())
    }

    fn block(&mut self, b: &Value, out: &mut Vec<Value>) -> Result<()> {
        let statements = array(&b["statements"])?;
        for (i, stmt) in statements.iter().enumerate() {
            let k = &stmt["kind"];
            if k == "Return" {
                if i + 1 != statements.len() {
                    return Err(REFUSAL.into());
                }
                self.returned = true;
                break;
            } else if let Some(sw) = k.get("Switch") {
                let branch = self.select(sw)?;
                self.block(branch, out)?;
                if self.returned {
                    break;
                }
            } else if let Some(a) = k.get("Assign") {
                let mut a = a.clone();
                if a[0]["kind"].get("Local").is_none() && a[0]["kind"].get("Projection").is_none() {
                    return Err(REFUSAL.into());
                }
                self.rename(&mut a)?;
                out.push(statement(stmt, json!({"Assign":a})));
            } else if let Some(op) = ["StorageLive", "StorageDead"]
                .into_iter()
                .find(|op| k.get(*op).is_some())
            {
                let i = index(&k[op])?;
                if i > self.n {
                    let p = self.names.get(i).ok_or(REFUSAL)?;
                    out.push(statement(stmt, json!({op:p["kind"]["Local"]})));
                } else if (op == "StorageLive") != (i == 0) {
                    return Err(REFUSAL.into());
                }
            } else {
                return Err(REFUSAL.into());
            }
        }
        Ok(())
    }
}
