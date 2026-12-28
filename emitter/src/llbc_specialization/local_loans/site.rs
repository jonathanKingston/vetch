//! Prove a short, linear loan at the call site. Keep any intervening
//! scalar computations in place and snapshot enum fields when constructed.
use super::*;

pub(super) fn occurrences(v: &Value, index: usize) -> usize {
    match v {
        Value::Object(m) => {
            usize::from(m.get("Local").is_some_and(|id| id == index))
                + m.values().map(|x| occurrences(x, index)).sum::<usize>()
        }
        Value::Array(a) => a.iter().map(|x| occurrences(x, index)).sum(),
        _ => 0,
    }
}

fn definition(before: &[Value], p: &Value) -> Result<usize> {
    before
        .iter()
        .rposition(|s| &s["kind"]["Assign"][0] == p)
        .ok_or_else(|| REFUSAL.into())
}

fn operand_ty(v: &Value) -> &Value {
    if let Some(p) = v.get("Move") {
        &p["ty"]
    } else if let Some(c) = v.get("Copy") {
        &c[0]["ty"]
    } else {
        &v["Const"]["Untagged"]["ty"]
    }
}

impl Context<'_> {
    fn consume(&mut self, p: &Value) -> Result<usize> {
        let i = slot(&self.locals, p)?;
        if i <= self.formals || occurrences(self.original, i) != 2 || !self.rewritten.insert(i) {
            return Err(REFUSAL.into());
        }
        Ok(i)
    }

    fn snapshot(&mut self, stmt: &Value, p: &Value, out: &mut Vec<Value>) -> Result<Variant> {
        let aggregate = &stmt["kind"]["Assign"][1]["Aggregate"];
        let tag = index(&aggregate[0]["Adt"][1])?;
        let ty = &p["ty"];
        let variants = self.layout(ty, "Enum")?;
        let count = variants.len();
        if aggregate[0] != json!({"Adt":[ty["Untagged"]["Adt"],tag,null]})
            || !variants.iter().enumerate().all(|(i, d)| {
                d["id"] == i
                    && d["fields"]
                        .as_array()
                        .is_some_and(|fs| fs.iter().all(|f| simple(&f["ty"])))
            })
        {
            return Err(REFUSAL.into());
        }
        let types = array(&variants.get(tag).ok_or(REFUSAL)?["fields"])?;
        let args = array(&aggregate[1])?;
        if args.len() != types.len()
            || args
                .iter()
                .zip(types)
                .any(|(arg, f)| operand_ty(arg) != &f["ty"])
        {
            return Err(REFUSAL.into());
        }
        let mut fields = vec![];
        for arg in args {
            let v = self.fresh(operand_ty(arg))?;
            out.push(statement(stmt, json!({"StorageLive":v["kind"]["Local"]})));
            out.push(statement(stmt, json!({"Assign":[v,{"Use":[arg,"Yes"]}]})));
            fields.push(v);
        }
        Ok(Variant {
            ty: ty.clone(),
            count,
            tag,
            fields,
        })
    }

    pub(super) fn loan<'b>(
        &mut self,
        before: &'b [Value],
        p: &Value,
        kind: &str,
    ) -> Result<(usize, &'b Value)> {
        self.consume(p)?;
        let i = definition(before, p)?;
        let r = &before[i]["kind"]["Assign"][1]["Ref"];
        if !keys(r, &["place", "kind", "ptr_metadata"])
            || r["kind"] != kind
            || !scoped(&p["ty"], &r["place"]["ty"], self.bound, "Mut")
            || r["ptr_metadata"] != borrow_metadata()
        {
            return Err(REFUSAL.into());
        }
        Ok((i, &r["place"]))
    }

    pub(super) fn expand(&mut self, out: &mut Vec<Value>, c: &Value, id: usize) -> Result<()> {
        check_call(c, id, self.bound, self.locals.len())?;
        let args = array(&c["call"]["args"])?;
        let dest = &c["dest"];
        if !(1..=2).contains(&args.len())
            || !keys(&args[0], &["Move"])
            || !(dest["ty"] == unit() || simple(&dest["ty"]))
            || (1..=self.formals).contains(&slot(&self.locals, dest)?)
        {
            return Err(REFUSAL.into());
        }

        let receiver = &args[0]["Move"];
        let (reserve, p) = self.loan(out, receiver, "TwoPhaseMut")?;
        let (start, owner) = if let Some(projection) = p["kind"].get("Projection") {
            if projection[1] != "Deref" || projection.as_array().is_none_or(|a| a.len() != 2) {
                return Err(REFUSAL.into());
            }
            self.loan(&out[..reserve], &projection[0], "Mut")?
        } else {
            (reserve, p)
        };
        let base = slot(&self.locals, owner)?;
        let ty = &owner["ty"];
        if base == 0
            || owner == dest
            || self.locals[base]["mutable"] != true
            || p["ty"] != *ty
            || !simple(ty) && !self.layout(ty, "Struct")?.iter().all(|f| simple(&f["ty"]))
        {
            return Err(REFUSAL.into());
        }
        let scalar = args.get(1).filter(|a| simple(operand_ty(a)));
        let payload = args.get(1).filter(|_| scalar.is_none()).map(|a| &a["Move"]);
        let build = if let Some(value) = payload {
            self.consume(value)?;
            let at = definition(out, value)?;
            if at <= reserve {
                return Err(REFUSAL.into());
            }
            Some(at)
        } else {
            None
        };
        let mut next = vec![];
        let mut variant = None;
        for (i, stmt) in out.iter().enumerate().skip(start) {
            if i == start || i == reserve {
                continue;
            }
            let k = &stmt["kind"];
            if occurrences(k, base) != 0 {
                return Err(REFUSAL.into());
            }
            if Some(i) == build {
                variant = Some(self.snapshot(stmt, payload.ok_or(REFUSAL)?, &mut next)?);
            } else if let Some(x) = k.get("StorageDead").or_else(|| k.get("StorageLive")) {
                let id = index(x)?;
                if id == base
                    || id >= self.locals.len()
                    || id == slot(&self.locals, dest)?
                    || self.rewritten.contains(&id)
                        && !(Some(x) == payload.map(|p| &p["kind"]["Local"])
                            && k.get("StorageLive").is_some()
                            && Some(i) < build)
                {
                    return Err(REFUSAL.into());
                }
                next.push(stmt.clone());
            } else if let Some(a) = k.get("Assign") {
                if !simple(&a[0]["ty"])
                    || slot(&self.locals, &a[0])? <= self.formals
                    || a[1].get("Ref").is_some()
                {
                    return Err(REFUSAL.into());
                }
                next.push(stmt.clone());
            } else {
                return Err(REFUSAL.into());
            }
        }
        let argument = if let Some(a) = scalar {
            // Materialize the second argument exactly once before the callee
            // executes, even if the callee never reads it.
            if occurrences(a, base) != 0 {
                return Err(REFUSAL.into());
            }
            let arg = self.fresh(operand_ty(a))?;
            let at = &out[reserve];
            next.push(statement(at, json!({"StorageLive":arg["kind"]["Local"]})));
            next.push(statement(at, json!({"Assign":[arg,{"Use":[a,"Yes"]}]})));
            Some(Argument::Scalar(arg))
        } else {
            variant.map(Argument::Variant)
        };
        self.inline(id, owner, dest, argument.as_ref(), &mut next)?;
        let slots = match &argument {
            Some(Argument::Scalar(arg)) => std::slice::from_ref(arg),
            Some(Argument::Variant(v)) => &v.fields[..],
            None => &[],
        };
        for p in slots {
            next.push(statement(
                &out[reserve],
                json!({"StorageDead":p["kind"]["Local"]}),
            ));
        }
        out.truncate(start);
        out.append(&mut next);
        Ok(())
    }
}

pub(super) fn check_call(c: &Value, id: usize, bound: usize, num_locals: usize) -> Result<()> {
    let call = &c["call"];
    let region = &call["func"]["Regular"]["generics"]["regions"][0];
    let mut generics = empty_generics();
    generics["regions"] = json!([region]);
    if !keys(c, &["call", "dest", "on_unwind"])
        || !keys(call, &["func", "args", "safety"])
        || call["safety"] != "Inherit"
        || !keys(region, &["Body"])
        || index(&region["Body"])? >= bound
        || call["func"] != json!({"Regular":{"kind":{"Fun":id},"generics":generics}})
    {
        return Err(REFUSAL.into());
    }
    let (resume, drops) = array(&c["on_unwind"]["statements"])?
        .split_last()
        .ok_or(REFUSAL)?;
    if resume["kind"] != "UnwindResume"
        || !drops.iter().all(|s| {
            let k = &s["kind"];
            keys(k, &["StorageDead"]) && index(&k["StorageDead"]).is_ok_and(|i| i < num_locals)
        })
    {
        return Err(REFUSAL.into());
    }
    Ok(())
}
