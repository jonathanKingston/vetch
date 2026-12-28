//! Replace only checked environment and argument-pack operations. Ordinary
//! calls, calculations, branch structure and unwind paths stay in LLBC.
use super::*;

impl Frame<'_> {
    fn slot(&self, id: usize) -> Result<&Slot> {
        self.slots
            .get(id)
            .ok_or_else(|| "closure local outside frame".into())
    }

    fn local(&self, p: &Value) -> Result<usize> {
        let id = index(&p["kind"]["Local"]).map_err(|_| "closure requires an unprojected local")?;
        if self.slot(id)?.ty != p["ty"] {
            return Err("closure local type mismatch".into());
        }
        Ok(id)
    }

    pub(super) fn source(&self, operand: &Value) -> Result<usize> {
        let p = if let Some(place) = operand.get("Move") {
            place
        } else if let Some(copy) = operand.get("Copy") {
            &copy[0]
        } else {
            return Err("expected a closure local operand".into());
        };
        let id = self.local(p)?;
        if self.slots[id].shape != Shape::Scalar && !self.defined.contains(&id) {
            return Err("uninitialized closure or argument tuple".into());
        }
        Ok(id)
    }

    pub(super) fn scalar(&self, p: &Value) -> Result<Value> {
        let slot = self.slot(self.local(p)?)?;
        if slot.shape != Shape::Scalar {
            return Err("closure value escapes scalar conversion".into());
        }
        Ok(slot.parts[0].clone())
    }

    // The only legal projection chains are args.i, env.i, (*env).i and a
    // final dereference for a field whose declaration is a shared reference.
    fn read(&self, p: &Value) -> Result<Value> {
        if p["kind"].get("Local").is_some() {
            return self.scalar(p);
        }
        let projection = &p["kind"]["Projection"];
        if projection[1] == json!({"Field":[1,0]})
            && option::payload(self.t, &projection[0]["ty"]) == Some(&p["ty"])
        {
            let base = self.scalar(&projection[0])?;
            return Ok(json!({"kind":{"Projection":[base,projection[1]]},"ty":p["ty"]}));
        }
        let state = self
            .method
            .ok_or("unexpected projection in closure caller")?;
        let closure = &self.closures[&state];
        if closure.by_ref
            && projection[1] == "Deref"
            && projection[0]["kind"].get("Local").is_some()
        {
            let id = self.local(&projection[0])?;
            let slot = &self.slots[id];
            if slot.shape == Shape::Shared
                && self.defined.contains(&id)
                && shared(&slot.ty) == Some(&p["ty"])
            {
                return Ok(slot.parts[0].clone());
            }
            return Err("invalid shared closure parameter".into());
        }
        let deref = p["kind"]["Projection"][1] == "Deref";
        let field = if deref {
            &p["kind"]["Projection"][0]
        } else {
            p
        };
        let proj = &field["kind"]["Projection"];
        let i = index(&proj[1]["Field"][1])?;
        if proj[1] != json!({"Field":[null,i]}) {
            return Err("expected an untagged closure field".into());
        }
        let base = &proj[0];
        let id = if base["kind"]["Projection"][1] == "Deref" {
            let place = &base["kind"]["Projection"][0];
            if !closure.borrowed
                || self.local(place)? != 1
                || shared(&place["ty"]) != Some(&base["ty"])
            {
                return Err("invalid closure receiver".into());
            }
            1
        } else {
            let id = self.local(base)?;
            if id != 2 && (id != 1 || closure.borrowed) {
                return Err("unexpected closure field base".into());
            }
            id
        };
        let part = self.slots[id]
            .parts
            .get(i)
            .ok_or("invalid closure field index")?;
        let by_ref = id == 1 && shared(&closure.fields[i]).is_some();
        if deref != by_ref
            || part["ty"] != p["ty"]
            || (deref
                && (shared(&field["ty"]) != Some(&p["ty"])
                    || !region(&field["ty"]["Untagged"]["Ref"][0], self.bound)))
        {
            return Err("closure field type mismatch".into());
        }
        Ok(part.clone())
    }

    pub(super) fn ordinary(&self, v: &mut Value) -> Result<()> {
        if let Some(copy) = v.get_mut("Copy") {
            copy[0] = self.read(&copy[0])?;
        } else if let Some(place) = v.get_mut("Move") {
            *place = self.read(place)?;
        } else if v.get("ty").is_some()
            && v.get("kind").is_some()
            && (v["kind"].get("Local").is_some() || v["kind"].get("Projection").is_some())
        {
            *v = self.scalar(v)?;
        } else {
            match v {
                Value::Object(m) => {
                    for node in m.values_mut() {
                        self.ordinary(node)?;
                    }
                }
                Value::Array(items) => {
                    for node in items {
                        self.ordinary(node)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    // Copy each captured value at construction, before the caller can change
    // a moved-from scalar. A borrow may only originate from a frozen local.
    fn construct(&mut self, id: usize, value: &Value) -> Result<Vec<Value>> {
        let dest = &self.slots[id];
        let operands = if dest.shape == Shape::Shared
            && value["Use"][1] == "No"
            && self.method.is_some_and(|id| self.closures[&id].by_ref)
        {
            let field = &value["Use"][0]["Move"];
            let proj = &field["kind"]["Projection"];
            if self.local(&proj[0])? != 2
                || proj[1] != json!({"Field":[null,0]})
                || field["ty"] != dest.ty
                || shared(&dest.ty) != Some(&self.slots[2].parts[0]["ty"])
            {
                return Err("invalid shared closure argument unpacking".into());
            }
            vec![json!({"Move":self.slots[2].parts[0]})]
        } else if let Some(ag) = value.get("Aggregate") {
            let nominal = &ag[0]["Adt"];
            let adt = &nominal[0];
            let fields = array(&ag[1])?;
            if nominal != &json!([adt, null, null]) || fields.len() != dest.parts.len() {
                return Err("closure aggregate arity mismatch".into());
            }
            let mut result = vec![];
            match dest.shape {
                Shape::State(state) => {
                    let expected = &self.closures[&state];
                    if adt["id"] != state
                        || !adt["builtin"].is_null()
                        || !regions(&adt["generics"], expected.lifetimes, self.bound)
                    {
                        return Err("wrong closure state constructor".into());
                    }
                    for (field, ty) in fields.iter().zip(&expected.fields) {
                        let slot = &self.slots[self.source(field)?];
                        let ok = match shared(ty) {
                            Some(inner) => {
                                slot.shape == Shape::Shared && shared(&slot.ty) == Some(inner)
                            }
                            None => slot.shape == Shape::Scalar && &slot.ty == ty,
                        };
                        if !ok {
                            return Err("closure capture type mismatch".into());
                        }
                        result.push(json!({"Move":slot.parts[0]}));
                    }
                }
                Shape::Tuple if adt == &dest.ty["Untagged"]["Adt"] => {
                    for (field, part) in fields.iter().zip(&dest.parts) {
                        let mut operand = field.clone();
                        self.ordinary(&mut operand)?;
                        let ty = operand
                            .get("Move")
                            .map(|p| &p["ty"])
                            .or_else(|| operand.get("Copy").map(|p| &p[0]["ty"]))
                            .unwrap_or(&operand["Const"]["Untagged"]["ty"]);
                        if ty != &part["ty"] {
                            return Err("closure argument type mismatch".into());
                        }
                        result.push(operand);
                    }
                }
                _ => return Err("invalid closure aggregate".into()),
            }
            result
        } else {
            let src = if let Some(b) = value.get("Ref") {
                let src = self.local(&b["place"])?;
                let origin = &self.slots[src];
                let unit = &b["ptr_metadata"]["Const"]["Untagged"];
                let args = empty_generics();
                if b["kind"] != "Shared"
                    || !keys(b, &["place", "kind", "ptr_metadata"])
                    || unit["kind"] != json!({"Adt":[null,[]]})
                    || unit["ty"]["Untagged"]["Adt"]["builtin"] != "Tuple"
                    || unit["ty"]["Untagged"]["Adt"]["generics"] != args
                    || !match (origin.shape, dest.shape) {
                        (Shape::State(i), Shape::Borrow(j)) => {
                            i == j && self.defined.contains(&src)
                        }
                        (Shape::Scalar, Shape::Shared) => shared(&dest.ty) == Some(&origin.ty),
                        _ => false,
                    }
                {
                    return Err("expected a shared closure or scalar borrow".into());
                }
                self.frozen.insert(src);
                src
            } else if value["Use"][1] == "Yes" {
                let src = self.source(&value["Use"][0])?;
                if self.slots[src].shape != dest.shape {
                    return Err("closure copy type mismatch".into());
                }
                src
            } else {
                return Err("invalid closure value construction".into());
            };
            self.slots[src]
                .parts
                .iter()
                .map(|p| json!({"Move":p}))
                .collect()
        };
        if operands.len() != dest.parts.len() || !self.defined.insert(id) {
            return Err("closure requires a fresh immutable binding".into());
        }
        Ok(operands
            .into_iter()
            .zip(&dest.parts)
            .map(|(op, p)| json!({"Assign":[p,{"Use":[op,"Yes"]}]}))
            .collect())
    }

    fn call(&mut self, c: &mut Value) -> Result<Option<Value>> {
        let target = index(&c["call"]["func"]["Regular"]["kind"]["Fun"])?;
        self.block(&mut c["on_unwind"], true)?;
        if self.frozen.contains(&self.local(&c["dest"])?) {
            return Err("a shared capture may not be reassigned".into());
        }
        if let Some((&id, state)) = self.closures.iter().find(|(_, s)| s.method == target) {
            let call = &c["call"];
            let [env, tuple] = array(&call["args"])? else {
                return Err("expected closure receiver and tuple".into());
            };
            let a = &self.slots[self.source(env)?];
            let b = &self.slots[self.source(tuple)?];
            if a.shape
                != if state.borrowed {
                    Shape::Borrow(id)
                } else {
                    Shape::State(id)
                }
                || state.by_ref
                || b.ty != state.tuple
                || c["dest"]["ty"] != state.result
                || call["safety"] != "Inherit"
                || !regions(
                    &call["func"]["Regular"]["generics"],
                    state.lifetimes + usize::from(state.borrowed),
                    self.bound,
                )
            {
                return Err("closure call does not match its environment".into());
            }
            let args = a
                .parts
                .iter()
                .chain(&b.parts)
                .map(|p| json!({"Move":p}))
                .collect();
            c["call"]["args"] = Value::Array(args);
            c["call"]["func"]["Regular"]["generics"] = empty_generics();
        } else if let Some(state) = self.helpers.get(&target) {
            let Some((first, rest)) = array(&c["call"]["args"])?.split_first() else {
                return Err("missing closure helper argument".into());
            };
            let slot = &self.slots[self.source(first)?];
            if slot.shape != Shape::State(*state) || c["call"]["safety"] != "Inherit" {
                return Err("wrong closure helper argument".into());
            }
            let mut args: Vec<_> = slot.parts.iter().map(|p| json!({"Move":p})).collect();
            for x in rest {
                let mut op = x.clone();
                self.ordinary(&mut op)?;
                args.push(op);
            }
            c["call"]["args"] = Value::Array(args);
        } else if let Some(kind) = self.combinator(target, c)? {
            return Ok(Some(kind));
        } else {
            self.ordinary(&mut c["call"])?;
        }
        c["dest"] = self.scalar(&c["dest"])?;
        Ok(None)
    }

    pub(super) fn block(&mut self, block: &mut Value, unwind: bool) -> Result<()> {
        let stmts = block["statements"]
            .as_array_mut()
            .ok_or("missing closure block")?;
        let mut out = vec![];
        for mut s in std::mem::take(stmts) {
            let k = &mut s["kind"];
            if let Some(tag) = ["StorageLive", "StorageDead"]
                .into_iter()
                .find(|tag| k.get(*tag).is_some())
            {
                let id = index(&k[tag])?;
                if !unwind {
                    self.defined.remove(&id);
                }
                for p in &self.slot(id)?.parts {
                    let mut mark = s.clone();
                    mark["kind"][tag] = p["kind"]["Local"].clone();
                    out.push(mark);
                }
                continue;
            } else if unwind {
                if k != "UnwindResume" {
                    return Err("unsupported closure unwind effect".into());
                }
            } else if let Some(read) = k.get("Borrowck") {
                let id = self.local(&read["FakeRead"])?;
                if self.slots[id].shape != Shape::Scalar {
                    continue;
                }
                self.ordinary(k)?;
            } else if let Some(a) = k.get_mut("Assign") {
                let id = self.local(&a[0])?;
                if self.frozen.contains(&id) {
                    return Err("a shared capture may not be reassigned".into());
                }
                if self.slots[id].shape != Shape::Scalar {
                    for kind in self.construct(id, &a[1])? {
                        let mut copy = s.clone();
                        copy["kind"] = kind;
                        out.push(copy);
                    }
                    continue;
                }
                self.ordinary(a)?;
            } else if let Some(c) = k.get_mut("Call") {
                if let Some(kind) = self.call(c)? {
                    *k = kind;
                }
            } else if let Some(branch) = k.get_mut("Switch") {
                let before = self.defined.clone();
                let mut after = before.clone();
                self.ordinary(&mut branch["data"])?;
                for b in branch["branches"]
                    .as_array_mut()
                    .ok_or("missing closure branches")?
                {
                    self.defined.clone_from(&before);
                    self.block(b, false)?;
                    after.retain(|i| self.defined.contains(i));
                }
                self.defined = after;
            } else if k != "Return" {
                return Err("unsupported effect in scalar closure".into());
            }
            out.push(s);
        }
        *stmts = out;
        Ok(())
    }
}
