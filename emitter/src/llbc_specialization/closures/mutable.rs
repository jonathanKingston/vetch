//! Inline a private higher-order helper that invokes one non-escaping
//! FnMut on scalar arguments. Exclusive captures denote disjoint places in
//! the owner, never snapshots. The specialized loop is left intact for
//! ordinary shared range, storage and scalar Core checks.
use super::*;

mod callback;
mod calls;
use calls::Calls;
mod fields;
mod helper;

pub(super) fn plain(t: &Value, ty: &Value) -> bool {
    if scalar(ty) {
        return true;
    }
    let adt = &ty["Untagged"]["Adt"];
    let Ok(id) = index(&adt["id"]) else {
        return false;
    };
    let d = &t["type_decls"][id];
    checked_item(d).is_ok()
        && d["src"] == "Normal"
        && !generic(d)
        && d["item_meta"]["attr_info"]["public"] == false
        && adt["generics"] == empty_generics()
        && adt["builtin"].is_null()
        && d["kind"]["Struct"]
            .as_array()
            .is_some_and(|fs| fs.iter().all(|f| scalar(&f["ty"])))
}
const INVALID: &str = "unsupported non-escaping mutable closure";
const ALIAS: &str = "overlapping or escaping mutable closure captures";
const LIMIT: usize = 4096;

fn local_id(locals: &[Value], p: &Value) -> Result<usize> {
    let id = index(&p["kind"]["Local"])?;
    let l = locals.get(id).ok_or(INVALID)?;
    if l["index"] != id || l["ty"] != p["ty"] {
        return Err(INVALID.into());
    }
    Ok(id)
}

fn place(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}

fn metadata(t: &Value, r: &Value) -> bool {
    let data = &r["ptr_metadata"];
    let unit = &data["Const"]["Untagged"]["ty"];
    evidence::tuple(t, unit, false).is_ok_and(|v| v.is_empty())
        && data == &json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}})
}
fn cleanup(c: &Value, n: usize) -> Result<()> {
    let Some((end, rest)) = array(&c["on_unwind"]["statements"])?.split_last() else {
        return Err(INVALID.into());
    };
    if c["call"]["safety"] != "Inherit"
        || end["kind"] != "UnwindResume"
        || rest
            .iter()
            .any(|s| !index(&s["kind"]["StorageDead"]).is_ok_and(|i| i < n))
    {
        return Err("mutable closure requires cleanup-free calls".into());
    }
    Ok(())
}

fn field(t: &Value, base: &Value, number: usize) -> Result<Value> {
    let id = index(&base["ty"]["Untagged"]["Adt"]["id"])?;
    let ty = &t["type_decls"][id]["kind"]["Struct"][number]["ty"];
    if !scalar(ty) || !plain(t, &base["ty"]) {
        return Err(INVALID.into());
    }
    Ok(json!({"kind":{"Projection":[base,{"Field":[null,number]}]},"ty":ty}))
}

struct Builder<'a> {
    t: &'a Value,
    closure: &'a Closure,
    locals: Vec<Value>,
    captures: Vec<Value>,
}
impl Builder<'_> {
    fn fresh(&mut self, l: &Value) -> Result<Value> {
        let i = self.locals.len();
        if i >= LIMIT {
            return Err("too many mutable closure locals".into());
        }
        let mut local = l.clone();
        local["index"] = json!(i);
        self.locals.push(local);
        Ok(place(i, &l["ty"]))
    }
    fn finish(&self, out: &mut Vec<Value>) {
        for (ty, p) in self.closure.fields.iter().zip(&self.captures).rev() {
            if scalar(ty) {
                out.push(json!({"kind":{"StorageDead":p["kind"]["Local"]}}));
            }
        }
    }
    fn checked<'a>(&self, d: &'a Value) -> Result<&'a [Value]> {
        checked_item(d)?;
        let _: llbc::Body = serde_json::from_value(d["body"].clone())
            .map_err(|e| format!("invalid mutable closure body: {e}"))?;
        let b = &d["body"]["Structured"];
        let ls = array(&b["locals"]["locals"])?;
        let args = array(&d["signature"]["inputs"])?;
        if generic(d)
            || d["signature"]["is_unsafe"] != false
            || d["signature"]["is_variadic"] != false
            || ls.len() <= args.len()
            || ls[0]["ty"] != d["signature"]["output"]
            || b["locals"]["arg_count"] != args.len()
            || ls
                .iter()
                .enumerate()
                .any(|(i, l)| l["index"] != i || !l["drop_flag_for"].is_null())
        {
            return Err(INVALID.into());
        }
        Ok(ls)
    }
}

// A missing name is an erased reference, environment or tuple. Any use
// other than the exact constructors and calls below is a refusal.
struct Scope<'a> {
    source: &'a [Value],
    names: Vec<Option<Value>>,
    formal: Option<usize>,
}
impl Scope<'_> {
    fn mapped(&self, p: &Value) -> Result<Value> {
        let n = local_id(self.source, p)?;
        self.names[n].clone().ok_or_else(|| ALIAS.into())
    }
    // None for an ordinary instruction. A storage mark expands to either
    // an empty sequence (erased operand) or one renamed mark.
    fn storage(&self, k: &Value) -> Result<Option<Option<Value>>> {
        let Some(op) = ["StorageLive", "StorageDead"]
            .into_iter()
            .find(|op| k.get(*op).is_some())
        else {
            return Ok(None);
        };
        let n = index(&k[op])?;
        let name = self.names.get(n).ok_or(INVALID)?;
        if self.formal.is_some_and(|end| n <= end) || name.is_none() {
            return Ok(Some(None));
        }
        Ok(Some(
            name.as_ref()
                .map(|p| json!({"kind":{op:p["kind"]["Local"]}})),
        ))
    }
    fn rename(&self, v: &mut Value) -> Result<()> {
        if v["kind"].get("Local").is_some() {
            *v = self.mapped(v)?;
        } else if v["statements"].is_array() {
            let mut out = vec![];
            for s in array(&v["statements"])? {
                self.statement(s, &mut out)?;
            }
            v["statements"] = Value::Array(out);
        } else {
            match v {
                Value::Array(xs) => {
                    for x in xs {
                        self.rename(x)?;
                    }
                }
                Value::Object(m) => {
                    for x in m.values_mut() {
                        self.rename(x)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn statement(&self, s: &Value, out: &mut Vec<Value>) -> Result<()> {
        if let Some(mark) = self.storage(&s["kind"])? {
            out.extend(mark);
        } else {
            let mut stmt = s.clone();
            self.rename(&mut stmt)?;
            out.push(stmt);
        }
        Ok(())
    }
}

fn base(p: &Value) -> (&Value, Option<&Value>) {
    let projection = &p["kind"]["Projection"];
    if projection.is_array() {
        (&projection[0], Some(&projection[1]))
    } else {
        (p, None)
    }
}
fn overlap(a: &Value, b: &Value) -> bool {
    let (x, i) = base(a);
    let (y, j) = base(b);
    x == y && (i == j || i.is_none() || j.is_none())
}

pub(super) fn lower(
    t: &Value,
    id: usize,
    state: usize,
    closure: &Closure,
    helpers: &BTreeMap<usize, usize>,
) -> Result<Value> {
    let mut cx = Builder {
        t,
        closure,
        locals: vec![],
        captures: vec![],
    };
    let owner = &t["fun_decls"][id];
    let locals = cx.checked(owner)?;
    let inputs = array(&owner["signature"]["inputs"])?;
    if owner["src"] != "Normal"
        || owner["signature"]["abi"] != "Rust"
        || !array(&owner["generics"]["regions"])?.is_empty()
        || !scalar(&locals[0]["ty"])
        || inputs
            .iter()
            .enumerate()
            .any(|(i, t)| !scalar(t) || locals[i + 1]["ty"] != *t)
    {
        return Err(INVALID.into());
    }
    let body = &owner["body"]["Structured"];
    let mut bound = index(&body["bound_body_regions"])?;
    let statements = array(&body["body"]["statements"])?;
    let mut calls = Calls::new(statements, closure.method, bound)?;
    let mut names = vec![];
    let mut env = None;
    for (i, l) in locals.iter().enumerate() {
        let ty = &l["ty"];
        let adt = &ty["Untagged"]["Adt"];
        let reference = ty["Untagged"].get("Ref").is_some();
        let erased = adt["id"] == state || reference || calls.pack(i);
        if adt["id"] == state
            && (env.replace(i).is_some()
                || !regions(&adt["generics"], closure.lifetimes, bound)
                || !adt["builtin"].is_null())
        {
            return Err(INVALID.into());
        }
        names.push(if erased { None } else { Some(cx.fresh(l)?) });
    }
    let env = env.ok_or(INVALID)?;
    let scope = Scope {
        source: locals,
        names,
        formal: None,
    };
    let mut borrowed = BTreeMap::new();
    let mut origins = vec![];
    let mut loans = vec![];
    let mut ready = false;
    let mut applied = false;
    let mut out = vec![];
    for s in statements {
        let k = &s["kind"];
        if let Some(marker) = scope.storage(k)? {
            if ["StorageLive", "StorageDead"]
                .iter()
                .any(|op| index(&k[*op]).is_ok_and(|n| calls.active(n)))
            {
                return Err(ALIAS.into());
            }
            if let Ok(n) = index(&k["StorageDead"])
                && (borrowed.contains_key(&n) || (n == env && !applied))
            {
                return Err(ALIAS.into());
            }
            if !applied
                && let Some(stmt) = &marker
                && let Ok(n) = index(&stmt["kind"]["StorageDead"])
                && loans.iter().any(|p| base(p).0["kind"]["Local"] == n)
            {
                return Err(ALIAS.into());
            }
            out.extend(marker);
            continue;
        }
        if ready && calls.step(&mut cx, &scope, env, k, &mut out)? {
            if calls.remaining == 0 {
                cx.finish(&mut out);
                applied = true;
            }
            continue;
        }
        if let Some(read) = k.get("Borrowck")
            && (borrowed.contains_key(&local_id(locals, &read["FakeRead"])?)
                || (ready && local_id(locals, &read["FakeRead"])? == env))
        {
            continue;
        }
        if let Some(a) = k.get("Assign") {
            let dst = local_id(locals, &a[0])?;
            if let Some(r) = a[1].get("Ref") {
                let ty = &a[0]["ty"]["Untagged"]["Ref"];
                let mut origin = r["place"].clone();
                let (root, projection) = base(&origin);
                let root_id = local_id(locals, root)?;
                if let Some(op) = projection
                    && field(t, root, index(&op["Field"][1])?)? != origin
                {
                    return Err(INVALID.into());
                }
                if ready
                    || applied
                    || root_id == 0
                    || !region(&ty[0], bound)
                    || ty[1] != origin["ty"]
                    || ty[2] != r["kind"]
                    || !matches!(r["kind"].as_str(), Some("Shared" | "Mut"))
                    || !plain(t, &origin["ty"])
                    || !metadata(t, r)
                {
                    return Err(INVALID.into());
                }
                scope.rename(&mut origin)?;
                if loans.iter().any(|old| overlap(&origin, old))
                    || borrowed.insert(dst, origin.clone()).is_some()
                {
                    return Err(ALIAS.into());
                }
                loans.push(origin);
                continue;
            }
            if dst == env {
                let agg = &a[1]["Aggregate"];
                let adt = &agg[0]["Adt"][0];
                let operands = array(&agg[1])?;
                if ready
                    || applied
                    || agg[0] != json!({"Adt":[adt,null,null]})
                    || adt["id"] != state
                    || !adt["builtin"].is_null()
                    || !regions(&adt["generics"], closure.lifetimes, bound)
                    || operands.len() != closure.fields.len()
                {
                    return Err(INVALID.into());
                }
                for (ty, op) in closure.fields.iter().zip(operands) {
                    if scalar(ty) {
                        let origin = &op["Copy"][0];
                        let (root, projection) = base(origin);
                        let input = local_id(locals, root)?;
                        if let Some(op) = projection
                            && field(t, root, index(&op["Field"][1])?)? != *origin
                        {
                            return Err(INVALID.into());
                        }
                        if &origin["ty"] != ty {
                            return Err(INVALID.into());
                        }
                        let mut read = op.clone();
                        scope.rename(&mut read)?;
                        origins.push(read["Copy"][0].clone());
                        let mut snapshot = locals[input].clone();
                        snapshot["ty"] = ty.clone();
                        let fresh = cx.fresh(&snapshot)?;
                        out.push(json!({"kind":{"StorageLive":fresh["kind"]["Local"]}}));
                        out.push(json!({"kind":{"Assign":[fresh,{"Use":[read,"Yes"]}]}}));
                        cx.captures.push(fresh);
                    } else {
                        let slot = local_id(locals, &op["Move"])?;
                        let actual = &locals[slot]["ty"]["Untagged"]["Ref"];
                        let expected = &ty["Untagged"]["Ref"];
                        if actual[1] != expected[1] || actual[2] != expected[2] {
                            return Err(ALIAS.into());
                        }
                        cx.captures.push(borrowed.remove(&slot).ok_or(ALIAS)?);
                    }
                }
                if !borrowed.is_empty() {
                    return Err(ALIAS.into());
                }
                ready = true;
                continue;
            }
            if !applied
                && loans
                    .iter()
                    .any(|p| Some(base(p).0) == scope.names[dst].as_ref())
            {
                return Err(ALIAS.into());
            }
        } else if let Some(c) = k.get("Call") {
            let f = &c["call"]["func"]["Regular"];
            let target = index(&f["kind"]["Fun"])?;
            if !ready
                || applied
                || calls.remaining != 0
                || helpers.get(&target) != Some(&state)
                || f["generics"] != empty_generics()
                || local_id(locals, &c["call"]["args"][0]["Move"])? != env
            {
                return Err(ALIAS.into());
            }
            cleanup(c, locals.len())?;
            let dest = scope.mapped(&c["dest"])?;
            cx.helper(
                &t["fun_decls"][target],
                &scope,
                array(&c["call"]["args"])?,
                &dest,
                &mut bound,
                &mut out,
            )?;
            cx.finish(&mut out);
            applied = true;
            continue;
        } else if !applied && k.get("Borrowck").is_none() {
            return Err(ALIAS.into());
        }
        scope.statement(s, &mut out)?;
    }
    if !applied || calls.remaining != 0 || !borrowed.is_empty() {
        return Err(ALIAS.into());
    }
    let mut d = owner.clone();
    let b = &mut d["body"]["Structured"];
    b["bound_body_regions"] = json!(bound);
    b["locals"]["locals"] = Value::Array(cx.locals);
    b["body"]["statements"] = Value::Array(out);
    origins.extend(cx.captures);
    fields::lower(t, b, &origins)?;
    Ok(d)
}
