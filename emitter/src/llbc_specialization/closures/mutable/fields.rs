//! An entirely private capture record may be split into scalar slots.
//! Require one constructor followed only by field accesses. A whole
//! record move, destructor, trait implementation or escape is a refusal.
use super::*;

const INVALID_RECORD: &str = "mutable capture requires a local scalar record";

fn check(t: &Value, id: usize) -> Result<()> {
    let d = &t["type_decls"][id];
    let fields = array(&d["kind"]["Struct"])?;
    if fields.is_empty()
        || fields.len() > MAX_FIELDS
        || d["ptr_metadata"] != "None"
        || d["item_meta"]["attr_info"]["attributes"] != json!([])
        || d["generics"]
            != json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
    {
        return Err(INVALID_RECORD.into());
    }
    for imp in array(&t["trait_impls"])?.iter().filter(|i| !i.is_null()) {
        let args = array(&imp["impl_trait"]["generics"]["types"])?;
        let receiver = args.first().ok_or(INVALID_RECORD)?;
        if args.iter().any(|ty| ty["Untagged"]["Adt"]["id"] == id)
            || (local(imp) && imp["src"] != "Builtin" && generic(imp))
        {
            return Err(INVALID_RECORD.into());
        }
        // The standard Iterator blanket applies to the helper's range.
        // It cannot add an effect to a private field-only struct.
        if receiver["Untagged"].get("TypeVar").is_some() {
            let trait_id = index(&imp["impl_trait"]["id"])?;
            let name = &t["trait_decls"][trait_id]["item_meta"]["name"];
            if imp["item_meta"]["is_local"] != false
                || name
                    != &json!([{"Ident":["core",0]},{"Ident":["iter",0]},{"Ident":["traits",0]},{"Ident":["collect",0]},{"Ident":["IntoIterator",0]}])
            {
                return Err(INVALID_RECORD.into());
            }
        }
    }
    Ok(())
}

struct Record {
    place: Value,
    parts: Vec<Value>,
    built: bool,
}
struct Fields(BTreeMap<usize, Record>);
impl Fields {
    fn visit(&mut self, v: &mut Value) -> Result<()> {
        if let Some(p) = v["kind"].get("Projection")
            && let Ok(n) = index(&p[0]["kind"]["Local"])
            && let Some(record) = self.0.get(&n)
        {
            let i = index(&p[1]["Field"][1])?;
            let part = record.parts.get(i).ok_or(INVALID_RECORD)?;
            if !record.built
                || p[0] != record.place
                || p[1] != json!({"Field":[null,i]})
                || part["ty"] != v["ty"]
            {
                return Err(INVALID_RECORD.into());
            }
            *v = part.clone();
        } else if let Ok(n) = index(&v["kind"]["Local"])
            && self.0.contains_key(&n)
        {
            return Err("mutable capture record escapes".into());
        } else if v["statements"].is_array() {
            self.block(v, false)?;
        } else {
            match v {
                Value::Array(xs) => {
                    for x in xs {
                        self.visit(x)?;
                    }
                }
                Value::Object(m) => {
                    for x in m.values_mut() {
                        self.visit(x)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn block(&mut self, b: &mut Value, outer: bool) -> Result<()> {
        let mut out = vec![];
        let statements = b["statements"].as_array_mut().ok_or(INVALID_RECORD)?;
        for mut s in std::mem::take(statements) {
            let k = &s["kind"];
            if let Some(mark) = ["StorageLive", "StorageDead"]
                .into_iter()
                .find(|op| k.get(*op).is_some())
                && let Some(record) = self.0.get(&index(&k[mark])?)
            {
                for p in &record.parts {
                    out.push(json!({"kind":{mark:p["kind"]["Local"]}}));
                }
                continue;
            }
            if let Some(a) = k.get("Assign")
                && let Ok(slot) = index(&a[0]["kind"]["Local"])
                && let Some(record) = self.0.get_mut(&slot)
            {
                let agg = &a[1]["Aggregate"];
                let operands = array(&agg[1])?;
                if !outer
                    || record.built
                    || record.place != a[0]
                    || agg[0] != json!({"Adt":[record.place["ty"]["Untagged"]["Adt"],null,null]})
                    || operands.len() != record.parts.len()
                {
                    return Err(INVALID_RECORD.into());
                }
                for (part, operand) in record.parts.iter().zip(operands) {
                    if operand.get("Const").is_none()
                        && operand["Copy"][0]["kind"].get("Local").is_none()
                        && operand["Move"]["kind"].get("Local").is_none()
                    {
                        return Err(INVALID_RECORD.into());
                    }
                    out.push(json!({"kind":{"Assign":[part,{"Use":[operand,"Yes"]}]}}));
                }
                record.built = true;
                continue;
            }
            if let Some(r) = k.get("Borrowck")
                && let Ok(n) = index(&r["FakeRead"]["kind"]["Local"])
                && self
                    .0
                    .get(&n)
                    .is_some_and(|record| record.built && record.place == r["FakeRead"])
            {
                continue;
            }
            self.visit(&mut s)?;
            out.push(s);
        }
        *statements = out;
        Ok(())
    }
}

pub(super) fn lower(t: &Value, b: &mut Value, captures: &[Value]) -> Result<()> {
    let mut records = Fields(BTreeMap::new());
    let args = index(&b["locals"]["arg_count"])?;
    let locals = b["locals"]["locals"].as_array_mut().ok_or(INVALID_RECORD)?;
    for n in args + 1..locals.len() {
        let l = locals[n].clone();
        let ty = &l["ty"];
        if scalar(ty) || !plain(t, ty) || !captures.iter().any(|p| base(p).0["kind"]["Local"] == n)
        {
            continue;
        }
        let id = index(&ty["Untagged"]["Adt"]["id"])?;
        check(t, id)?;
        let mut parts = vec![];
        for f in array(&t["type_decls"][id]["kind"]["Struct"])? {
            let i = if parts.is_empty() { n } else { locals.len() };
            if i >= LIMIT {
                return Err(INVALID_RECORD.into());
            }
            let mut part = l.clone();
            part["index"] = json!(i);
            part["name"] = Value::Null;
            part["ty"] = f["ty"].clone();
            if i == n {
                locals[n] = part;
            } else {
                locals.push(part);
            }
            parts.push(place(i, &f["ty"]));
        }
        records.0.insert(
            n,
            Record {
                place: place(n, ty),
                parts,
                built: false,
            },
        );
    }
    if !records.0.is_empty() {
        records.block(&mut b["body"], true)?;
        if records.0.values().any(|record| !record.built) {
            return Err(INVALID_RECORD.into());
        }
    }
    Ok(())
}
