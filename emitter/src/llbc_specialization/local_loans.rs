//! Eliminate a non-escaping mutable loan passed to a direct, local helper.
//! The callee has a single writable place. It cannot call out, keep the
//! reference or return it. Substitute places, never expressions, so reads,
//! checked writes and the caller's prior copies stay in execution order.
//! The result still goes through LLBC storage checks and scalar Core.
use super::*;

mod body;
mod branches;
mod reborrow;
mod site;
mod storage;

const REFUSAL: &str = "unsupported local mutable helper or escaping loan";
const LIMIT: usize = 4096;

fn unit() -> Value {
    json!({"Untagged":{"Adt":{"id":0,"generics":empty_generics(),"builtin":"Tuple"}}})
}

fn simple(ty: &Value) -> bool {
    let s = &ty["Untagged"]["Scalar"];
    keys(ty, &["Untagged"])
        && keys(&ty["Untagged"], &["Scalar"])
        && (s == "Bool"
            || keys(s, &["Integer"])
                && (keys(&s["Integer"], &["Signed"]) && s["Integer"]["Signed"] == "I32"
                    || keys(&s["Integer"], &["Unsigned"])
                        && matches!(s["Integer"]["Unsigned"].as_str(), Some("U8" | "U32"))))
}

fn scoped(ty: &Value, inner: &Value, bound: usize, kind: &str) -> bool {
    let r = &ty["Untagged"]["Ref"];
    keys(ty, &["Untagged"])
        && keys(&ty["Untagged"], &["Ref"])
        && r.as_array().is_some_and(|a| a.len() == 3)
        && keys(&r[0], &["Body"])
        && index(&r[0]["Body"]).is_ok_and(|i| i < bound)
        && &r[1] == inner
        && r[2] == kind
}

fn place(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}

fn slot(locals: &[Value], p: &Value) -> Result<usize> {
    let id = index(&p["kind"]["Local"])?;
    let local = locals.get(id).ok_or(REFUSAL)?;
    if &place(id, &local["ty"]) != p || local["index"] != id {
        return Err(REFUSAL.into());
    }
    Ok(id)
}

// The routing hint is deliberately weaker than admission. In particular
// this cannot authorize an arbitrary enum local, or a public enum argument.
fn target(t: &llbc::Translated, c: &Value) -> Option<usize> {
    let i = index(&c["call"]["func"]["Regular"]["kind"]["Fun"]).ok()?;
    let d = t.fun_decls.get(i)?.as_ref()?;
    let r = &d.signature["inputs"][0]["Untagged"]["Ref"];
    let local_record = index(&r[1]["Untagged"]["Adt"]["id"])
        .ok()
        .and_then(|id| t.type_decls.get(id)?.as_ref())
        .is_some_and(|decl| {
            decl.item_meta.is_local
                && decl.kind["Struct"]
                    .as_array()
                    .is_some_and(|fields| fields.iter().all(|f| simple(&f["ty"])))
        });
    // Ordinary record methods (including the counter's bool argument)
    // have a storage plan already. Only take records with a private enum
    // argument that must be split into its active scalar fields.
    let enum_parameter = index(&d.signature["inputs"][1]["Untagged"]["Adt"]["id"])
        .ok()
        .and_then(|id| t.type_decls.get(id)?.as_ref())
        .is_some_and(|decl| {
            decl.item_meta.is_local
                && decl.kind["Enum"].as_array().is_some_and(|arms| {
                    arms.iter().any(|arm| {
                        arm["fields"]
                            .as_array()
                            .is_some_and(|fields| !fields.is_empty())
                    })
                })
        });
    (d.item_meta.is_local
        && r[2] == "Mut"
        && (simple(&r[1]) || local_record && enum_parameter)
        && (d.signature["output"] == unit() || simple(&d.signature["output"])))
    .then_some(i)
}

fn has_call(t: &llbc::Translated, block: &Value, arg: Option<usize>) -> bool {
    block["statements"].as_array().is_some_and(|a| {
        a.iter().any(|s| {
            let k = &s["kind"];
            if let Some(c) = k.get("Call") {
                return target(t, c).is_some()
                    && arg.is_none_or(|i| c["call"]["args"][1]["Move"]["kind"]["Local"] == i);
            }
            k.get("Loop").is_some_and(|b| has_call(t, b, arg))
                || k["Switch"]["branches"]
                    .as_array()
                    .is_some_and(|bs| bs.iter().any(|b| has_call(t, b, arg)))
        })
    })
}

pub(crate) fn enum_argument(t: &llbc::Translated, d: &llbc::Declaration, slot: usize) -> bool {
    has_call(t, &d.body["Structured"]["body"], Some(slot))
}

pub(crate) fn lower(source: &mut llbc::Source, input: &[u8], roots: &[String]) -> Result<()> {
    let t = &source.translated;
    let mut raw = None;
    let mut updates = Vec::new();
    for (id, d) in t.fun_decls.iter().enumerate() {
        let Some(d) = d else { continue };
        if d.src != "Normal"
            || !d.item_meta.is_local
            || !d
                .item_meta
                .name
                .last()
                .and_then(llbc::PathPart::ident)
                .is_some_and(|name| roots.iter().any(|r| r == name))
            || !has_call(t, &d.body["Structured"]["body"], None)
        {
            continue;
        }
        // Only decode extra erased metadata for an actual selected call.
        let doc = match raw {
            Some(ref value) => value,
            None => raw.insert(
                serde_json::from_slice::<llbc::wire::File>(input).map_err(|e| e.to_string())?,
            ),
        };
        let table = &doc.translated;
        let original = &table["fun_decls"][id];
        checked_item(original)?;
        if d.def_id != id || original["body"] != d.body {
            return Err(REFUSAL.into());
        }
        let mut body = d.body.clone();
        let b = &mut body["Structured"];
        let mut cx = Context {
            t,
            table,
            formals: index(&b["locals"]["arg_count"])?,
            bound: index(&b["bound_body_regions"])?,
            locals: array(&b["locals"]["locals"])?.to_vec(),
            original: &d.body,
            rewritten: BTreeSet::new(),
        };
        if cx.formals != array(&d.signature["inputs"])?.len() || cx.locals.len() <= cx.formals {
            return Err(REFUSAL.into());
        }
        storage::slots(&b["body"], &|i| i < cx.locals.len())?;
        cx.block(&mut b["body"])?;
        // Keep storage markers and all old slot numbers stable. Only slots
        // whose two place uses have both been eliminated can be made inert.
        for i in cx.rewritten {
            cx.locals[i]["ty"] = json!({"Untagged":{"Scalar":"Bool"}});
        }
        b["locals"]["locals"] = Value::Array(cx.locals);
        updates.push((id, body));
    }
    for (id, body) in updates {
        source.translated.fun_decls[id]
            .as_mut()
            .ok_or(REFUSAL)?
            .body = body;
    }
    Ok(())
}

struct Context<'a> {
    t: &'a llbc::Translated,
    table: &'a Value,
    original: &'a Value,
    formals: usize,
    bound: usize,
    locals: Vec<Value>,
    rewritten: BTreeSet<usize>,
}

enum Argument {
    Scalar(Value),
    Variant(Variant),
}

struct Variant {
    ty: Value,
    count: usize,
    tag: usize,
    fields: Vec<Value>,
}

fn statement(template: &Value, kind: Value) -> Value {
    let mut s = template.clone();
    s["kind"] = kind;
    s
}

impl Context<'_> {
    fn fresh(&mut self, ty: &Value) -> Result<Value> {
        let i = self.locals.len();
        if !simple(ty) || i >= LIMIT {
            return Err(REFUSAL.into());
        }
        let mut local = self.locals[0].clone();
        local["ty"] = ty.clone();
        local["index"] = json!(i);
        local["name"] = Value::Null;
        self.locals.push(local);
        Ok(place(i, ty))
    }

    fn block(&mut self, block: &mut Value) -> Result<()> {
        let mut output = Vec::new();
        let mut pending =
            std::mem::take(block["statements"].as_array_mut().ok_or(REFUSAL)?).into_iter();
        while let Some(mut stmt) = pending.next() {
            let k = &mut stmt["kind"];
            if self.named_loan(k, pending.as_mut_slice())? {
                continue;
            }
            if let Some(c) = k.get("Call")
                && let Some(id) = target(self.t, c)
            {
                self.expand(&mut output, c, id)?;
                continue;
            }
            if let Some(b) = k.get_mut("Loop") {
                self.block(b)?;
            } else if let Some(sw) = k.get_mut("Switch") {
                let branches = sw["branches"].as_array_mut().ok_or(REFUSAL)?;
                let count = self.split_loan(branches, pending.as_slice())?;
                if count > 0 {
                    pending.by_ref().take(count).for_each(drop);
                }
                // Two exclusive arms can contain the same moved continuation.
                // Keep slot numbers, but check the two short loans independently.
                let before = self.rewritten.clone();
                let mut rewritten = BTreeSet::<usize>::new();
                for b in branches {
                    self.rewritten.clone_from(&before);
                    self.block(b)?;
                    rewritten.extend(&self.rewritten);
                }
                self.rewritten.extend(rewritten);
            }
            output.push(stmt);
        }
        block["statements"] = Value::Array(output);
        Ok(())
    }

    fn layout<'a>(&'a self, ty: &Value, kind: &str) -> Result<&'a [Value]> {
        let a = &ty["Untagged"]["Adt"];
        let id = index(&a["id"])?;
        let d = &self.table["type_decls"][id];
        checked_item(d)?;
        if ty != &json!({"Untagged":{"Adt":{"id":id,"generics":empty_generics(),"builtin":null}}})
            || d["def_id"] != id
            || d["src"] != "Normal"
            || d["ptr_metadata"] != "None"
            || !d["generics"]
                .as_object()
                .is_some_and(|g| g.values().all(|a| a == &json!([])))
        {
            return Err(REFUSAL.into());
        }
        array(&d["kind"][kind])
    }
}

fn lifetime_parameters() -> Value {
    json!({"regions":[{"index":0,"name":null,"variance":"Covariant",
        "mutability":"Unknown","late_bound":true}],"types":[],"const_generics":[],
        "trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}

fn borrow_metadata() -> Value {
    json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit()}}})
}
