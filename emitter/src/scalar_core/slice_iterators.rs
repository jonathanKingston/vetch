//! Scalarize validated immutable slice and array iteration. The array
//! operands are evaluated once, in order. Only a closed chain of standard
//! shared loans and iterator calls becomes a counted loop. Its body, early
//! exits and checked arithmetic still pass through the ordinary Core CFG.
pub(crate) mod bytes;
mod chain;
mod evidence;
use super::{Result, cleanup_free_call, l, ranges};
pub(super) use chain::match_next;
use ranges::evidence::{arguments, enumerated, nominal, signature, usize_type};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const INVALID: &str = "unsupported immutable array or slice iteration";
const MAX_LENGTH: usize = 32;

fn id(v: &Value) -> Option<usize> {
    usize::try_from(v.as_u64()?).ok()
}
fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn int(width: &str, n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[width,n.to_string()]}},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}}}})
}
fn array(elem: &Value, len: &Value) -> Value {
    json!({"Untagged":{"Array":[elem,len,null]}})
}
fn slice(elem: &Value) -> Value {
    json!({"Untagged":{"Slice":[elem,null]}})
}
fn borrow(region: &Value, base: &Value, access: &str) -> Value {
    json!({"Untagged":{"Ref":[region,base,access]}})
}
fn iter(n: usize, r: &Value, elem: &Value) -> Value {
    let mut ty = nominal(n, elem);
    ty["Untagged"]["Adt"]["generics"]["regions"] = json!([r]);
    ty
}
fn region() -> Value {
    json!({"Body":0})
}
fn place(n: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":n},"ty":ty})
}
fn local(p: &Value) -> Option<usize> {
    id(&p["kind"]["Local"])
}
fn assign(dest: &Value, rhs: &Value) -> Value {
    json!({"kind":{"Assign":[dest,rhs]}})
}
fn copied(p: &Value) -> Value {
    json!({"Copy":[p,null]})
}
fn use_value(dest: &Value, operand: &Value) -> Value {
    assign(dest, &json!({"Use":[operand,"Yes"]}))
}
fn empty() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}

struct Context<'a> {
    t: &'a l::Translated,
    iter: usize,
    option: usize,
    args: usize,
    regions: usize,
    locals: &'a [Value],
    counts: &'a [usize],
    retired: BTreeSet<usize>,
    elements: Vec<usize>,
    input: bool,
    condition: Option<usize>,
}

impl Context<'_> {
    // LLBC's local type, argument and reborrow may have different body
    // regions. Check each index before comparing the underlying shapes.
    fn normalize(&self, v: &mut Value) -> Option<()> {
        match v {
            Value::Object(map) if map.contains_key("Body") => {
                let n = id(map.get("Body")?)?;
                if map.len() != 1 || n >= self.regions {
                    return None;
                }
                *v = region();
            }
            Value::Object(map) => {
                for x in map.values_mut() {
                    self.normalize(x)?;
                }
            }
            Value::Array(xs) => {
                for x in xs {
                    self.normalize(x)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    fn normalized(&self, v: &Value) -> Option<Value> {
        let mut out = v.clone();
        self.normalize(&mut out)?;
        Some(out)
    }

    fn checked(&self, p: &Value, shape: &Value) -> Option<usize> {
        let n = local(p)?;
        let decl = self.locals.get(n)?;
        (p == &place(n, &decl["ty"]) && self.normalized(&decl["ty"])? == *shape).then_some(n)
    }

    fn take(&mut self, p: &Value, shape: &Value, uses: usize) -> Option<usize> {
        let n = self.checked(p, shape)?;
        (n > self.args && self.counts[n] == uses && self.retired.insert(n)).then_some(n)
    }
}

/// Reuse the precise standard-method evidence for public, live receivers.
/// The caller checks every argument place, loan, cleanup and loop edge.
pub(super) fn checked_chain(
    t: &l::Translated,
    regions: usize,
    option: usize,
    adapter: Option<(usize, &Value, &Value, &Value)>,
    slice_into: Option<&Value>,
    next: &Value,
) -> Option<usize> {
    let context = Context {
        t,
        iter: evidence::iterator_type(t)?,
        option,
        args: 1,
        regions,
        locals: &[],
        counts: &[],
        retired: BTreeSet::new(),
        elements: vec![],
        input: true,
        condition: None,
    };
    if let Some((id, iter, enumerate, into)) = adapter {
        context.inherent(iter, false)?;
        context.enumeration(id, enumerate, into, next)?;
    } else {
        if let Some(into) = slice_into {
            context.direct(into, false)?;
        }
        context.direct(next, true)?;
    }
    Some(context.iter)
}

// A specialization is private to one compilation and one array length. Every
// reachable use of its old slice signature must be accounted for before the
// declaration is replaced.
pub(crate) fn desugar(source: &mut l::Source, roots: &[String]) -> Result<()> {
    let t = &source.translated;
    if !t
        .type_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.diagnostic_item == "SliceIter")
    {
        return Ok(());
    }
    let mut pending: Vec<_> = t
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| {
            f.item_meta.is_local
                && f.src == "Normal"
                && f.item_meta
                    .name
                    .last()
                    .and_then(l::PathPart::ident)
                    .is_some_and(|s| roots.iter().any(|r| r == s))
        })
        .map(|f| f.def_id)
        .collect();
    let mut seen = BTreeSet::new();
    let mut incoming = BTreeMap::new();
    let mut candidates = vec![];
    while let Some(n) = pending.pop() {
        if !seen.insert(n) {
            continue;
        }
        let Some(f) = t.fun_decls.get(n).and_then(Option::as_ref) else {
            continue;
        };
        if !f.item_meta.is_local || f.item_meta.is_extern || f.src != "Normal" {
            continue;
        }
        let body = &f.body["Structured"];
        let Some(vars) = body["locals"]["locals"].as_array() else {
            continue;
        };
        let mut next = vec![];
        let mut counts = vec![0; vars.len()];
        ranges::scan(&body["body"], &mut next, &mut counts);
        for callee in next {
            *incoming.entry(callee).or_insert(0usize) += 1;
            pending.push(callee);
        }
        if vars
            .iter()
            .any(|v| v["ty"]["Untagged"]["Array"][0] == word())
            && vars.iter().any(|v| {
                id(&v["ty"]["Untagged"]["Adt"]["id"])
                    .and_then(|n| t.type_decls.get(n))
                    .and_then(Option::as_ref)
                    .is_some_and(|d| d.item_meta.diagnostic_item == "SliceIter")
            })
        {
            candidates.push((n, counts));
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let mut helpers = BTreeMap::new();
    for (n, counts) in candidates {
        let (body, callees) = rewrite(source, n, &counts, None).ok_or(INVALID)?;
        for (callee, length) in callees {
            let entry = helpers.entry(callee).or_insert((length, 0usize));
            if entry.0 != length {
                return Err(INVALID.into());
            }
            entry.1 += 1;
        }
        source.translated.fun_decls[n].as_mut().ok_or(INVALID)?.body = body;
    }
    for (n, (length, calls)) in helpers {
        if incoming.get(&n) != Some(&calls) {
            return Err(INVALID.into());
        }
        let f = source
            .translated
            .fun_decls
            .get(n)
            .and_then(Option::as_ref)
            .ok_or(INVALID)?;
        let vars = f.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(INVALID)?;
        let mut counts = vec![0; vars.len()];
        ranges::scan(&f.body["Structured"]["body"], &mut vec![], &mut counts);
        let (body, nested) = rewrite(source, n, &counts, Some(length)).ok_or(INVALID)?;
        if !nested.is_empty() {
            return Err(INVALID.into());
        }
        let f = source.translated.fun_decls[n].as_mut().ok_or(INVALID)?;
        f.body = body;
        f.signature = signature(&vec![&word(); length], &word());
        f.generics = serde_json::from_value(empty()).map_err(|_| INVALID)?;
    }
    Ok(())
}

// Validate every original place before erasing the iterator temporaries.
// The expanded form of a private helper also gains new parameters at 2..=N.
fn visit_locals(v: &mut Value, locals: &[Value], extra: Option<usize>) -> Option<()> {
    let limit = locals.len();
    let by = extra.unwrap_or(0);
    match v {
        Value::Object(map) => {
            if extra.is_none()
                && let Some(n) = map.get("kind").and_then(|k| k.get("Local"))
                && map.get("ty")? != &locals.get(id(n)?)?["ty"]
            {
                return None;
            }
            for (key, x) in map {
                if matches!(key.as_str(), "Local" | "StorageLive" | "StorageDead") {
                    let n = id(x)?;
                    if n >= limit + by {
                        return None;
                    }
                    if n > 1 && by > 0 {
                        *x = if n >= limit {
                            json!(n - limit + 2)
                        } else {
                            json!(n + by)
                        };
                    }
                } else {
                    visit_locals(x, locals, extra)?;
                }
            }
        }
        Value::Array(values) => {
            for x in values {
                visit_locals(x, locals, extra)?;
            }
        }
        _ => {}
    }
    Some(())
}

type Rewrite = (Value, Vec<(usize, usize)>);
fn rewrite(
    source: &l::Source,
    n: usize,
    counts: &[usize],
    input: Option<usize>,
) -> Option<Rewrite> {
    let t = &source.translated;
    let f = t.fun_decls.get(n)?.as_ref()?;
    let mut updated = f.body.clone();
    let b = &mut updated["Structured"];
    let args = id(&b["locals"]["arg_count"])?;
    let regions = id(&b["bound_body_regions"])?;
    let locals = b["locals"]["locals"].as_array()?.clone();
    if f.def_id != n || !locals.iter().enumerate().all(|(i, v)| v["index"] == i) {
        return None;
    }
    serde_json::from_value::<l::StructuredBody>(b.clone()).ok()?;
    visit_locals(&mut b["body"], &locals, None)?;
    let rows = b["body"]["statements"].as_array_mut()?;
    let (owner, start, operands, slots) = if let Some(length) = input {
        // Leave the formal input in slot 1. The extra parameters are inserted
        // after it once the original local identities have been checked.
        if args != 1
            || counts.get(1) != Some(&1)
            || locals.get(1)?["mutable"] != false
            || !evidence::private_slice(f)
        {
            return None;
        }
        (
            1,
            None,
            vec![],
            std::iter::once(1)
                .chain(locals.len()..locals.len() + length - 1)
                .collect::<Vec<_>>(),
        )
    } else {
        let (start, assign) = rows
            .iter()
            .enumerate()
            .map(|(i, s)| (i, &s["kind"]["Assign"]))
            .find(|(_, a)| a[1]["Aggregate"][0]["Array"][0] == word())?;
        let owner = local(&assign[0])?;
        let operands = assign[1]["Aggregate"][1].as_array()?.clone();
        let len = operands.len();
        let ty = array(&word(), &int("Usize", len));
        let var = locals.get(owner)?;
        if !(1..=MAX_LENGTH).contains(&len)
            || owner <= args
            || var["ty"] != ty
            || var["mutable"] != false
            || !rows[..start]
                .iter()
                .any(|s| s["kind"]["StorageLive"] == owner)
            || assign[0] != place(owner, &ty)
            || assign[1] != json!({"Aggregate":[ty["Untagged"],operands]})
            || !operands.iter().all(|v| {
                (v["Move"]["ty"] == word() && local(&v["Move"]).is_some())
                    || v["Const"]["Untagged"]["ty"] == word()
            })
        {
            return None;
        }
        let slots = std::iter::once(owner)
            .chain(locals.len()..locals.len() + len - 1)
            .collect();
        (owner, Some(start), operands, slots)
    };
    let mut context = Context {
        t,
        iter: evidence::iterator_type(t)?,
        option: l::option_schema::identify(source).ok()??,
        args,
        regions,
        locals: &locals,
        counts,
        retired: BTreeSet::new(),
        elements: slots,
        input: input.is_some(),
        condition: None,
    };
    let iteration = rows.iter().position(|s| s["kind"].get("Loop").is_some())?;
    let mut callees = vec![];
    if start.is_some() {
        let mut i = rows.len();
        while i > iteration + 1 {
            i -= 1;
            let call = &rows[i]["kind"]["Call"];
            if call["call"]["args"][0]["Move"]["ty"]["Untagged"]["Ref"][1]["Untagged"]
                .get("Slice")
                .is_some()
            {
                callees.push((context.specialize(rows, i)?, context.elements.len()));
                i = i.checked_sub(4)?;
            }
        }
    }
    context.iteration(rows)?;
    let mut vars = locals.clone();
    context.retired.insert(owner);
    for slot in &context.retired {
        vars[*slot]["ty"] = word();
    }
    vars[context.condition?]["ty"] = json!({"Untagged":{"Scalar":"Bool"}});
    if let Some(start) = start {
        let fake = rows.iter().position(|s| {
            s["kind"]["Borrowck"]["FakeRead"] == place(owner, &locals[owner]["ty"])
        })?;
        if fake <= start || fake >= iteration || counts[owner] != 3 + callees.len() {
            return None;
        }
        rows[fake]["kind"]["Borrowck"]["FakeRead"] = place(owner, &word());
        let mut binds = vec![];
        for (slot, operand) in context.elements.iter().copied().zip(operands) {
            if slot != owner {
                vars.push(json!({"index":slot,"ty":word(),"name":null,"mutable":false}));
                binds.push(json!({"kind":{"StorageLive":slot}}));
            }
            binds.push(use_value(&place(slot, &word()), &operand));
        }
        rows.splice(start..=start, binds);
    } else {
        let len = input?;
        // The specialized loop is linked after reindexing the old locals.
        for var in vars.iter_mut().skip(2) {
            var["index"] = json!(id(&var["index"])? + len - 1);
        }
        vars.splice(
            2..2,
            (2..=len).map(|i| json!({"index":i,"ty":word(),"name":null,"mutable":false})),
        );
        b["locals"]["arg_count"] = json!(len);
    }
    b["locals"]["locals"] = Value::Array(vars);
    Some((updated, callees))
}
