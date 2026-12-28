//! Scalarize private, standard integer range iterators before call discovery.
//! Only the closed constructor → into_iter → two-phase borrow → next → Option
//! match chain disappears. The loop and user body still go through the normal
//! typed CFG and Core validators, including early exits and checked arithmetic.
pub(crate) mod evidence;
mod expand;
use super::{Result, cleanup_free_call, l};
use expand::State;
use serde_json::{Value, json};
use std::collections::BTreeSet;

const REFUSAL: &str = "unsupported integer range iterator";

fn id(value: &Value) -> Option<usize> {
    usize::try_from(value.as_u64()?).ok()
}

fn range_type(decl: &l::TypeDeclaration) -> bool {
    matches!(
        decl.item_meta.lang_item.as_deref(),
        Some("Range" | "RangeInclusiveStruct")
    )
}

fn candidate(t: &l::Translated, ty: &Value) -> bool {
    id(&ty["Untagged"]["Adt"]["id"])
        .and_then(|n| t.type_decls.get(n))
        .and_then(Option::as_ref)
        .is_some_and(range_type)
}

// Count all uses once, including projections, borrows, drops and unwind arms.
// Each private local must have exactly the uses consumed by a single loop.
pub(crate) fn scan(value: &Value, pending: &mut Vec<usize>, counts: &mut [usize]) {
    match value {
        Value::Object(fields) => {
            if let Some(n) = fields.get("Local").and_then(id)
                && let Some(count) = counts.get_mut(n)
            {
                *count += 1;
            }
            if let Some(callee) = fields
                .get("func")
                .and_then(|f| id(&f["Regular"]["kind"]["Fun"]))
            {
                pending.push(callee);
            }
            fields.values().for_each(|v| scan(v, pending, counts));
        }
        Value::Array(values) => values.iter().for_each(|v| scan(v, pending, counts)),
        _ => {}
    }
}

pub(crate) fn desugar(source: &mut l::Source, roots: &[String]) -> Result<()> {
    let t = &source.translated;
    if !t.type_decls.iter().flatten().any(range_type) {
        return Ok(());
    }
    let mut pending = t
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| {
            d.item_meta.is_local
                && d.src == "Normal"
                && d.item_meta
                    .name
                    .last()
                    .and_then(l::PathPart::ident)
                    .is_some_and(|name| roots.iter().any(|root| root == name))
        })
        .map(|d| d.def_id)
        .collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    while let Some(n) = pending.pop() {
        if !seen.insert(n) {
            continue;
        }
        let t = &source.translated;
        let Some(f) = t.fun_decls.get(n).and_then(Option::as_ref) else {
            continue;
        };
        if !f.item_meta.is_local || f.item_meta.is_extern || f.src != "Normal" {
            continue;
        }
        let body = &f.body["Structured"];
        let locals = &body["locals"]["locals"];
        let mut counts = vec![0; locals.as_array().map_or(0, Vec::len)];
        scan(&body["body"], &mut pending, &mut counts);
        if !locals
            .as_array()
            .is_some_and(|ls| ls.iter().any(|v| candidate(t, &v["ty"])))
        {
            continue;
        }
        // Check the original statement/operand syntax, including statements
        // that the expansion replaces, before mutating the private copy.
        serde_json::from_value::<l::Block>(body["body"].clone()).map_err(|_| REFUSAL)?;
        let mut block = body["body"].clone();
        let mut locals = locals.clone();
        let mut context = Context {
            source,
            counts: &counts,
            locals: locals.as_array_mut().ok_or(REFUSAL)?,
            arguments: id(&body["locals"]["arg_count"]).ok_or(REFUSAL)?,
            regions: id(&body["bound_body_regions"]).ok_or(REFUSAL)?,
        };
        context.visit(&mut block).ok_or(REFUSAL)?;
        if context.locals.iter().any(|v| candidate(t, &v["ty"])) {
            return Err(REFUSAL.into());
        }
        let updated =
            &mut source.translated.fun_decls[n].as_mut().ok_or(REFUSAL)?.body["Structured"];
        updated["body"] = block;
        updated["locals"]["locals"] = locals;
    }
    Ok(())
}

/// An exclusive index range has the same type as a standard iterator,
/// but a slice consumes it without calling into_iter or next.
pub(crate) fn usize_index(source: &l::Source, ty: &Value) -> Option<()> {
    let r = Range::identify(source, ty)?;
    let d = source.translated.type_decls.get(r.range_id)?.as_ref()?;
    (!r.inclusive && r.elem == evidence::usize_type() && d.item_meta.has_errors == Some(false))
        .then_some(())
}

/// Reuse the standard range witnesses for a fresh vector loop that also
/// validates the vector owner's cleanup on each iterator call.
pub(crate) fn check_plain_range(
    source: &l::Source,
    ty: &Value,
    into: &Value,
    next: &Value,
    region: &Value,
) -> Option<()> {
    let range = Range::identify(source, ty)?;
    (!range.inclusive).then_some(())?;
    range.iterator(&source.translated, &[], into, next, region)
}

struct Range {
    range_id: usize,
    option_id: usize,
    inclusive: bool,
    one: Value,
    ty: Value,
    elem: Value,
}

struct Context<'a> {
    source: &'a l::Source,
    counts: &'a [usize],
    locals: &'a mut [Value],
    arguments: usize,
    regions: usize,
}

fn place(n: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":n},"ty":ty})
}

struct Adapter {
    name: &'static str,
    id: usize,
    ty: Value,
    call: Value,
    at: usize,
    input: usize,
    stride: Option<Value>,
}

fn range_iterator(t: &l::Translated, mut ty: &Value) -> bool {
    for _ in 0..=2 {
        if candidate(t, ty) {
            return true;
        }
        ty = &ty["Untagged"]["Adt"]["generics"]["types"][0];
    }
    false
}

struct Setup {
    range: Range,
    adapters: Vec<Adapter>,
    at: usize,
    start: Value,
    end: Value,
}

fn operand_type(operand: &Value) -> Option<&Value> {
    Some(if let Some(c) = operand.get("Const") {
        &c["Untagged"]["ty"]
    } else if let Some(c) = operand.get("Copy") {
        &c[0]["ty"]
    } else {
        &operand.get("Move").or_else(|| operand.get("Read"))?["ty"]
    })
}

impl Context<'_> {
    fn visit(&mut self, block: &mut Value) -> Option<()> {
        let stmts = block.get_mut("statements")?.as_array_mut()?;
        let mut output: Vec<Value> = Vec::with_capacity(stmts.len());
        for mut stmt in std::mem::take(stmts) {
            let mut retire = vec![];
            let kind = stmt.get_mut("kind")?;
            if let Some(switch) = kind.get_mut("Switch") {
                for b in switch.get_mut("branches")?.as_array_mut()? {
                    self.visit(b)?;
                }
            } else if let Some(body) = kind.get_mut("Loop") {
                self.visit(body)?;
                if let Some(setup) = output.last()
                    && range_iterator(&self.source.translated, &setup["kind"]["Assign"][0]["ty"])
                {
                    retire =
                        self.lower(&mut output, body.get_mut("statements")?.as_array_mut()?)?;
                }
            }
            output.push(stmt);
            output.extend(retire);
        }
        *stmts = output;
        Some(())
    }

    fn private(&self, n: usize, ty: &Value, occurrences: usize) -> Option<()> {
        let local = self.locals.get(n)?;
        (n > self.arguments
            && local["index"] == n
            && &local["ty"] == ty
            && self.counts[n] == occurrences)
            .then_some(())
    }

    fn call<'a>(&self, value: &'a Value, dest: &Value) -> Option<&'a Value> {
        let call: l::CallStatement = serde_json::from_value(value.clone()).ok()?;
        cleanup_free_call(&call).ok()?;
        let f = &value["call"]["func"]["Regular"];
        let n = id(&f["kind"]["Fun"])?;
        (&value["dest"] == dest
            && value["call"]["safety"] == "Inherit"
            && f == &json!({"kind":{"Fun":n},"generics":f["generics"]})
            && call.on_unwind.statements.iter().all(
                |s| !matches!(s.kind,l::StatementKind::StorageDead(id) if id>=self.locals.len()),
            ))
        .then_some(f)
    }

    fn region(&self, region: &Value) -> Option<()> {
        let n = id(&region["Body"])?;
        (region == &json!({"Body":n}) && n < self.regions).then_some(())
    }

    fn borrow(
        &self,
        stmt: &Value,
        local: usize,
        base: &Value,
        ty: &Value,
        kind: &str,
    ) -> Option<Value> {
        let out = &self.locals.get(local)?["ty"];
        let region = &out["Untagged"]["Ref"][0];
        self.region(region)?;
        self.private(local, out, 2)?;
        let dest = place(local, out);
        let ptr = json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},
        "ty":{"Untagged":{"Adt":{"id":0,"builtin":"Tuple","generics":{
            "regions":[],"types":[],"const_generics":[],"trait_refs":[]
        }}}}}}});
        (out == &json!({"Untagged":{"Ref":[region,ty,"Mut"]}})
            && stmt["kind"]
                == json!({"Assign":[dest,{"Ref":{"kind":kind,"place":base,"ptr_metadata":ptr}}]}))
        .then_some(dest)
    }

    // Walk backwards from the moved IntoIterator argument. Keeping exact
    // producer indices lets us leave all endpoint and stride evaluations in
    // their original order, even when those evaluations can panic.
    fn setup(&self, before: &[Value], mut dest: Value) -> Option<Setup> {
        let t = &self.source.translated;
        let mut adapters = vec![];
        let mut stop = before.len();
        let (at, range, args) = loop {
            let at = before[..stop].iter().rposition(|s| {
                let k = &s["kind"];
                k["Assign"][0] == dest || k["Call"]["dest"] == dest
            })?;
            let init = &before[at]["kind"];
            if candidate(t, &dest["ty"]) {
                let range = Range::identify(self.source, &dest["ty"])?;
                let args = if range.inclusive {
                    let ctor = self.call(&init["Call"], &dest)?;
                    range.constructor(t, ctor)?;
                    &init["Call"]["call"]["args"]
                } else {
                    let args = &init["Assign"][1]["Aggregate"][1];
                    let kind = json!({"Adt":[range.ty["Untagged"]["Adt"],null,null]});
                    (init == &json!({"Assign":[dest,{"Aggregate":[kind,args]}]})).then_some(())?;
                    args
                };
                break (at, range, args);
            }
            let call = self.call(&init["Call"], &dest)?;
            let args = init["Call"]["call"]["args"].as_array()?;
            let input = &args.first()?["Move"];
            let n = id(&input["kind"]["Local"])?;
            self.private(n, &input["ty"], 2)?;
            if input != &place(n, &input["ty"]) || adapters.len() >= 2 {
                return None;
            }
            let (name, adapter_id) =
                ["rev", "step_by", "enumerate"]
                    .into_iter()
                    .find_map(|name| {
                        evidence::adapter_type(t, &dest["ty"], name).map(|id| (name, id))
                    })?;
            if dest["ty"] != evidence::nominal(adapter_id, &input["ty"]) {
                return None;
            }
            let stride = match (name, args.as_slice()) {
                ("step_by", [_, step]) if operand_type(step)? == &evidence::usize_type() => {
                    Some(step.clone())
                }
                ("rev" | "enumerate", [_]) => None,
                _ => return None,
            };
            adapters.push(Adapter {
                name,
                id: adapter_id,
                ty: dest["ty"].clone(),
                call: call.clone(),
                at,
                input: n,
                stride,
            });
            dest = input.clone();
            stop = at;
        };
        adapters.reverse();
        let shape = adapters.iter().map(|a| a.name).collect::<Vec<_>>();
        match shape.as_slice() {
            [] | ["rev" | "enumerate"] | ["rev", "enumerate"] => {}
            ["step_by"] if range.elem["Untagged"]["Scalar"]["Integer"]["Unsigned"] == "U32" => {}
            _ => return None,
        }
        let [start, end] = args.as_array()?.as_slice() else {
            return None;
        };
        if operand_type(start)? != &range.elem || operand_type(end)? != &range.elem {
            return None;
        }
        Some(Setup {
            range,
            adapters,
            at,
            start: start.clone(),
            end: end.clone(),
        })
    }

    fn lower(&mut self, prefix: &mut Vec<Value>, body: &mut Vec<Value>) -> Option<Vec<Value>> {
        let [before @ .., into, dead, live, setup] = prefix.as_slice() else {
            return None;
        };
        let [
            item_live,
            loan_live,
            base_live,
            first,
            second,
            next,
            loan_dead,
            guard,
            ..,
        ] = body.as_slice()
        else {
            return None;
        };
        let it = &setup["kind"]["Assign"][0];
        let ty = &it["ty"];
        let cursor = id(&dead["kind"]["StorageDead"])?;
        let end = id(&into["kind"]["Call"]["dest"]["kind"]["Local"])?;
        let active = id(&live["kind"]["StorageLive"])?;
        let item = id(&item_live["kind"]["StorageLive"])?;
        let loan = id(&loan_live["kind"]["StorageLive"])?;
        let base = id(&base_live["kind"]["StorageLive"])?;
        for n in [cursor, end, active] {
            self.private(n, ty, 2)?;
        }
        let a = place(cursor, ty);
        let b = place(end, ty);
        let plan = self.setup(before, a.clone())?;
        let r = &plan.range;
        // The constructor must execute in a live, fresh temporary. Later
        // storage kills are checked when relocating these private markers.
        for slot in [cursor, end]
            .into_iter()
            .chain(plan.adapters.iter().map(|a| a.input))
        {
            let marker = before[..plan.at]
                .iter()
                .rev()
                .map(|s| &s["kind"])
                .find(|k| k["StorageLive"] == slot || k["StorageDead"] == slot)?;
            if marker["StorageLive"] != slot {
                return None;
            }
        }
        let roles = [cursor, end, active, item, loan, base];
        let mut private = BTreeSet::from(roles);
        if private.len() != roles.len()
            || !plan
                .adapters
                .iter()
                .all(|stage| private.insert(stage.input))
        {
            return None;
        }
        let enumerate = plan.adapter("enumerate");
        let option_ty = evidence::nominal(
            r.option_id,
            &if enumerate.is_some() {
                evidence::enumerated(&r.elem)
            } else {
                r.elem.clone()
            },
        );
        let uses = *self.counts.get(item)?;
        let payloads = uses.checked_sub(2)?;
        if payloads > 1 + usize::from(enumerate.is_some()) {
            return None;
        }
        self.private(item, &option_ty, uses)?;
        let opt = place(item, &option_ty);
        let into_fn = self.call(&into["kind"]["Call"], &b)?;
        if into["kind"]["Call"]["call"]["args"] != json!([{"Move":a}])
            || it != &place(active, ty)
            || setup["kind"] != json!({"Assign":[it,{"Use":[{"Move":b},"Yes"]}]})
            || loan_dead["kind"] != json!({"StorageDead":loan})
        {
            return None;
        }
        let parent = self.borrow(first, base, it, ty, "Mut")?;
        let deref = json!({"kind":{"Projection":[parent,"Deref"]},"ty":ty});
        let argument = self.borrow(second, loan, &deref, ty, "TwoPhaseMut")?;
        let next_fn = self.call(&next["kind"]["Call"], &opt)?;
        let region = &next_fn["generics"]["regions"][0];
        self.region(region)?;
        r.iterator(
            &self.source.translated,
            &plan.adapters,
            into_fn,
            next_fn,
            region,
        )?;
        if next["kind"]["Call"]["call"]["args"] != json!([{"Move":argument}])
            || !Range::guard(guard, &opt)
        {
            return None;
        }
        let boolean = json!({"Untagged":{"Scalar":"Bool"}});
        self.locals[active]["ty"] = boolean;
        for n in [cursor, end, item, loan] {
            self.locals[n]["ty"] = r.elem.clone();
        }
        self.locals[base]["ty"] = evidence::usize_type();
        for stage in &plan.adapters {
            self.locals[stage.input]["ty"] = evidence::usize_type();
        }
        let p = |n: usize| place(n, &self.locals[n]["ty"]);
        let state = State {
            cursor: p(cursor),
            end: p(end),
            active: p(active),
            saved: p(item),
            temporary: p(loan),
            index: p(base),
        };
        state.emit_loop(&plan, body, &opt, payloads)?;
        state.emit_setup(&plan, prefix, &private)
    }
}

impl Range {
    fn guard(stmt: &Value, opt: &Value) -> bool {
        let switch = &stmt["kind"]["Switch"];
        let tag = |i: usize| {
            json!([{"Untagged":{
            "kind":{"Discriminant":[opt["ty"]["Untagged"]["Adt"],i]},
            "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}
        }},i])
        };
        switch["data"]
            == json!({"scrutinee":{"Discriminant":opt},"branches":[tag(0),tag(1)],"fallback":null})
            && switch["branches"].as_array().is_some_and(|arms| {
                arms.len() == 2
                    && arms[0]["statements"]
                        .as_array()
                        .is_some_and(|st| st.len() == 1 && st[0]["kind"] == json!({"Break":0}))
                    && arms[1]["statements"] == json!([])
            })
    }
}
