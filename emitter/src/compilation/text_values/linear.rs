//! Straight-line immutable text expressions. Keep the source loans and
//! outstanding conditional drops separate from the Core string snapshots.
use super::*;
pub(super) mod closures;
mod literals;
use core_ir::Comparison;
use std::collections::{BTreeMap, BTreeSet};

const FLOW: &str = "invalid text value, loan or move";
const CLEANUP: &str = "invalid text expression cleanup";

/// Pure content operations over one or more borrowed inputs. This hint
/// cannot authorize a method, and does not select mutating String code.
pub(super) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    let Ok(sig) = serde_json::from_value::<l::Signature>(d.signature.clone()) else {
        return false;
    };
    if sig.inputs.is_empty()
        || !sig
            .inputs
            .iter()
            .all(|t| crate::scalar_core::promoted_str::shared_ref(t.get()))
    {
        return false;
    }
    let mut found = false;
    for step in steps {
        let Some(call) = step["kind"].get("Call") else {
            continue;
        };
        let target = &call["call"]["func"]["Regular"]["kind"]["Fun"];
        let Some(Some(f)) = target
            .as_u64()
            .and_then(|i| source.translated.fun_decls.get(i as usize))
        else {
            return false;
        };
        if f.item_meta.is_local {
            return false;
        }
        match f.item_meta.name.last().and_then(l::PathPart::ident) {
            Some("eq" | "ne" | "clone" | "to_string" | "to_owned") => found = true,
            Some("deref" | "add" | "contains" | "starts_with" | "ends_with") => {}
            _ => return false,
        }
    }
    found
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    View,
    String,
    ViewLoan,
    StringLoan,
    Bool,
}

#[derive(Clone, Copy)]
struct Binding {
    value: ValueId,
    kind: Kind,
    owner: Option<usize>,
}

fn header(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    frame: Frame<'_>,
) -> Result<(u64, Value)> {
    let body = &d.body["Structured"];
    let bound = body["bound_body_regions"].as_u64().ok_or(FLOW)?;
    let arity = frame.arity;
    if arity == 0
        || frame.locals.len() <= arity
        || d.body.as_object().is_none_or(|o| o.len() != 1)
        || !frame.locals.iter().enumerate().all(|(i, slot)| {
            slot["index"] == i
                && slot["borrowck_constraints"] == json!([])
                && slot["drop_flag_for"] == Value::Null
                && (!(1..=arity).contains(&i) || slot["mutable"] == false)
        })
    {
        return Err(FLOW.into());
    }
    let view_id = id(&frame.ty(1)["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"])?;
    text.standalone_text(source, view_id)?;
    let view = adt(view_id, Some("Str"), &[]);
    let mut generics = nominals::binders(false);
    let mut inputs = Vec::new();
    for n in 0..arity {
        let mut region = nominals::binders(true)["regions"][0].clone();
        region["index"] = json!(n);
        generics["regions"].as_array_mut().unwrap().push(region);
        inputs.push(shared(json!({"Var":{"Free":n}}), &view));
    }
    if json!(d.generics) != generics
        || d.signature != nominals::signature(&inputs.iter().collect::<Vec<_>>(), frame.ty(0))
    {
        return Err(FLOW.into());
    }
    for n in 1..=arity {
        let r = &frame.ty(n)["Untagged"]["Ref"][0];
        if !r["Body"]
            .as_u64()
            .is_some_and(|i| i < bound && *r == json!({"Body":i}))
            || *frame.ty(n) != shared(r.clone(), &view)
        {
            return Err(FLOW.into());
        }
    }
    Ok((bound, view))
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    frame: Frame<'_>,
) -> Result<Function> {
    let arity = frame.arity;
    let (bound, view) = header(source, d, text, frame)?;
    let string = frame
        .locals
        .iter()
        .map(|slot| &slot["ty"])
        .find(|ty| ty["Untagged"].get("Adt").is_some());
    if let Some(s) = string {
        checked_string(source, text, s)?;
    }
    let mut state = State::new(source, frame, bound, view, string);
    if string.is_some()
        && state
            .frame
            .locals
            .iter()
            .skip(1)
            .any(|s| Some(&s["ty"]) == string)
    {
        state.glue = Some(text.standard_destructor(source)?);
        state.panic = l::generated_destruct::panic_in_cleanup(source)?;
    }
    for i in 1..=arity {
        state.live.insert(i);
        state.bind(
            i,
            Binding {
                value: ValueId(i - 1),
                kind: Kind::View,
                owner: None,
            },
        )?;
    }
    let promoted = literals::plan(&mut state, d)?;
    let program = state.frame.steps;
    let Some((ret, steps)) = program.split_last() else {
        return Err(FLOW.into());
    };
    for (i, step) in steps.iter().enumerate() {
        if let Some(text) = promoted.get(&i) {
            let dest = state.local(&step["kind"]["Assign"][0])?;
            let value = state.emit(Operation::Literal(core_ir::Value::Str(text.clone().into())));
            state.bind(
                dest,
                Binding {
                    value,
                    kind: Kind::ViewLoan,
                    owner: None,
                },
            )?;
        } else {
            state.step(&step["kind"])?;
        }
    }
    if ret["kind"] != "Return"
        || !state.pending.is_empty()
        || state.live != BTreeSet::from([0])
        || state.seen.len() != state.frame.locals.len()
    {
        return Err(FLOW.into());
    }
    let result = state.read(0)?;
    let ty = match result.kind {
        Kind::Bool => Type::Bool,
        Kind::String => Type::String,
        _ => return Err(FLOW.into()),
    };
    Ok(Function {
        parameters: vec![Type::Str; arity],
        result: ty,
        blocks: vec![Block {
            parameters: (0..arity).map(|i| (ValueId(i), Type::Str)).collect(),
            instructions: state.code,
            terminator: Terminator::Return(result.value),
        }],
    })
}

struct State<'a> {
    source: &'a l::Source,
    frame: Frame<'a>,
    bound: u64,
    value_base: usize,
    cleanup_slots: Vec<usize>,
    view: Value,
    string: Option<&'a Value>,
    glue: Option<usize>,
    panic: Option<usize>,
    live: BTreeSet<usize>,
    seen: BTreeSet<usize>,
    values: BTreeMap<usize, Binding>,
    pending: Vec<usize>,
    code: Vec<Instruction>,
}

impl<'a> State<'a> {
    fn new(
        source: &'a l::Source,
        frame: Frame<'a>,
        bound: u64,
        view: Value,
        string: Option<&'a Value>,
    ) -> Self {
        State {
            source,
            frame,
            bound,
            value_base: frame.arity,
            cleanup_slots: (1..=frame.arity).collect(),
            view,
            string,
            glue: None,
            panic: None,
            live: BTreeSet::new(),
            seen: BTreeSet::new(),
            values: BTreeMap::new(),
            pending: vec![],
            code: vec![],
        }
    }
    fn emit(&mut self, operation: Operation) -> ValueId {
        let value = ValueId(self.value_base + self.code.len());
        self.code.push(Instruction {
            result: value,
            operation,
        });
        value
    }
    fn region(&self, r: &Value) -> Result<usize> {
        let n = id(&r["Body"])?;
        if n as u64 >= self.bound || *r != json!({"Body":n}) {
            return Err(FLOW.into());
        }
        Ok(n)
    }
    fn view(&self, ty: &Value) -> bool {
        let r = &ty["Untagged"]["Ref"][0];
        self.region(r).is_ok() && *ty == shared(r.clone(), &self.view)
    }
    fn local(&self, place: &Value) -> Result<usize> {
        let n = id(&place["kind"]["Local"])?;
        if !self.live.contains(&n) || *place != self.frame.place(n) {
            return Err(FLOW.into());
        }
        Ok(n)
    }
    fn read(&self, n: usize) -> Result<Binding> {
        let value = *self.values.get(&n).ok_or(FLOW)?;
        if value.owner.is_some_and(|o| !self.values.contains_key(&o)) {
            return Err(FLOW.into());
        }
        Ok(value)
    }
    fn take(&mut self, operand: &Value) -> Result<Binding> {
        let n = self.local(&operand["Move"])?;
        if *operand != json!({"Move":self.frame.place(n)})
            || self.values.values().any(|v| v.owner == Some(n))
        {
            return Err(FLOW.into());
        }
        let value = self.read(n)?;
        self.values.remove(&n);
        Ok(value)
    }
    fn bind(&mut self, n: usize, v: Binding) -> Result<()> {
        let ty = self.frame.ty(n);
        let correct = match v.kind {
            Kind::Bool => *ty == json!({"Untagged":{"Scalar":"Bool"}}),
            Kind::View => self.view(ty),
            Kind::String => self.string == Some(ty),
            Kind::StringLoan | Kind::ViewLoan => {
                let fields = &ty["Untagged"]["Ref"];
                self.region(&fields[0])?;
                *ty == shared(fields[0].clone(), &fields[1])
                    && if v.kind == Kind::StringLoan {
                        self.string == Some(&fields[1])
                    } else {
                        self.view(&fields[1])
                    }
            }
        };
        if !correct || !self.seen.insert(n) {
            return Err(FLOW.into());
        }
        if n != 0 && v.kind == Kind::String {
            self.pending.push(n);
        }
        self.values.insert(n, v);
        Ok(())
    }
    fn assign(&mut self, rhs: &Value) -> Result<Binding> {
        if let Some(usage) = rhs.get("Use") {
            if let Some(copy) = usage[0].get("Copy") {
                let n = self.local(&copy[0])?;
                let v = self.read(n)?;
                if v.kind != Kind::View
                    || *rhs != json!({"Use":[{"Copy":[self.frame.place(n),copy[1]]},"Yes"]})
                    || !crate::scalar_core::owned_text::projected_mut::schedule::shared_str_copy(
                        self.source,
                        &copy[1],
                        &self.view,
                        self.bound,
                    )
                {
                    return Err(FLOW.into());
                }
                return Ok(v);
            }
            let v = self.take(&usage[0])?;
            if v.kind != Kind::String || *rhs != json!({"Use":[usage[0],"Yes"]}) {
                return Err(FLOW.into());
            }
            return Ok(v);
        }
        let loan = &rhs["Ref"];
        let place = &loan["place"];
        let projection = &place["kind"]["Projection"];
        let deref = projection.is_array();
        let n = self.local(if deref { &projection[0] } else { place })?;
        let source = self.read(n)?;
        let (kind, owner) = match (source.kind, deref) {
            (Kind::View, false) => (Kind::ViewLoan, Some(n)),
            (Kind::String, false) => (Kind::StringLoan, Some(n)),
            (Kind::StringLoan | Kind::View, true) => (source.kind, source.owner),
            (Kind::ViewLoan, true) if source.owner.is_none() => (Kind::ViewLoan, None),
            _ => return Err(FLOW.into()),
        };
        if deref {
            let inner = if kind == Kind::ViewLoan {
                if !self.view(&place["ty"]) {
                    return Err(FLOW.into());
                }
                &place["ty"]
            } else {
                &self.frame.ty(n)["Untagged"]["Ref"][1]
            };
            if *place != json!({"kind":{"Projection":[self.frame.place(n),"Deref"]},"ty":inner}) {
                return Err(FLOW.into());
            }
        }
        let metadata = if kind == Kind::View {
            json!({"Read":{"kind":{"Projection":[self.frame.place(n),"PtrMetadata"]},
                "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}}})
        } else {
            let unit = &loan["ptr_metadata"]["Const"]["Untagged"]["ty"];
            nominals::unit(self.source, unit)?;
            json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}})
        };
        if *rhs != json!({"Ref":{"place":place,"kind":"Shared","ptr_metadata":metadata}}) {
            return Err(FLOW.into());
        }
        Ok(Binding {
            value: source.value,
            kind,
            owner,
        })
    }

    fn call(&mut self, site: &Value) -> Result<()> {
        let call = &site["call"];
        let target = &call["func"]["Regular"];
        let args = call["args"].as_array().ok_or(FLOW)?;
        let index = id(&target["kind"]["Fun"])?;
        let generics = &target["generics"];
        let dest = self.local(&site["dest"])?;
        if *site
            != json!({"call":{"func":{"Regular":{"kind":{"Fun":index},"generics":generics}},
            "args":args,"safety":"Inherit"},"dest":self.frame.place(dest),"on_unwind":site["on_unwind"]})
        {
            return Err(FLOW.into());
        }
        self.unwind(&site["on_unwind"], false)?;
        let method = nominals::function(self.source, index)?;
        let name = method
            .item_meta
            .name
            .last()
            .and_then(l::PathPart::ident)
            .ok_or(FLOW)?;
        let values = args
            .iter()
            .map(|a| self.take(a))
            .collect::<Result<Vec<_>>>()?;
        let regions = generics["regions"].as_array().ok_or(FLOW)?;
        for r in regions {
            self.region(r)?;
        }
        let (operation, kind, owner) = match (name, values.as_slice()) {
            ("eq" | "ne", [a, b])
                if matches!(a.kind, Kind::StringLoan | Kind::ViewLoan)
                    && matches!(b.kind, Kind::StringLoan | Kind::ViewLoan) =>
            {
                let borrowed = a.kind == Kind::ViewLoan;
                let (ty, left, right) = if a.kind == b.kind {
                    let actual = if borrowed {
                        &self.view
                    } else {
                        self.string.ok_or(FLOW)?
                    };
                    methods::equality(self.source, method, generics, actual, borrowed, name)?;
                    (
                        if borrowed { Type::Str } else { Type::String },
                        a.value,
                        b.value,
                    )
                } else {
                    methods::mixed_equality(
                        self.source,
                        method,
                        generics,
                        &self.view,
                        self.string.ok_or(FLOW)?,
                        borrowed,
                        name,
                    )?;
                    let mut view = |v: &Binding| {
                        if v.kind == Kind::StringLoan {
                            self.emit(Operation::StringAsStr(v.value))
                        } else {
                            v.value
                        }
                    };
                    (Type::Str, view(a), view(b))
                };
                let op = if name == "eq" {
                    Comparison::Equal
                } else {
                    Comparison::NotEqual
                };
                (
                    Operation::Compare {
                        ty,
                        op,
                        left,
                        right,
                    },
                    Kind::Bool,
                    None,
                )
            }
            ("to_string" | "to_owned", [arg]) if arg.kind == Kind::View => {
                let string = self.string.ok_or(FLOW)?;
                if name == "to_string" {
                    let [r] = regions.as_slice() else {
                        return Err(FLOW.into());
                    };
                    methods::format(
                        self.source,
                        index,
                        generics,
                        &self.view,
                        string,
                        self.region(r)?,
                    )?;
                } else {
                    methods::operation(self.source, method, generics, &self.view, string, name)?;
                }
                (Operation::StringFromStr(arg.value), Kind::String, None)
            }
            ("clone" | "deref", [arg]) if arg.kind == Kind::StringLoan => {
                methods::operation(
                    self.source,
                    method,
                    generics,
                    &self.view,
                    self.string.ok_or(FLOW)?,
                    name,
                )?;
                if name == "clone" {
                    (Operation::Copy(arg.value), Kind::String, None)
                } else {
                    (Operation::StringAsStr(arg.value), Kind::View, arg.owner)
                }
            }
            ("contains" | "starts_with" | "ends_with", [a, b])
                if a.kind == Kind::View && b.kind == Kind::View =>
            {
                let target: l::FunctionRef =
                    serde_json::from_value(target.clone()).map_err(|_| FLOW)?;
                let view = id(&self.view["Untagged"]["Adt"]["id"])?;
                let kind = crate::scalar_core::owned_text::prefix::search::target(
                    self.source,
                    &target,
                    view,
                    self.bound,
                )?;
                (
                    Operation::StrSearch {
                        kind,
                        text: a.value,
                        needle: b.value,
                    },
                    Kind::Bool,
                    None,
                )
            }
            ("add", [a, b]) if a.kind == Kind::String && b.kind == Kind::View => {
                methods::operation(
                    self.source,
                    method,
                    generics,
                    &self.view,
                    self.string.ok_or(FLOW)?,
                    name,
                )?;
                (
                    Operation::StringAppendStr {
                        owned: a.value,
                        view: b.value,
                    },
                    Kind::String,
                    None,
                )
            }
            _ => return Err(FLOW.into()),
        };
        let value = self.emit(operation);
        self.bind(dest, Binding { kind, value, owner })
    }

    fn release(&self, d: &Value, n: usize, cleanup: bool) -> Result<()> {
        let region = &d["fn_ptr"]["generics"]["regions"][0];
        self.region(region)?;
        if *d
            != json!({"place":self.frame.place(n),"kind":"Conditional",
            "fn_ptr":{"kind":{"Fun":self.glue.ok_or(CLEANUP)?},"generics":json!({"regions":[region],"types":[],"const_generics":[],"trait_refs":[]})},
            "on_unwind":d["on_unwind"]})
        {
            return Err(CLEANUP.into());
        }
        self.unwind(&d["on_unwind"], cleanup)
    }
    fn unwind(&self, block: &Value, terminate: bool) -> Result<()> {
        let mut steps = block["statements"]
            .as_array()
            .ok_or(CLEANUP)?
            .iter()
            .map(|s| &s["kind"]);
        if !terminate {
            for &n in self.pending.iter().rev() {
                let step = steps.next().ok_or(CLEANUP)?;
                if step.as_object().is_none_or(|o| o.len() != 1) {
                    return Err(CLEANUP.into());
                }
                self.release(&step["Drop"], n, true)?;
            }
        }
        for &n in self.cleanup_slots.iter().rev() {
            if steps.next() != Some(&json!({"StorageDead":n})) {
                return Err(CLEANUP.into());
            }
        }
        let end = if terminate {
            json!({"UnwindTerminate":["InCleanup",{"id":self.panic.ok_or(CLEANUP)?,"generics":args(&[])}]})
        } else {
            json!("UnwindResume")
        };
        if steps.next() != Some(&end) || steps.next().is_some() {
            return Err(CLEANUP.into());
        }
        Ok(())
    }
    fn step(&mut self, kind: &Value) -> Result<()> {
        let fields = kind.as_object().ok_or(FLOW)?;
        if fields.len() != 1 {
            return Err(FLOW.into());
        }
        let (name, v) = fields.iter().next().ok_or(FLOW)?;
        match name.as_str() {
            "StorageLive" => {
                let n = id(v)?;
                if n >= self.frame.locals.len() || self.seen.contains(&n) || !self.live.insert(n) {
                    return Err(FLOW.into());
                }
            }
            "StorageDead" => {
                let n = id(v)?;
                if !self.live.remove(&n)
                    || self.values.values().any(|x| x.owner == Some(n))
                    || self
                        .values
                        .remove(&n)
                        .is_some_and(|x| x.kind == Kind::String)
                {
                    return Err(FLOW.into());
                }
                // A move can initialize the destination before its source
                // temporary ends. Only a vacated String can reach this point.
                if let Some(i) = self.pending.iter().position(|&slot| slot == n) {
                    self.pending.remove(i);
                }
            }
            "Borrowck" => {
                let n = self.local(&v["FakeRead"])?;
                if *v != json!({"FakeRead":self.frame.place(n)}) {
                    return Err(FLOW.into());
                }
                self.read(n)?;
            }
            "Assign" => {
                let Some([dest, rhs]) = v.as_array().map(Vec::as_slice) else {
                    return Err(FLOW.into());
                };
                let n = self.local(dest)?;
                let value = if rhs["Ref"]["place"]["kind"].get("Global").is_some() {
                    let text =
                        literals::direct(self.source, &self.view, kind, &self.frame.place(n))?;
                    let value = self.emit(Operation::Literal(core_ir::Value::Str(text.into())));
                    Binding {
                        value,
                        kind: Kind::View,
                        owner: None,
                    }
                } else {
                    self.assign(rhs)?
                };
                self.bind(n, value)?;
            }
            "Call" => self.call(v)?,
            "Drop" => {
                let n = self.local(&v["place"])?;
                if self.pending.pop() != Some(n)
                    || self
                        .values
                        .values()
                        .any(|x| x.owner == Some(n) && x.kind != Kind::View)
                {
                    return Err(CLEANUP.into());
                }
                // Deref temporaries may outlive their last use in storage.
                // Invalidate all of this owner's views at its drop. Any later
                // read is rejected and the slot cannot be bound again.
                self.values.retain(|_, v| v.owner != Some(n));
                self.values.remove(&n);
                self.release(v, n, false)?;
            }
            _ => return Err(FLOW.into()),
        }
        Ok(())
    }
}
