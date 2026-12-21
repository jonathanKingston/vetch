//! Scalar replacement of a private, single-field struct. References carry
//! the local that owns the field at borrow time. Reassigning the pointer
//! used to obtain one never changes a previously reserved field.
use super::{BoundarySpec, Manifest, word_vectors};
use crate::{
    llbc as l,
    scalar_core::{
        RecordContext, dispatch_prefix::nominals, optional_drops, owned_text, promoted_str,
        readonly_host_leaf, wire_drop,
    },
};
use core_ir::{self as c, Type, ValueId};
use serde_json::{Value, json};
use std::collections::BTreeSet;

mod text;
pub(in crate::compilation) use text::push_declaration;
type Result<T> = std::result::Result<T, String>;
const BAD: &str = "invalid private record field, storage or reborrow";
const CLEANUP: &str = "invalid private record cleanup";

fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn args(regions: Value) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}
fn loan(base: &Value, r: Value, mode: &str) -> Value {
    json!({"Untagged":{"Ref":[r,base,mode]}})
}
fn slot(i: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":i},"ty":ty})
}
fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .map(|s| s.get("kind").ok_or_else(|| BAD.into()))
        .collect()
}

fn binders(count: usize) -> Value {
    let mut binders = nominals::binders(false);
    binders["regions"]=json!((0..count).map(|index|json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})).collect::<Vec<_>>());
    binders
}

// Route only private local products with field reservations. Other projected
// storage, externally supplied records, and returned products stay separate.
pub(super) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(inputs) = d.signature["inputs"].as_array() else {
        return false;
    };
    let result = &d.signature["output"];
    let scalar = *result == word() && inputs.iter().all(|v| *v == word());
    let text = !inputs.is_empty()
        && index(&result["Untagged"]["Adt"]["id"])
            .ok()
            .and_then(|id| source.translated.type_decls.get(id))
            .and_then(Option::as_ref)
            .is_some_and(|d| d.item_meta.lang_item.as_deref() == Some("String"))
        && inputs
            .iter()
            .all(|v| v["Untagged"]["Ref"][1]["Untagged"]["Adt"]["builtin"] == "Str");
    if !(scalar || text) {
        return false;
    }
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    steps.iter().any(|s| {
        let Some(r) = s["kind"]["Assign"][1].get("Ref") else {
            return false;
        };
        let field = &r["place"]["kind"]["Projection"];
        matches!(r["kind"].as_str(), Some("Mut" | "TwoPhaseMut"))
            && field[1]["Field"] == json!([null, 0])
            && nominals::product(source, &field[0]["ty"]).is_ok_and(|(decl, fields)| {
                !decl.item_meta.attr_info.public && fields.len() == 1 && fields[0]["ty"] == *result
            })
    })
}

pub(in crate::compilation) fn selected(
    source: &l::Source,
    profile: c::PointerWidth,
    manifest: &Manifest,
) -> Result<Option<c::CompilationUnit>> {
    if !matches!(manifest.boundary, BoundarySpec::Scalars) || manifest.roots.is_empty() {
        return Ok(None);
    }
    let roots = manifest
        .roots
        .iter()
        .map(|name| word_vectors::public_root(source, name))
        .collect::<Result<Vec<_>>>();
    let Ok(roots) = roots else { return Ok(None) };
    if !roots.iter().all(|d| candidate(source, d)) {
        return Ok(None);
    }
    let t = &source.translated;
    if !manifest.payload_views.is_empty()
        || t.fun_decls.iter().enumerate().any(|(i, d)| {
            d.as_ref()
                .is_some_and(|d| d.def_id != i || d.item_meta.is_extern)
        })
        || t.type_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_impls
            .iter()
            .flatten()
            .enumerate()
            .any(|(i, d)| !d.is_null() && d["def_id"] != i)
    {
        return Err(BAD.into());
    }
    let mut records = RecordContext {
        shared_profile: Some(profile),
        owned_text: owned_text::Intrinsics::identify(source)?,
        option_drops: optional_drops::Intrinsics::identify(
            source,
            l::option_schema::identify(source)?,
        )?,
        ..RecordContext::default()
    };
    for global in t.global_decls.iter().flatten() {
        if records
            .promoted_globals
            .insert(global.def_id, global)
            .is_some()
        {
            return Err(BAD.into());
        }
    }
    let functions = roots
        .into_iter()
        .map(|d| lower(source, d, &records))
        .collect::<Result<Vec<_>>>()?;
    let boundary = if functions.iter().any(|f| f.result == Type::String) {
        c::Boundary::CheckedRustStrings
    } else {
        c::Boundary::CheckedRustScalars
    };
    let exports = manifest
        .exports
        .iter()
        .map(|e| c::Export {
            name: e.name.clone(),
            function: c::FunctionId(e.function),
        })
        .collect();
    c::CompilationUnit::validate(functions, exports, boundary, profile)
        .map(Some)
        .map_err(|e| e.to_string())
}

#[derive(Clone, Copy)]
enum Binding {
    Scalar(ValueId),
    View(ValueId),
    Record(Option<ValueId>),
    Parent(usize),
    Field(usize, bool),
    Unit,
}

struct Lower<'a, 's> {
    source: &'s l::Source,
    records: &'a RecordContext<'s>,
    release: wire_drop::Releases,
    rows: &'a [Value],
    count: usize,
    bound: usize,
    owner: &'a Value,
    field: &'a Value,
    view: &'a Value,
    text: bool,
    live: Vec<bool>,
    seen: Vec<bool>,
    values: Vec<Option<Binding>>,
    instructions: Vec<c::Instruction>,
    pending_move: Option<(usize, usize)>,
}

fn lower<'a, 's>(
    source: &'s l::Source,
    d: &'a l::Declaration,
    records: &'a RecordContext<'s>,
) -> Result<c::Function> {
    let raw = &d.body["Structured"];
    let rows = raw["locals"]["locals"].as_array().ok_or(BAD)?;
    let inputs = d.signature["inputs"].as_array().ok_or(BAD)?;
    let count = inputs.len();
    let bound = index(&raw["bound_body_regions"])?;
    let field = &d.signature["output"];
    let text = *field != word();
    if rows.len() <= count
        || raw["locals"]["arg_count"] != count
        || rows[0]["ty"] != *field
        || rows[0]["mutable"] != true
        || rows.iter().enumerate().any(|(i, s)| {
            s["index"] != i
                || !s["mutable"].is_boolean()
                || s["borrowck_constraints"] != json!([])
                || s.get("drop_flag_for") != Some(&Value::Null)
        })
        || d.signature != nominals::signature(&inputs.iter().collect::<Vec<_>>(), field)
        || json!(d.generics) != binders(if text { count } else { 0 })
    {
        return Err(BAD.into());
    }
    let steps = kinds(&raw["body"])?;
    let owner = steps
        .iter()
        .find_map(|s| {
            let v = &s["Assign"][1]["Ref"]["place"]["kind"]["Projection"];
            (v[1]["Field"] == json!([null, 0])).then_some(&v[0]["ty"])
        })
        .ok_or(BAD)?;
    let (parent, fields) = nominals::product(source, owner)?;
    if parent.item_meta.attr_info.public
        || fields.len() != 1
        || fields[0]["ty"] != *field
        || fields[0]["is_positional"] != false
        || fields[0]["attr_info"]["public"] != false
    {
        return Err(BAD.into());
    }
    let view = &d.signature["inputs"][0]["Untagged"]["Ref"][1];
    let release = if text {
        text::validate_types(source, records, field, view)?;
        wire_drop::Releases::identify_records(source, records, &BTreeSet::from([parent.def_id]))
    } else {
        let adt = serde_json::from_value(owner["Untagged"]["Adt"].clone()).map_err(|_| BAD)?;
        wire_drop::Releases::require_trivial_element(source, records, &adt)?;
        wire_drop::Releases::default()
    };
    let mut reader = Lower {
        source,
        records,
        release,
        rows,
        count,
        bound,
        owner,
        field,
        view,
        text,
        live: vec![false; rows.len()],
        seen: vec![false; rows.len()],
        values: vec![None; rows.len()],
        instructions: vec![],
        pending_move: None,
    };
    let ty = if text {
        Type::Str
    } else {
        Type::UInt(c::UInt::U32)
    };
    for (i, input) in inputs.iter().enumerate() {
        let slot = i + 1;
        let value = if text {
            if *input != loan(view, json!({"Var":{"Free":i}}), "Shared")
                || rows[slot]["ty"] != loan(view, json!({"Body":slot}), "Shared")
                || slot >= bound
            {
                return Err(BAD.into());
            }
            Binding::View(ValueId(i))
        } else {
            if *input != word() || rows[slot]["ty"] != word() {
                return Err(BAD.into());
            }
            Binding::Scalar(ValueId(i))
        };
        reader.live[slot] = true;
        reader.seen[slot] = true;
        reader.values[slot] = Some(value);
    }
    let Some((last, steps)) = steps.split_last() else {
        return Err(BAD.into());
    };
    if **last != "Return" {
        return Err(BAD.into());
    }
    for &s in steps {
        reader.step(s)?;
    }
    let Some(Binding::Scalar(result)) = reader.values[0] else {
        return Err(BAD.into());
    };
    if reader.live[1..].iter().any(|v| *v) {
        return Err(CLEANUP.into());
    }
    Ok(c::Function {
        parameters: vec![ty; count],
        result: if text { Type::String } else { ty },
        blocks: vec![c::Block {
            parameters: (0..count).map(|i| (ValueId(i), ty)).collect(),
            instructions: reader.instructions,
            terminator: c::Terminator::Return(result),
        }],
    })
}

impl Lower<'_, '_> {
    fn emit(&mut self, operation: c::Operation) -> ValueId {
        let result = ValueId(self.count + self.instructions.len());
        self.instructions.push(c::Instruction { result, operation });
        result
    }
    fn region(&self, r: &Value) -> Result<()> {
        let id = index(&r["Body"])?;
        if id == 0 || id >= self.bound || *r != json!({"Body":id}) {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn local(&self, p: &Value) -> Result<usize> {
        let i = index(&p["kind"]["Local"])?;
        if self.live.get(i) != Some(&true) || *p != slot(i, &self.rows[i]["ty"]) {
            return Err(BAD.into());
        }
        Ok(i)
    }
    fn get(&self, p: &Value) -> Result<Binding> {
        self.values[self.local(p)?].ok_or_else(|| BAD.into())
    }
    fn projected(&self, p: &Value) -> Result<usize> {
        let base = &p["kind"]["Projection"][0];
        if *p == json!({"kind":{"Projection":[base,"Deref"]},"ty":self.field}) {
            let Binding::Field(owner, true) = self.get(base)? else {
                return Err(BAD.into());
            };
            return Ok(owner);
        }
        if *p != json!({"kind":{"Projection":[base,{"Field":[null,0]}]},"ty":self.field}) {
            return Err(BAD.into());
        }
        self.parent(base)
    }
    fn parent(&self, p: &Value) -> Result<usize> {
        if p["kind"].get("Local").is_some() {
            let owner = self.local(p)?;
            if !matches!(self.values[owner], Some(Binding::Record(Some(_)))) {
                return Err(BAD.into());
            }
            return Ok(owner);
        }
        let base = &p["kind"]["Projection"][0];
        if *p != json!({"kind":{"Projection":[base,"Deref"]},"ty":self.owner}) {
            return Err(BAD.into());
        }
        let Binding::Parent(owner) = self.get(base)? else {
            return Err(BAD.into());
        };
        Ok(owner)
    }
    fn field_value(&self, i: usize) -> Result<ValueId> {
        let Some(Binding::Record(Some(value))) = self.values[i] else {
            return Err(BAD.into());
        };
        Ok(value)
    }
    fn store(&mut self, p: &Value, value: Binding) -> Result<()> {
        if p["kind"].get("Projection").is_some() {
            let owner = self.projected(p)?;
            self.field_value(owner)?;
            let Binding::Scalar(id) = value else {
                return Err(BAD.into());
            };
            if self.text || self.rows[owner]["mutable"] != true {
                return Err(BAD.into());
            }
            self.values[owner] = Some(Binding::Record(Some(id)));
            return Ok(());
        }
        let i = self.local(p)?;
        let ty = &p["ty"];
        if self.values[i].is_some()
            && (!matches!(self.values[i], Some(Binding::Parent(_)))
                || self.rows[i]["mutable"] != true)
        {
            return Err(BAD.into());
        }
        let expected = match value {
            Binding::Scalar(_) => self.field.clone(),
            Binding::Record(_) => self.owner.clone(),
            Binding::Unit => {
                nominals::unit(self.source, ty)?;
                ty.clone()
            }
            other => {
                let (base, mode) = match other {
                    Binding::Parent(_) => (self.owner, "Mut"),
                    Binding::Field(_, true) => (self.field, "Mut"),
                    Binding::Field(_, false) => (self.field, "Shared"),
                    Binding::View(_) => (self.view, "Shared"),
                    _ => unreachable!(),
                };
                let r = &ty["Untagged"]["Ref"][0];
                self.region(r)?;
                loan(base, r.clone(), mode)
            }
        };
        if *ty != expected {
            return Err(BAD.into());
        }
        self.values[i] = Some(value);
        Ok(())
    }

    fn operand(&mut self, op: &Value) -> Result<Binding> {
        if let Some(p) = op.get("Move") {
            if *op != json!({"Move":p}) {
                return Err(BAD.into());
            }
            if p["kind"].get("Local").is_some() {
                let i = self.local(p)?;
                let v = self.values[i].take().ok_or(BAD)?;
                if matches!(v, Binding::Record(_)) {
                    return Err(BAD.into());
                }
                return Ok(v);
            }
            let owner = self.projected(p)?;
            let id = self.field_value(owner)?;
            self.values[owner] = Some(Binding::Record(None));
            return Ok(Binding::Scalar(id));
        }
        if self.text {
            return Err(BAD.into());
        }
        if let Some(copy) = op.get("Copy") {
            let p = &copy[0];
            if p["ty"] != word()
                || *op != json!({"Copy":[p,readonly_host_leaf::copy_u32(self.source)?]})
            {
                return Err(BAD.into());
            }
            return if p["kind"].get("Local").is_some() {
                self.get(p)
            } else {
                Ok(Binding::Scalar(self.field_value(self.projected(p)?)?))
            };
        }
        let value = op["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or(BAD)?;
        if *op
            != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",value.to_string()]}},"ty":word()}}})
        {
            return Err(BAD.into());
        }
        Ok(Binding::Scalar(self.emit(c::Operation::Literal(
            c::Value::UInt {
                ty: c::UInt::U32,
                value: value.into(),
            },
        ))))
    }

    fn reserve(&mut self, r: &Value) -> Result<Binding> {
        let p = &r["place"];
        if self.text && p["ty"] == *self.view {
            return self.reserve_view(r);
        }
        let kind = r["kind"].as_str().ok_or(BAD)?;
        let mutable = match kind {
            "Mut" | "TwoPhaseMut" => true,
            "Shared" if self.text => false,
            _ => return Err(BAD.into()),
        };
        let ty = &r["ptr_metadata"]["Const"]["Untagged"]["ty"];
        nominals::unit(self.source, ty)?;
        if *r
            != json!({"place":p,"kind":kind,"ptr_metadata":{"Const":{"Untagged":{"ty":ty,"kind":{"Adt":[null,[]]}}}}})
        {
            return Err(BAD.into());
        }
        if p["ty"] == *self.owner && mutable {
            let owner = self.parent(p)?;
            if self.rows[owner]["mutable"] != true {
                return Err(BAD.into());
            }
            return Ok(Binding::Parent(owner));
        }
        let base = &p["kind"]["Projection"][0];
        if !mutable
            && *p == json!({"kind":{"Projection":[base,"Deref"]},"ty":self.field})
            && let Binding::Field(owner, false) = self.get(base)?
        {
            self.field_value(owner)?;
            return Ok(Binding::Field(owner, false));
        }
        let owner = self.projected(p)?;
        self.field_value(owner)?;
        if mutable && self.rows[owner]["mutable"] != true {
            return Err(BAD.into());
        }
        Ok(Binding::Field(owner, mutable))
    }
    fn assign(&mut self, dest: &Value, r: &Value) -> Result<()> {
        let value = if let Some(aggregate) = r.get("Aggregate") {
            let arg = &aggregate[1][0];
            if *r != json!({"Aggregate":[{"Adt":[self.owner["Untagged"]["Adt"],null,null]},[arg]]})
            {
                return Err(BAD.into());
            }
            if self.text {
                self.pending_move = Some((self.local(&arg["Move"])?, self.local(dest)?));
            }
            let Binding::Scalar(id) = self.operand(arg)? else {
                return Err(BAD.into());
            };
            Binding::Record(Some(id))
        } else if let Some(reference) = r.get("Ref") {
            if *r != json!({"Ref":reference}) {
                return Err(BAD.into());
            }
            self.reserve(reference)?
        } else if let Some(value) = r.get("Use") {
            if *r != json!({"Use":[value[0],"Yes"]}) {
                return Err(BAD.into());
            }
            self.operand(&value[0])?
        } else {
            let binary = &r["BinaryOp"];
            let op = match &binary[0] {
                v if *v == json!({"Add":"Panic"}) => c::Arithmetic::Add,
                v if *v == json!({"Sub":"Panic"}) => c::Arithmetic::Sub,
                v if *v == json!({"Mul":"Panic"}) => c::Arithmetic::Mul,
                _ => return Err(BAD.into()),
            };
            if self.text || *r != json!({"BinaryOp":[binary[0],binary[1],binary[2]]}) {
                return Err(BAD.into());
            }
            let Binding::Scalar(left) = self.operand(&binary[1])? else {
                return Err(BAD.into());
            };
            let Binding::Scalar(right) = self.operand(&binary[2])? else {
                return Err(BAD.into());
            };
            Binding::Scalar(self.emit(c::Operation::Binary {
                ty: c::UInt::U32,
                op,
                overflow: c::Overflow::Checked,
                left,
                right,
            }))
        };
        self.store(dest, value)
    }
    fn step(&mut self, step: &Value) -> Result<()> {
        if self.pending_move.is_some() && step.get("Drop").is_none() {
            return Err(CLEANUP.into());
        }
        if let Some(i) = step.get("StorageLive") {
            let i = index(i)?;
            if self.seen.get(i) != Some(&false) || *step != json!({"StorageLive":i}) {
                return Err(BAD.into());
            }
            self.seen[i] = true;
            self.live[i] = true;
        } else if let Some(i) = step.get("StorageDead") {
            let i = index(i)?;
            if i == 0
                || self.live.get(i) != Some(&true)
                || *step != json!({"StorageDead":i})
                || (self.text
                    && matches!(
                        self.values[i],
                        Some(Binding::Scalar(_) | Binding::Record(_))
                    ))
            {
                return Err(CLEANUP.into());
            }
            self.live[i] = false;
            self.values[i] = None;
        } else if let Some(p) = step["Borrowck"].get("FakeRead") {
            if *step != json!({"Borrowck":{"FakeRead":p}}) {
                return Err(BAD.into());
            }
            self.get(p)?;
        } else if let Some(assign) = step.get("Assign") {
            if *step != json!({"Assign":[assign[0],assign[1]]}) {
                return Err(BAD.into());
            }
            self.assign(&assign[0], &assign[1])?;
        } else if let Some(call) = step.get("Call").filter(|_| self.text) {
            if *step != json!({"Call":call}) {
                return Err(BAD.into());
            }
            self.call(call)?;
        } else if let Some(drop) = step.get("Drop").filter(|_| self.text) {
            if *step != json!({"Drop":drop}) {
                return Err(CLEANUP.into());
            }
            self.drop_owner(drop)?;
        } else {
            return Err(BAD.into());
        }
        Ok(())
    }
}
