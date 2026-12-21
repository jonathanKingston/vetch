//! Allocation-only local String temporaries in a checked pattern expression.
//! Conditional drops retain their *slots* after a move. The live payload,
//! separately, is consumed by the Lower environment and CFG transfer.
mod bytes;
mod fields;
mod returned;
use super::{Method, Plan, Result, arguments, l, wire_views};
use crate::scalar_core::{RecordContext, optional_records::OwnershipMove};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

const DROP: &str = "string expression requires exact ordered conditional cleanup";
const MOVE: &str = "string expression requires a fresh local and one initialized Move";

#[derive(Default)]
pub(crate) struct Owners {
    moves: BTreeMap<*const l::Statement, OwnershipMove>,
    strings: BTreeSet<*const l::Switch>,
    fields: BTreeSet<*const l::Operand>,
    receivers: BTreeSet<l::Id>,
    pub(in crate::scalar_core) byte_view: Option<*const l::CallStatement>,
    tail_tests: BTreeSet<*const l::CallStatement>,
    operands: BTreeSet<*const l::Operand>,
    calls: BTreeSet<*const l::CallStatement>,
    drops: BTreeSet<*const l::Statement>,
}
impl Owners {
    pub(in crate::scalar_core) fn transfer(&self, s: &l::Statement) -> Option<&OwnershipMove> {
        self.moves.get(&ptr::from_ref(s))
    }
    pub(in crate::scalar_core) fn takes_string(&self, s: &l::Switch) -> bool {
        self.strings.contains(&ptr::from_ref(s))
    }
    pub(crate) fn strip_receivers(&self) -> &BTreeSet<l::Id> {
        &self.receivers
    }
    pub(crate) fn consumes(&self, o: &l::Operand) -> bool {
        self.operands.contains(&ptr::from_ref(o))
    }
    pub(crate) fn takes_field(&self, o: &l::Operand) -> bool {
        self.fields.contains(&ptr::from_ref(o))
    }
    pub(crate) fn tests_tail(&self, call: &l::CallStatement) -> bool {
        self.tail_tests.contains(&ptr::from_ref(call))
    }
    pub(crate) fn call(&self, c: &l::CallStatement) -> bool {
        self.calls.contains(&ptr::from_ref(c))
    }
    pub(crate) fn drop_site(&self, s: &l::Statement) -> bool {
        self.drops.contains(&ptr::from_ref(s))
    }
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        plan: &Plan,
    ) -> Result<Self> {
        let mut owners = Self::default();
        let byte_view = body.body.statements.iter().any(|step| {
            matches!(&step.kind, l::StatementKind::Call(call)
                if records.owned_text.as_bytes.contains_key(&crate::scalar_core::byte_slices::function_id(call)))
        });
        let returned = records.returned_text_fields && returned::check(body, records)?;
        if !returned
            && !byte_view
            && (plan.is_empty()
                || (!plan.has_fields()
                    && !body.locals.locals.iter().any(|local| {
                        local.index > body.locals.arg_count
                            && records.owned_text.is_string(local.ty.get())
                    })))
        {
            return Ok(owners);
        }
        let raw = &raw["Structured"];
        let witness = Scope {
            text_fold: records.text_fold(body),
            records,
            raw,
            plan,
            bound: raw["bound_body_regions"].as_u64().ok_or(DROP)?,
            locals: body
                .locals
                .locals
                .iter()
                .map(|x| (x.index, x.ty.get()))
                .collect(),
            args: body.locals.arg_count,
        };
        if byte_view {
            witness.byte_window(&body.body, &mut owners)?;
            return Ok(owners);
        }
        witness.walk(&body.body, &raw["body"], vec![], &mut owners)?;
        Ok(owners)
    }
}
struct Scope<'a, 'source> {
    text_fold: bool,
    records: &'a RecordContext<'source>,
    raw: &'a Value,
    plan: &'a Plan,
    locals: BTreeMap<l::Id, &'a l::Type>,
    args: usize,
    bound: u64,
}
#[derive(Clone)]
struct Slot {
    id: l::Id,
    assigned: bool,
    live: bool,
}
impl Scope<'_, '_> {
    fn string(&self, id: l::Id) -> bool {
        self.locals
            .get(&id)
            .is_some_and(|t| self.records.owned_text.is_string(t))
    }
    fn product(&self, t: &l::Type) -> bool {
        matches!(t,l::Type::Adt(a) if self.records.option_drops.has_product_metadata(a.id))
    }
    fn option_string(&self, t: &l::Type) -> bool {
        matches!(t,l::Type::Adt(a) if self.records.optional_payload(a).is_ok_and(|p|p.is_some_and(|p|self.records.owned_text.is_string(p.get()))))
    }
    fn option_product(&self, t: &l::Type) -> bool {
        self.plan.has_fields()
            && matches!(t,l::Type::Adt(a) if self.records.optional_payload(a).is_ok_and(|p|p.is_some_and(|p|self.product(p.get()))))
    }
    fn vector(&self, t: &l::Type) -> bool {
        self.plan.has_fields()
            && self
                .records
                .vectors
                .element(t)
                .is_ok_and(|e| e.is_some_and(|e| self.product(e.get())))
    }
    fn tracked(&self, id: l::Id) -> bool {
        self.string(id)
            || self.locals.get(&id).is_some_and(|t| {
                self.product(t) || self.option_string(t) || self.option_product(t) || self.vector(t)
            })
    }
    fn drop(&self, d: &Value, id: l::Id) -> Result<()> {
        if !self.string(id) {
            let ty = *self.locals.get(&id).ok_or(DROP)?;
            let l::Type::Adt(a) = ty else {
                return Err(DROP.into());
            };
            if self.vector(ty) {
                let element = self.records.vectors.element(ty)?.ok_or(DROP)?;
                let l::Type::Adt(element) = element.get() else {
                    return Err(DROP.into());
                };
                let place: l::Place =
                    serde_json::from_value(d["place"].clone()).map_err(|_| DROP)?;
                if !matches!(place.kind,l::PlaceKind::Local(n) if n==id)
                    || !matches!(place.ty.get(),l::Type::Adt(v) if v==a)
                    || !self.records.vectors.validate_drop_metadata(
                        &place,
                        &d["fn_ptr"],
                        &d["kind"],
                    )?
                    || !wire_views::body_region(&d["fn_ptr"]["generics"]["regions"][0], self.bound)
                {
                    return Err(DROP.into());
                }
                return crate::scalar_core::wire_drop::Releases::check_closed_product(
                    self.records.pattern_source.ok_or(DROP)?,
                    self.records,
                    element,
                );
            }
            if self.product(ty) {
                crate::scalar_core::wire_drop::Releases::check_closed_product(
                    self.records.pattern_source.ok_or(DROP)?,
                    self.records,
                    a,
                )?;
            } else if self.option_product(ty) {
                let payload = self.records.optional_payload(a)?.ok_or(DROP)?;
                let l::Type::Adt(product) = payload.get() else {
                    return Err(DROP.into());
                };
                crate::scalar_core::wire_drop::Releases::check_closed_product(
                    self.records.pattern_source.ok_or(DROP)?,
                    self.records,
                    product,
                )?;
            } else if !self.option_string(ty) {
                return Err(DROP.into());
            }
            let ty = super::tag(json!({"Adt":{"id":a.id,"generics":a.generics,"builtin":null}}));
            if d["place"] != json!({"kind":{"Local":id},"ty":ty}) || a.builtin.is_some() {
                return Err(DROP.into());
            }
            return self
                .records
                .option_drops
                .check_drop(&d["fn_ptr"], &d["kind"], a, self.bound);
        }
        let ty = super::adt(self.records.owned_text.string.ok_or(DROP)?, None);
        let region = &d["fn_ptr"]["generics"]["regions"][0];
        let glue = if self.records.returned_text_fields {
            self.records
                .owned_text
                .standard_destructor(self.records.pattern_source.ok_or(DROP)?)?
        } else {
            self.records.owned_text.string_glue.ok_or(DROP)?
        };
        if !self.string(id)
            || d["place"] != json!({"kind":{"Local":id},"ty":ty})
            || d["kind"] != "Conditional"
            || !wire_views::body_region(region, self.bound)
            || d["fn_ptr"]
                != json!({"kind":{"Fun":glue},"generics":arguments(json!([region]),json!([]))})
        {
            return Err(DROP.into());
        }
        Ok(())
    }
    fn unwind(&self, cleanup: &Value, slots: &[Slot], replacement: Option<&Value>) -> Result<()> {
        let mut steps = cleanup["statements"]
            .as_array()
            .ok_or(DROP)?
            .iter()
            .map(|s| &s["kind"]);
        if let Some(next) = replacement
            && steps.next() != Some(next)
        {
            return Err(DROP.into());
        }
        for slot in slots.iter().rev().filter(|s| s.assigned) {
            let d = &steps.next().ok_or(DROP)?["Drop"];
            self.drop(d, slot.id)?;
            self.records
                .option_drops
                .check_double_unwind(&d["on_unwind"], &self.locals)?;
        }
        if steps.next_back() != Some(&json!("UnwindResume")) {
            return Err(DROP.into());
        }
        let mut seen = BTreeSet::new();
        for step in steps {
            let id =
                usize::try_from(step["StorageDead"].as_u64().ok_or(DROP)?).map_err(|_| DROP)?;
            if !self.locals.contains_key(&id)
                || !seen.insert(id)
                || *step != json!({"StorageDead":id})
            {
                return Err(DROP.into());
            }
        }
        Ok(())
    }
    fn walk(
        &self,
        block: &l::Block,
        raw: &Value,
        slots: Vec<Slot>,
        owners: &mut Owners,
    ) -> Result<()> {
        self.sequence(&block.statements, raw, 0, slots, owners)
    }
    fn sequence(
        &self,
        statements: &[l::Statement],
        raw: &Value,
        skip: usize,
        mut slots: Vec<Slot>,
        owners: &mut Owners,
    ) -> Result<()> {
        for (offset, s) in statements.iter().enumerate() {
            let i = offset + skip;
            let original = &raw["statements"][i]["kind"];
            let mut sources = BTreeSet::new();
            let (target, operands) = match &s.kind {
                l::StatementKind::StorageLive(id) if *id > self.args && self.tracked(*id) => {
                    if slots.iter().any(|s| s.id == *id) {
                        return Err(MOVE.into());
                    }
                    let slot = Slot {
                        id: *id,
                        assigned: false,
                        live: false,
                    };
                    if self.text_fold {
                        // A moved left operand can retire before a borrowed
                        // RHS temporary even though its lifetime began first.
                        // For a checked text fold require explicit storage
                        // ends in this block. Enclosing slots outlive the block.
                        let end = |local| {
                            statements[offset + 1..].iter().position(
                                |s| matches!(s.kind,l::StatementKind::StorageDead(k) if k==local),
                            )
                        };
                        let retire = end(*id).ok_or(DROP)?;
                        let pos = slots
                            .iter()
                            .position(|s| end(s.id).is_some_and(|n| n < retire))
                            .unwrap_or(slots.len());
                        slots.insert(pos, slot);
                    } else {
                        slots.push(slot);
                    }
                    continue;
                }
                l::StatementKind::StorageDead(id) if *id > self.args && self.tracked(*id) => {
                    if slots.iter().any(|s| s.id == *id && s.live) {
                        return Err(DROP.into());
                    }
                    slots.retain(|s| s.id != *id);
                    continue;
                }
                l::StatementKind::Loop(body) => {
                    self.walk(body, &original["Loop"], slots.clone(), owners)?;
                    continue;
                }
                l::StatementKind::Switch(switch) => {
                    let mut binding = None;
                    if let l::Scrutinee::Discriminant(place) = &switch.data.scrutinee
                        && (self.option_string(place.ty.get())
                            || self.option_product(place.ty.get()))
                    {
                        use crate::scalar_core::optional_records;
                        let l::PlaceKind::Local(id) = place.kind else {
                            return Err(MOVE.into());
                        };
                        let l::Type::Adt(a) = place.ty.get() else {
                            return Err(MOVE.into());
                        };
                        let (_, some) = optional_records::optional_arms(switch, a)?;
                        let bound = optional_records::some_binding(&switch.branches[some], id, a)?;
                        let payload = self.records.optional_payload(a)?.ok_or(MOVE)?;
                        let same = |t: &l::Type| matches!((payload.get(),t), (l::Type::Adt(a), l::Type::Adt(b)) if a==b);
                        if bound.destination <= self.args
                            || !self.locals.get(&bound.destination).is_some_and(|t| same(t))
                            || !same(bound.target.ty.get())
                            || !same(bound.payload.ty.get())
                            || !self
                                .locals
                                .get(&id)
                                .is_some_and(|t| matches!(t,l::Type::Adt(ty) if ty==a))
                        {
                            return Err(MOVE.into());
                        }
                        slots
                            .iter_mut()
                            .find(|s| s.id == id && s.live)
                            .ok_or(MOVE)?
                            .live = false;
                        binding = Some((some, bound.destination));
                        if self.string(bound.destination) {
                            owners.strings.insert(ptr::from_ref(switch));
                        }
                    }
                    for (branch, b) in switch.branches.iter().enumerate() {
                        let mut scope = slots.clone();
                        if let Some((some, id)) = binding
                            && branch == some
                        {
                            if scope.iter().any(|s| s.id == id) {
                                return Err(MOVE.into());
                            }
                            scope.push(Slot {
                                id,
                                live: true,
                                assigned: true,
                            });
                            self.sequence(
                                &b.statements[2..],
                                &original["Switch"]["branches"][branch],
                                2,
                                scope,
                                owners,
                            )?;
                        } else {
                            self.walk(b, &original["Switch"]["branches"][branch], scope, owners)?;
                        }
                    }
                    continue;
                }
                l::StatementKind::Drop { place, .. }
                    if self.records.owned_text.is_string(place.ty.get())
                        || self.product(place.ty.get())
                        || self.option_string(place.ty.get())
                        || self.option_product(place.ty.get())
                        || self.vector(place.ty.get()) =>
                {
                    let l::PlaceKind::Local(id) = place.kind else {
                        return Err(DROP.into());
                    };
                    let n = slots
                        .iter()
                        .position(|s| s.id == id && s.assigned)
                        .ok_or(DROP)?;
                    if !self.string(id)
                        && !self.plan.field_owner(id)
                        && !self.vector(place.ty.get())
                        && slots[n].live
                    {
                        return Err(DROP.into());
                    }
                    let d = &original["Drop"];
                    self.drop(d, id)?;
                    let next = &raw["statements"][i + 1]["kind"];
                    let replace = next["Assign"][0] == d["place"]
                        && next["Assign"][1]["Use"][0].get("Move").is_some();
                    slots[n].assigned = replace;
                    slots[n].live = false;
                    // The destination of a moved Some temporary enters the
                    // outer drop scope at its FakeRead, after the conditional
                    // release of the now-vacant inner binding.
                    let mut cleanup = slots.clone();
                    if skip == 2
                        && offset == 1
                        && self.product(place.ty.get())
                        && self.plan.has_fields()
                    {
                        let initialization = &raw["statements"][2]["kind"]["Assign"];
                        let dest = &initialization[0];
                        if initialization[1] != json!({"Use":[{"Move":d["place"]},"Yes"]})
                            || dest["ty"] != d["place"]["ty"]
                            || *next != json!({"StorageDead":id})
                            || raw["statements"][5]["kind"] != json!({"Borrowck":{"FakeRead":dest}})
                        {
                            return Err(MOVE.into());
                        }
                        cleanup.retain(|s| dest["kind"]["Local"] != s.id);
                    }
                    self.unwind(&d["on_unwind"], &cleanup, replace.then_some(next))
                        .map_err(|e| format!("{e} (after release of local {id})"))?;
                    owners.drops.insert(ptr::from_ref(s));
                    owners.moves.insert(
                        ptr::from_ref(s),
                        OwnershipMove {
                            sources: BTreeSet::from([id]),
                            destination: None,
                        },
                    );
                    continue;
                }
                l::StatementKind::Call(call) => {
                    if self.vector(call.dest.ty.get())
                        && !self.records.vectors.matches_new_call(call)?
                    {
                        return Err(MOVE.into());
                    }
                    if self.plan.has_fields() && self.records.vectors.validate_push_call(call)? {
                        let Some(l::StatementKind::Assign(_, l::Rvalue::Ref(receiver))) = offset
                            .checked_sub(3)
                            .and_then(|i| statements.get(i))
                            .map(|s| &s.kind)
                        else {
                            return Err(MOVE.into());
                        };
                        if !self.vector(receiver.place.ty.get())
                            || !matches!(receiver.place.kind,l::PlaceKind::Local(owner) if slots.iter().any(|s|s.id==owner && s.live))
                        {
                            return Err(MOVE.into());
                        }
                    }
                    if let Some(origin) = self.plan.origin(call)
                        && self.plan.has_fields()
                    {
                        self.tail(origin, call, &statements[offset + 1..], &slots, owners)?;
                        if !owners.receivers.insert(origin.receiver) {
                            return Err(MOVE.into());
                        }
                    }
                    self.unwind(&original["Call"]["on_unwind"], &slots, None)
                        .map_err(|e| {
                            format!(
                                "{e} (call destination {})",
                                original["Call"]["dest"]["kind"]
                            )
                        })?;
                    owners.calls.insert(ptr::from_ref(call));
                    if self.plan.method(call) != Some(Method::Add)
                        && call
                            .call
                            .args
                            .iter()
                            .any(|a| self.records.owned_text.is_string(a.ty()))
                    {
                        return Err(MOVE.into());
                    }
                    (&call.dest, call.call.args.as_slice())
                }
                l::StatementKind::Assign(p, l::Rvalue::Use(o, mode)) => {
                    if (self.records.owned_text.is_string(o.ty()) || self.vector(o.ty()))
                        && mode != "Yes"
                    {
                        return Err(MOVE.into());
                    }
                    (p, std::slice::from_ref(o))
                }
                l::StatementKind::Assign(p, l::Rvalue::Aggregate(_, args)) => (p, args.as_slice()),
                _ => continue,
            };
            for o in operands.iter().filter(|o| {
                self.records.owned_text.is_string(o.ty())
                    || self.product(o.ty())
                    || self.vector(o.ty())
            }) {
                if let l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Projection(base, l::Projection::Field(None, index)),
                    ..
                }) = o
                    && let l::PlaceKind::Local(id) = base.kind
                    && self.plan.field_owner(id)
                {
                    if !matches!(&s.kind,l::StatementKind::Assign(_,l::Rvalue::Use(_,mode)) if mode=="Yes")
                        || !slots.iter().any(|slot| slot.id == id && slot.live)
                        || !self.disjoint(id, *index)?
                    {
                        return Err(MOVE.into());
                    }
                    owners.fields.insert(ptr::from_ref(o));
                    continue;
                }
                let l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Local(id),
                    ..
                }) = o
                else {
                    return Err(MOVE.into());
                };
                if self.plan.field_owner(*id) {
                    return Err(MOVE.into());
                }
                let slot = slots
                    .iter_mut()
                    .find(|s| s.id == *id && s.live)
                    .ok_or(MOVE)?;
                slot.live = false;
                sources.insert(*id);
                owners.operands.insert(ptr::from_ref(o));
            }
            let mut destination = None;
            if self.records.owned_text.is_string(target.ty.get())
                || self.product(target.ty.get())
                || self.option_string(target.ty.get())
                || self.option_product(target.ty.get())
                || self.vector(target.ty.get())
            {
                let l::PlaceKind::Local(id) = target.kind else {
                    return Err(MOVE.into());
                };
                if id != 0 {
                    let slot = slots
                        .iter_mut()
                        .find(|s| s.id == id && !s.live)
                        .ok_or(MOVE)?;
                    if sources.contains(&id) {
                        return Err(MOVE.into());
                    }
                    slot.assigned = true;
                    slot.live = true;
                    destination = Some(id);
                }
            }
            if destination.is_some() || !sources.is_empty() {
                owners.moves.insert(
                    ptr::from_ref(s),
                    OwnershipMove {
                        sources,
                        destination,
                    },
                );
            }
        }
        Ok(())
    }
}
