//! A short-lived shared String view with no escaping source loan.
mod consumer;
pub(crate) mod method;
pub(crate) mod readonly_field;
mod window;
use super::{Intrinsics, Result, adt, l, parameters, signature, tag};
use crate::scalar_core::{
    RecordContext, local_place_occurrences, promoted_str, vectors, wire_views,
};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) fn check_declaration(decl: &l::Declaration, string: &Value, view: &Value) -> Result<()> {
    let region = json!({"Var":{"Free":0}});
    let inherent = json!({"Impl":{"Ty":{
        "params":parameters(json!([])),"skip_binder":string,"kind":"InherentImplBlock"
    }}});
    let scope = parameters(json!([{"index":0,"name":null,"variance":"Invariant",
        "mutability":"Unknown","late_bound":true}]));
    if decl.item_meta.diagnostic_item != "string_as_str"
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || !matches!(decl.item_meta.name.as_slice(), [a,b,l::PathPart::Other(source),m]
            if a.ident()==Some("alloc") && b.ident()==Some("string")
                && source==&inherent && m.ident()==Some("as_str"))
        || decl.src != json!({"InherentImpl":{"self_ty":string}})
        || serde_json::to_value(&decl.generics).ok() != Some(scope)
        || decl.signature
            != signature(
                tag(json!({"Ref":[region,string,"Shared"]})),
                tag(json!({"Ref":[region,view,"Shared"]})),
            )
        || decl.body != "Opaque"
    {
        return Err("String::as_str declaration identity or signature mismatch".into());
    }
    Ok(())
}

fn shared_ref(t: &l::Type) -> Option<(&Value, &l::Adt)> {
    match t {
        l::Type::Ref(region, inner, l::Mutability::Shared) => match inner.get() {
            l::Type::Adt(adt) => Some((region, adt)),
            _ => None,
        },
        _ => None,
    }
}

fn same_ref(left: &l::Type, right: &l::Type) -> bool {
    shared_ref(left).is_some() && shared_ref(left) == shared_ref(right)
}

fn scoped(t: &l::Type, bound: u64) -> bool {
    shared_ref(t).is_some_and(|(region, _)| wire_views::body_region(region, bound))
}

impl Intrinsics {
    pub(crate) fn validate_as_str_call(
        &self,
        call: &l::CallStatement,
        checked_cleanup: bool,
    ) -> Result<bool> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(check) = self.as_str.get(&id) else {
            return Ok(false);
        };
        check.clone()?;
        let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
            return Err("String::as_str requires one moved shared loan".into());
        };
        if !method::exact_body_arguments(target)
            || !matches!(&receiver.kind, l::PlaceKind::Local(_))
            || !matches!(receiver.ty.get(), l::Type::Ref(_, inner, l::Mutability::Shared)
                if self.is_string(inner.get()))
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
            || !promoted_str::shared_ref(call.dest.ty.get())
            || !matches!(shared_ref(call.dest.ty.get()), Some((_, adt)) if Some(adt.id) == self.str_view)
            || call.call.safety != "Inherit"
        {
            return Err("String::as_str call instantiation or place mismatch".into());
        }
        if !checked_cleanup {
            super::super::cleanup_free_call(call)?;
        }
        Ok(true)
    }
}

fn owner(
    borrow: &l::Borrow,
    records: &RecordContext<'_>,
    indexed: &vectors::index::Plan,
    readonly: Option<l::Id>,
) -> Result<l::Id> {
    check_borrow(borrow, records)?;
    if let Some(owner) = readonly {
        return Ok(owner);
    }
    match &borrow.place.kind {
        l::PlaceKind::Local(id) => Ok(*id),
        l::PlaceKind::Projection(base, l::Projection::Field(None, _)) => match &base.kind {
            l::PlaceKind::Local(id) if records.is_wire(base.ty.get()) => Ok(*id),
            l::PlaceKind::Projection(loan, l::Projection::Deref) => {
                let l::PlaceKind::Local(id) = loan.kind else {
                    return Err("String view requires a checked wire loan".into());
                };
                let indexed_origin = matches!(base.ty.get(), l::Type::Adt(adt)
                        if indexed.element_type(id) == Some(adt.id));
                if !(records.is_wire(base.ty.get()) || indexed_origin)
                    || !matches!(loan.ty.get(),l::Type::Ref(_,inner,l::Mutability::Shared)
                            if wire_views::same_record(inner.get(),base.ty.get()))
                {
                    return Err("String view requires a checked wire loan".into());
                }
                Ok(id)
            }
            _ => Err("String view requires a direct checked wire field".into()),
        },
        _ => Err("String view requires a local String or direct checked wire field".into()),
    }
}

#[derive(Default)]
pub(crate) struct Plan {
    pub(crate) loans: BTreeSet<l::Id>,
    methods: BTreeSet<(l::Id, l::Id)>,
    readonly_field: Option<readonly_field::Sites>,
    pub(super) host_comparisons: BTreeSet<*const l::CallStatement>,
}

impl Plan {
    pub(crate) fn bounded_traversal(loan: l::Id) -> Self {
        Self {
            loans: BTreeSet::from([loan]),
            ..Self::default()
        }
    }

    pub(crate) fn includes_method(&self, argument: &l::Place, result: &l::Place) -> bool {
        matches!(
            (&argument.kind, &result.kind),
            (l::PlaceKind::Local(input), l::PlaceKind::Local(output))
                if self.methods.contains(&(*input, *output))
        )
    }
}

impl Plan {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
    ) -> Result<Self> {
        Self::with_strips(body, raw, records, indexed, &BTreeSet::new())
    }
    pub(crate) fn with_strips(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
        receivers: &BTreeSet<l::Id>,
    ) -> Result<Self> {
        Self::build_scoped(body, raw, records, indexed, None, None, receivers)
    }

    pub(super) fn build_for_host_text(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
        owner: l::Id,
        comparison: l::Id,
    ) -> Result<Self> {
        Self::build_scoped(
            body,
            raw,
            records,
            indexed,
            Some((owner, comparison)),
            None,
            &BTreeSet::new(),
        )
    }

    pub(crate) fn build_for_readonly_field(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
        contract: &readonly_field::Contract<'_>,
    ) -> Result<Self> {
        Self::build_scoped(
            body,
            raw,
            records,
            indexed,
            None,
            Some(contract),
            &BTreeSet::new(),
        )
    }

    fn build_scoped(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
        comparison: Option<(l::Id, l::Id)>,
        readonly_field: Option<&readonly_field::Contract<'_>>,
        receivers: &BTreeSet<l::Id>,
    ) -> Result<Self> {
        let bound = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0);
        let mut witness = Analyzer {
            body,
            raw,
            records,
            indexed,
            bound,
            comparison,
            readonly_field,
            receivers,
            plan: Self::default(),
        };
        witness.walk(&body.body)?;
        Ok(witness.plan)
    }
}

struct Analyzer<'a, 'source> {
    body: &'a l::StructuredBody,
    raw: &'a Value,
    records: &'a RecordContext<'source>,
    indexed: &'a vectors::index::Plan,
    bound: u64,
    comparison: Option<(l::Id, l::Id)>,
    readonly_field: Option<&'a readonly_field::Contract<'a>>,
    receivers: &'a BTreeSet<l::Id>,
    plan: Plan,
}

impl Analyzer<'_, '_> {
    fn walk(&mut self, block: &l::Block) -> Result<()> {
        for (index, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow))
                    if self.records.owned_text.is_string(borrow.place.ty.get()) =>
                {
                    self.loan(&block.statements, index, dest, borrow)?;
                }
                l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow))
                    if self.records.owned_text.canonical_str(borrow.place.ty.get()) =>
                {
                    self.argument_measure(&block.statements, index, dest, borrow)?;
                }
                l::StatementKind::Switch(choice) => {
                    for branch in &choice.branches {
                        self.walk(branch)?;
                    }
                }
                l::StatementKind::Loop(child) => self.walk(child)?,
                _ => {}
            }
        }
        Ok(())
    }

    /// A read from a borrowed text parameter uses one fresh, nonescaping
    /// reborrow. Locally owned and projected strings keep their own plans.
    fn argument_measure(
        &mut self,
        statements: &[l::Statement],
        index: usize,
        dest: &l::Place,
        borrow: &l::Borrow,
    ) -> Result<()> {
        let l::PlaceKind::Projection(base, l::Projection::Deref) = &borrow.place.kind else {
            return Ok(());
        };
        if !matches!(base.kind, l::PlaceKind::Local(id) if (1..=self.body.locals.arg_count).contains(&id))
        {
            return Ok(());
        }
        let Some(l::StatementKind::Call(call)) = statements.get(index + 1).map(|s| &s.kind) else {
            return Ok(());
        };
        if !matches!(
            self.records.owned_text.validate_str_method(call, true)?,
            Some(method::Method::IsEmpty | method::Method::Len)
        ) {
            return Ok(());
        }
        promoted_str::reborrow(borrow)?;
        let id = self.fresh_ref(dest, &statements[..index])?;
        let l::Function::Regular(method) = &call.call.func;
        let l::PlaceKind::Local(result) = call.dest.kind else {
            return Err("text observation requires a local result".into());
        };
        if !matches!(call.call.args.as_slice(), [l::Operand::Move(place)]
            if matches!(place.kind,l::PlaceKind::Local(i) if i == id)
                && same_ref(place.ty.get(), dest.ty.get()))
            || !wire_views::body_region(&method.generics["regions"][0], self.bound)
            || !scoped(base.ty.get(), self.bound)
            || local_place_occurrences(self.raw, id) != 2
            || !self.plan.methods.insert((id, result))
        {
            return Err("text observation requires one scoped shared receiver".into());
        }
        Ok(())
    }

    fn fresh_ref(&self, place: &l::Place, prefix: &[l::Statement]) -> Result<l::Id> {
        let l::PlaceKind::Local(id) = place.kind else {
            return Err("String view requires a fresh reference local".into());
        };
        let declaration = self
            .body
            .locals
            .locals
            .iter()
            .find(|local| local.index == id);
        if id <= self.body.locals.arg_count
            || !scoped(place.ty.get(), self.bound)
            || !declaration.is_some_and(|local| same_ref(local.ty.get(), place.ty.get()))
            || !prefix
                .iter()
                .rev()
                .find_map(|statement| match statement.kind {
                    l::StatementKind::StorageLive(index) if index == id => Some(true),
                    l::StatementKind::StorageDead(index) if index == id => Some(false),
                    _ => None,
                })
                .unwrap_or(false)
        {
            return Err("String view local type, storage or region mismatch".into());
        }
        Ok(id)
    }

    fn loan(
        &mut self,
        statements: &[l::Statement],
        index: usize,
        dest: &l::Place,
        borrow: &l::Borrow,
    ) -> Result<()> {
        // The pattern scope already authenticated this exact adjacent
        // receiver, its source and all uses up to the final consumer.
        if let l::PlaceKind::Local(local) = dest.kind
            && self.receivers.contains(&local)
        {
            if !self.plan.loans.insert(local) {
                return Err("reused strip receiver".into());
            }
            return Ok(());
        }
        let readonly = self
            .readonly_field
            .filter(|contract| contract.matches_field(&borrow.place, self.body, self.bound));
        let owner = owner(
            borrow,
            self.records,
            self.indexed,
            readonly.map(|r| r.owner.parameter),
        )?;
        let receiver = self.fresh_ref(dest, &statements[..index])?;
        // A nested value call may produce the owned String immediately
        // before the borrow. fresh_ref checks the receiver is already live.
        // Its two occurrences still have to be this assignment and the
        // adjacent as_str call. The ownership pass checks the producer.
        let previous = index
            .checked_sub(1)
            .and_then(|i| statements.get(i))
            .map(|s| &s.kind);
        let computed = match previous {
            Some(l::StatementKind::Call(c))
                if self.records.text_fold(self.body)
                    && matches!(borrow.place.kind, l::PlaceKind::Local(_))
                    && matches!(c.dest.kind,l::PlaceKind::Local(id) if id==owner)
                    && self.records.owned_text.is_string(c.dest.ty.get()) =>
            {
                let [l::Operand::Move(p)] = c.call.args.as_slice() else {
                    return Err("nested String producer requires one value".into());
                };
                let l::PlaceKind::Local(id) = p.kind else {
                    return Err("nested String producer requires a local input".into());
                };
                if id <= self.body.locals.arg_count
                    || [owner, receiver].contains(&id)
                    || !matches!(statements.get(index+1).map(|s|&s.kind),Some(l::StatementKind::StorageDead(n)) if *n==id)
                {
                    return Err("nested String producer must retire its own input".into());
                }
                true
            }
            _ => false,
        };
        let consume = index + 1 + usize::from(computed);
        if owner == receiver
            || !matches!(shared_ref(dest.ty.get()), Some((_, adt)) if matches!(borrow.place.ty.get(), l::Type::Adt(source) if adt == source))
            || (!computed
                && !matches!(previous,Some(l::StatementKind::StorageLive(id)) if *id == receiver))
            || local_place_occurrences(self.raw, receiver) != 2
            || !self.plan.loans.insert(receiver)
        {
            return Err("String::as_str receiver escapes its adjacent shared loan".into());
        }
        let Some(l::Statement {
            kind: l::StatementKind::Call(call),
        }) = statements.get(consume)
        else {
            return Err("String loan must be immediately consumed by String::as_str".into());
        };
        if !self.records.owned_text.validate_as_str_call(call, true)?
            || !matches!(call.call.args.as_slice(), [l::Operand::Move(place)]
                if matches!(place.kind, l::PlaceKind::Local(id) if id == receiver)
                    && same_ref(place.ty.get(), dest.ty.get()))
        {
            return Err("String loan must be immediately consumed by String::as_str".into());
        }
        let l::Function::Regular(target) = &call.call.func;
        if !wire_views::body_region(&target.generics["regions"][0], self.bound) {
            return Err("String::as_str region out of scope".into());
        }
        let view = self.fresh_ref(&call.dest, &statements[..consume])?;
        if view == receiver || view == owner {
            return Err("String::as_str result must be a distinct local".into());
        }
        if readonly.is_some() {
            if self.plan.readonly_field.is_some() {
                return Err("private String scope requires one original field view".into());
            }
            self.readonly_field_unwind(call)?;
            self.plan.readonly_field = Some(readonly_field::Sites {
                receiver,
                carrier: view,
                ..Default::default()
            });
        }
        if readonly.is_none()
            && self.comparison.is_none()
            && (matches!(borrow.place.kind, l::PlaceKind::Local(_))
                || self.records.text_fold(self.body) && self.indexed.element_type(owner).is_some())
            && self.single_consumer(statements, consume + 1, owner, view, &call.dest)?
        {
            return Ok(());
        }
        self.check_window(statements, consume + 1, owner, receiver, view, &call.dest)
    }
}

pub(super) fn check_borrow(borrow: &l::Borrow, records: &RecordContext<'_>) -> Result<()> {
    if !matches!(borrow.kind, l::BorrowKind::Shared)
        || !records.owned_text.is_string(borrow.place.ty.get())
    {
        return Err("String::as_str requires an immutable String borrow".into());
    }
    let unit = records
        .owned_text
        .view_unit
        .ok_or("missing String view unit declaration")?;
    if borrow.ptr_metadata
        != json!({"Const":tag(json!({
            "kind":{"Adt":[null,[]]},"ty":adt(unit,Some("Tuple"))
        }))})
    {
        return Err("String::as_str loan requires exact unit pointer metadata".into());
    }
    Ok(())
}
