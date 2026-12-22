//! A fresh vector returned after straight-line pushes or a byte-slice loop. The
//! unhosted argument path accepts copied scalars and trivial u32/Boolean rows.
//! A reservation may surround scalar calls, including authorized imports.
//! No argument can observe the owner. Check the drop on each unwind edge
//! before allowing the ordinary scalar lowering to consume that call.
use super::{
    Result,
    bounded_map::observations::Append,
    l,
    push_intrinsic::{body_region, check_borrow, same_loan},
    word_arguments::same_element as same_type,
};
use crate::scalar_core::{
    RecordContext, c, local_place_occurrences, optional_drops::check_cleanup_termination,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
mod byte_loop;

impl super::Intrinsics {
    pub(in crate::scalar_core) fn validate_returned_push(
        &self,
        call: &l::CallStatement,
    ) -> Result<bool> {
        self.validate_push_operands(call, same_type)
    }
}

impl RecordContext<'_> {
    // The call graph needs an output type before body checking. A numeric
    // vector is materialized only for the result and its checked fresh owner.
    // Inputs, fields, arbitrary temporaries and host capabilities use ty().
    pub(crate) fn returned_ty(&self, t: &l::Type) -> Result<c::Type> {
        if self.shared_profile.is_some()
            && !self.wire_scope
            && self.host_regions.is_empty()
            && let Some(element) = self.vectors.element(t)?
        {
            match super::super::ty(element.get()) {
                Ok(c::Type::I32) => return Ok(c::Type::Vector(c::VectorElement::I32)),
                Ok(c::Type::F64) => return Ok(c::Type::Vector(c::VectorElement::F64)),
                _ => {}
            }
        }
        self.ty(t)
    }
}

const BAD: &str = "expected a private fresh Vec with ordered scalar appends";
const CLEANUP: &str = "fresh Vec needs its own exact release and resume";

pub(in crate::scalar_core) struct Returned<'a> {
    pub owner: l::Id,
    pub appends: Vec<Append<'a>>,
    pub calls: Vec<&'a l::CallStatement>,
}

fn local(p: &l::Place) -> Result<l::Id> {
    match p.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err(BAD.into()),
    }
}

struct Owner<'a, 's> {
    id: l::Id,
    vector: &'a l::Type,
    region_count: u64,
    retired: &'a [l::Statement],
    types: BTreeMap<l::Id, &'a l::Type>,
    records: &'a RecordContext<'s>,
}
impl Owner<'_, '_> {
    fn check(&self, p: &l::Place) -> Result<()> {
        if local(p)? != self.id || !same_type(p.ty.get(), self.vector) {
            return Err(BAD.into());
        }
        Ok(())
    }

    fn resume(&self, cleanup: &[l::Statement]) -> Result<()> {
        let Some((last, prefix)) = cleanup.split_last() else {
            return Err(CLEANUP.into());
        };
        if !matches!(last.kind, l::StatementKind::UnwindResume)
            || prefix.len() != self.retired.len()
            || !prefix.iter().zip(self.retired).all(|(a, b)| {
                matches!((&a.kind, &b.kind), (l::StatementKind::StorageDead(i),
                    l::StatementKind::StorageDead(j)) if i == j)
            })
        {
            return Err(CLEANUP.into());
        }
        Ok(())
    }

    fn release(&self, s: &l::Statement, unwind: bool) -> Result<()> {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &s.kind
        else {
            return Err(CLEANUP.into());
        };
        self.check(place)?;
        if !self
            .records
            .vectors
            .validate_drop_metadata(place, fn_ptr, kind)?
            || body_region(&fn_ptr["generics"]["regions"][0]).is_none_or(|r| r >= self.region_count)
        {
            return Err(CLEANUP.into());
        }
        if unwind {
            let panic = self.records.vectors.panic_in_cleanup.ok_or(CLEANUP)?;
            check_cleanup_termination(on_unwind, &self.types, panic)?;
        } else {
            let resume: l::Block =
                serde_json::from_value(on_unwind.clone()).map_err(|_| CLEANUP)?;
            self.resume(&resume.statements)?;
        }
        Ok(())
    }
}

fn retire_arguments(steps: &[l::Statement], n: usize) -> bool {
    steps.len() == n
        && steps
            .iter()
            .zip((1..=n).rev())
            .all(|(s, id)| matches!(s.kind, l::StatementKind::StorageDead(k) if k == id))
}

pub(in crate::scalar_core) fn bind<'a>(
    body: &'a l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Option<Returned<'a>>> {
    use l::StatementKind as S;
    let arguments = body.locals.arg_count;
    if arguments == 1
        && body
            .body
            .statements
            .iter()
            .any(|s| matches!(s.kind, S::Loop(_)))
        && body
            .locals
            .locals
            .iter()
            .any(|l| l.index == 1 && super::super::byte_slices::slice(l.ty.get()))
        && let Some(output) = body.locals.locals.iter().find(|l| l.index == 0)
        && records
            .vectors
            .element(output.ty.get())?
            .is_some_and(|t| super::super::byte_slices::byte(t.get()))
    {
        return byte_loop::bind(body, raw, records).map(Some);
    }
    let Some((ret, prefix)) = body.body.statements.split_last() else {
        return Ok(None);
    };
    let Some(split) = prefix.len().checked_sub(arguments) else {
        return Ok(None);
    };
    let (steps, retired) = prefix.split_at(split);
    let [
        start,
        live,
        constructor,
        read,
        middle @ ..,
        transfer,
        drop,
        dead,
    ] = steps
    else {
        return Ok(None);
    };
    let (S::Call(new), S::Assign(result, l::Rvalue::Use(l::Operand::Move(source), mode))) =
        (&constructor.kind, &transfer.kind)
    else {
        return Ok(None);
    };
    if !matches!(result.kind, l::PlaceKind::Local(0)) || !records.vectors.matches_new_call(new)? {
        return Ok(None);
    }

    let Some(element) = records.vectors.element(result.ty.get())? else {
        return Ok(None);
    };
    // A product may mix primitive fields. Authenticate each Copy against
    // the type of the actual parameter, independently of the row layout.
    let row = matches!(element.get(), l::Type::Adt(_));
    let argument = |ty: &l::Type| {
        if row {
            ty.unsigned("U32") || matches!(ty, l::Type::Scalar(l::Scalar::Bool))
        } else {
            same_type(ty, element.get())
        }
    };
    if arguments == 0 {
        if !element.get().unsigned("U32") {
            return Ok(None);
        }
    } else if let l::Type::Adt(adt) = element.get() {
        let source = records.pattern_source.ok_or(BAD)?;
        crate::scalar_core::wire_drop::Releases::require_trivial_element(source, records, adt)
            .map_err(|_| "fresh Vec requires a scalar row with no destructor")?;
    }
    let mut witnesses = BTreeMap::new();
    let id = local(&new.dest)?;
    let types: BTreeMap<_, _> = body
        .locals
        .locals
        .iter()
        .map(|l| (l.index, l.ty.get()))
        .collect();
    if arguments > 0 {
        use crate::scalar_core::readonly_host_leaf as copy;
        let source = records.pattern_source.ok_or(BAD)?;
        // Numeric vectors have homogeneous parameters. For rows the Boolean
        // and u32 implementations may differ, or only one may be present.
        for param in 1..=arguments {
            let ty = *types.get(&param).ok_or(BAD)?;
            if !argument(ty) {
                return Err(BAD.into());
            }
            let boolean = matches!(ty, l::Type::Scalar(l::Scalar::Bool));
            if let std::collections::btree_map::Entry::Vacant(entry) = witnesses.entry(boolean) {
                entry.insert(match super::super::ty(ty) {
                    Ok(c::Type::UInt(c::UInt::U8)) => copy::copy_u8(source)?,
                    Ok(c::Type::UInt(c::UInt::U32)) => copy::copy_u32(source)?,
                    Ok(c::Type::Bool) => copy::copy_bool(source)?,
                    Ok(c::Type::I32) => copy::copy_i32(source)?,
                    Ok(c::Type::F64) => copy::copy_f64(source)?,
                    _ => return Err(BAD.into()),
                });
            }
        }
    }
    let vector = *types.get(&id).ok_or(BAD)?;
    let owner = Owner {
        id,
        retired,
        vector,
        types,
        records,
        region_count: raw["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or(BAD)?,
    };
    // The normal exit is the reference for all unwind paths. Validate its
    // argument order before reporting a cleanup mismatch against it.
    if !retire_arguments(retired, arguments) {
        return Err(BAD.into());
    }
    owner.resume(&new.on_unwind.statements)?;
    if id <= arguments
        || mode != "Yes"
        || !matches!(start.kind, S::StorageLive(0))
        || !matches!(live.kind,S::StorageLive(k) if k==id)
        || !matches!(dead.kind,S::StorageDead(k) if k==id)
        || !matches!(ret.kind, S::Return)
        || !same_type(result.ty.get(), vector)
        || !same_type(owner.types.get(&0).ok_or(BAD)?, vector)
        || owner.types.len() != body.locals.locals.len()
        || !records.vectors.validate_new_call(new, false)?
    {
        return Err(BAD.into());
    }
    let S::Borrowck(l::Borrowck::FakeRead(first)) = &read.kind else {
        return Err(BAD.into());
    };
    for place in [&new.dest, first, source] {
        owner.check(place)?;
    }
    owner.release(drop, false)?;

    // The first four statements establish the output, owner, new and
    // fake read. Copy witnesses must use the corresponding raw statement.
    let raw_steps = raw["Structured"]["body"]["statements"]
        .as_array()
        .ok_or(BAD)?;
    if raw_steps.len() != body.body.statements.len() {
        return Err(BAD.into());
    }
    let mut active = BTreeSet::new();
    let mut initialized = BTreeSet::new();
    let mut seen: BTreeSet<_> = (0..=arguments).chain([id]).collect();
    let mut pending = None;
    let mut plan = Returned {
        owner: id,
        appends: vec![],
        calls: vec![],
    };
    for (index, statement) in middle.iter().enumerate() {
        match &statement.kind {
            S::StorageLive(k) if owner.types.contains_key(k) && seen.insert(*k) => {
                active.insert(*k);
            }
            S::StorageDead(k) if active.remove(k) => {
                initialized.remove(k);
            }
            S::Assign(dest, l::Rvalue::Ref(borrow)) if pending.is_none() => {
                owner.check(&borrow.place)?;
                let loan = local(dest)?;
                let l::Type::Ref(r, inner, l::Mutability::Mut) = dest.ty.get() else {
                    return Err(BAD.into());
                };
                if !active.contains(&loan)
                    || !initialized.insert(loan)
                    || !same_type(inner.get(), vector)
                    || !same_loan(owner.types[&loan], dest.ty.get())
                    || body_region(r).is_none_or(|n| n >= owner.region_count)
                    || local_place_occurrences(raw, loan) != 2
                {
                    return Err(BAD.into());
                }
                pending = Some((statement, loan, borrow));
            }
            S::Assign(dest, l::Rvalue::Use(l::Operand::Copy(arg, _), mode)) if arguments > 0 => {
                let slot = local(dest)?;
                let param = local(arg)?;
                // The typed decoder drops Copy evidence. Check the original operand too.
                let step = &raw_steps[4 + index]["kind"]["Assign"];
                if pending.is_none()
                    || mode != "Yes"
                    || !active.contains(&slot)
                    || !initialized.insert(slot)
                    || !(1..=arguments).contains(&param)
                    || !same_type(owner.types[&param], arg.ty.get())
                    || !same_type(owner.types[&slot], arg.ty.get())
                    || !same_type(dest.ty.get(), arg.ty.get())
                    || Some(&step[1]["Use"][0]["Copy"][1])
                        != witnesses.get(&matches!(arg.ty.get(), l::Type::Scalar(l::Scalar::Bool)))
                {
                    return Err(BAD.into());
                }
            }
            S::Assign(dest, l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), fields))
                if arguments > 0 =>
            {
                let slot = local(dest)?;
                if pending.is_none()
                    || !active.contains(&slot)
                    || !matches!(element.get(),l::Type::Adt(t) if t==adt)
                    || !same_type(owner.types[&slot], element.get())
                    || !same_type(dest.ty.get(), element.get())
                    || !initialized.insert(slot)
                {
                    return Err(BAD.into());
                }
                for item in fields {
                    let l::Operand::Move(p) = item else {
                        return Err(BAD.into());
                    };
                    let temp = local(p)?;
                    if !initialized.remove(&temp)
                        || !argument(owner.types[&temp])
                        || !same_type(owner.types[&temp], p.ty.get())
                    {
                        return Err(BAD.into());
                    }
                }
            }
            S::Call(call) => {
                let dest = local(&call.dest)?;
                if !active.contains(&dest)
                    || !initialized.insert(dest)
                    || !same_type(owner.types[&dest], call.dest.ty.get())
                {
                    return Err(BAD.into());
                }
                let Some((release, resume)) = call.on_unwind.statements.split_first() else {
                    return Err(CLEANUP.into());
                };
                owner.release(release, true)?;
                owner.resume(resume)?;
                plan.calls.push(call);
                if records.vectors.validate_returned_push(call)? {
                    let (reservation, loan, receiver) = pending.take().ok_or(BAD)?;
                    let [l::Operand::Move(arg), l::Operand::Move(value)] =
                        call.call.args.as_slice()
                    else {
                        return Err(BAD.into());
                    };
                    let l::Function::Regular(reference) = &call.call.func;
                    check_borrow(receiver, call.dest.ty.get())?;
                    if local(arg)? != loan
                        || !initialized.remove(&loan)
                        || !same_loan(owner.types[&loan], arg.ty.get())
                        || !initialized.remove(&local(value)?)
                        || !same_type(owner.types[&local(value)?], value.ty.get())
                        || body_region(&reference.generics["regions"][0])
                            .is_none_or(|r| r >= owner.region_count)
                    {
                        return Err(BAD.into());
                    }
                    plan.appends.push(Append {
                        reservation,
                        loan,
                        receiver,
                        call,
                    });
                } else {
                    if arguments != 0
                        || pending.is_none()
                        || records.ty(call.dest.ty.get())? != c::Type::UInt(c::UInt::U32)
                    {
                        return Err(BAD.into());
                    }
                    for operand in &call.call.args {
                        match operand {
                            l::Operand::Move(p)
                                if local(p)? != dest
                                    && initialized.remove(&local(p)?)
                                    && same_type(owner.types[&local(p)?], p.ty.get())
                                    && records.ty(p.ty.get())? == c::Type::UInt(c::UInt::U32) => {}
                            l::Operand::Const(v)
                                if records.ty(v.get().ty.get())? == c::Type::UInt(c::UInt::U32) => {
                            }
                            _ => return Err(BAD.into()),
                        }
                    }
                }
            }
            _ => return Err(BAD.into()),
        }
    }
    // Constructor, fake read, final move, conditional drop, reservations
    // and one cleanup per call exhaust every possible owner occurrence.
    if pending.is_some()
        || !active.is_empty()
        || plan.appends.is_empty()
        || plan.appends.len() > c::VECTOR_APPEND_MAX_LENGTH as usize
        || local_place_occurrences(raw, id) != 4 + plan.calls.len() + plan.appends.len()
        || local_place_occurrences(raw, 0) != 1
    {
        return Err(BAD.into());
    }
    Ok(Some(plan))
}

// The regular fresh-return validator checks reservations, exact Copy
// dictionaries, transfers, retirement and unwind paths. Recover the order
// of scalar arguments reaching the pushes for the functional cross-check.
impl RecordContext<'_> {
    pub(crate) fn returned_word_parameters(
        &self,
        declaration: &l::Declaration,
        arity: usize,
    ) -> Result<Vec<usize>> {
        use crate::scalar_core::dispatch_prefix::nominals;
        use l::StatementKind as S;
        let raw = &declaration.body;
        let l::Body::Structured(body) = serde_json::from_value(raw.clone()).map_err(|_| BAD)?
        else {
            return Err(BAD.into());
        };
        let locals = &raw["Structured"]["locals"]["locals"];
        let inputs = (1..=arity).map(|i| &locals[i]["ty"]).collect::<Vec<_>>();
        if arity == 0
            || body.locals.arg_count != arity
            || body.locals.locals.len() <= arity
            || !body.locals.locals[1..=arity]
                .iter()
                .all(|a| a.ty.get().unsigned("U32"))
            || self.returned_ty(body.locals.locals[0].ty.get())?
                != c::Type::Vector(c::VectorElement::UInt(c::UInt::U32))
            || declaration.signature != nominals::signature(&inputs, &locals[0]["ty"])
            || serde_json::to_value(&declaration.generics).ok() != Some(nominals::binders(false))
        {
            return Err(BAD.into());
        }
        let plan = bind(&body, raw, self)?.ok_or(BAD)?;
        let mut copies = BTreeMap::new();
        for step in &body.body.statements {
            if let S::Assign(dest, l::Rvalue::Use(l::Operand::Copy(arg, _), _)) = &step.kind
                && copies
                    .insert(local(dest)?, local(arg)?.checked_sub(1).ok_or(BAD)?)
                    .is_some()
            {
                return Err(BAD.into());
            }
        }
        if plan.appends.len() != plan.calls.len() || plan.appends.len() != copies.len() {
            return Err(BAD.into());
        }
        plan.appends
            .into_iter()
            .map(|append| {
                let [_, l::Operand::Move(item)] = append.call.call.args.as_slice() else {
                    return Err(BAD.into());
                };
                copies.remove(&local(item)?).ok_or_else(|| BAD.into())
            })
            .collect()
    }
}
