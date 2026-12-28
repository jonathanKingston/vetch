//! One fresh Vec<u8> filled inside a loop over a shared byte slice.
//! This proves the owner, reservation and cleanup schedule. The scalar
//! frontend still lowers each branch, index, increment and append.
use super::*;
use crate::scalar_core::{byte_slices, readonly_host_leaf};
use l::StatementKind as S;

const BAD_LOOP: &str = "expected an unaliased fresh byte vector and scoped pushes";

fn copies(value: &Value, byte: &Value, offset: &Value) -> Result<()> {
    match value {
        Value::Array(items) => {
            for item in items {
                copies(item, byte, offset)?;
            }
        }
        Value::Object(fields) => {
            if let Some(copy) = fields.get("Copy") {
                let expected =
                    match copy[0]["ty"]["Untagged"]["Scalar"]["Integer"]["Unsigned"].as_str() {
                        Some("U8") => byte,
                        Some("Usize") => offset,
                        _ => return Err(BAD_LOOP.into()),
                    };
                if &copy[1] != expected {
                    return Err("byte loop Copy implementation mismatch".into());
                }
            }
            for field in fields.values() {
                copies(field, byte, offset)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn bind<'a>(
    body: &'a l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Returned<'a>> {
    let source = records.pattern_source.ok_or(BAD_LOOP)?;
    copies(
        raw,
        &readonly_host_leaf::copy_u8(source)?,
        &readonly_host_leaf::copy_usize(source)?,
    )?;
    let [start, rest @ .., ret] = body.body.statements.as_slice() else {
        return Err(BAD_LOOP.into());
    };
    let (before, after) = rest.split_at(
        rest.iter()
            .position(|s| matches!(s.kind, S::Loop(_)))
            .ok_or(BAD_LOOP)?,
    );
    let [loop_step, after @ ..] = after else {
        return Err(BAD_LOOP.into());
    };
    let S::Loop(block) = &loop_step.kind else {
        return Err(BAD_LOOP.into());
    };
    let (live, setup) = before.split_at(
        before
            .iter()
            .position(|s| matches!(s.kind, S::Call(_)))
            .ok_or(BAD_LOOP)?,
    );
    let [constructor, read, initialized @ ..] = setup else {
        return Err(BAD_LOOP.into());
    };
    let (S::Call(new), S::Borrowck(l::Borrowck::FakeRead(first))) = (&constructor.kind, &read.kind)
    else {
        return Err(BAD_LOOP.into());
    };
    let id = local(&new.dest)?;
    let mut gone = after
        .iter()
        .skip_while(|s| matches!(s.kind, S::StorageDead(k) if k > 1 && k != id));
    let Some(S::Assign(result, l::Rvalue::Use(l::Operand::Move(moved), mode))) =
        gone.next().map(|s| &s.kind)
    else {
        return Err(BAD_LOOP.into());
    };
    let drop = gone
        .find(|s| !matches!(s.kind, S::StorageDead(k) if k > 1 && k != id))
        .ok_or(BAD_LOOP)?;
    if !matches!(gone.next().map(|s| &s.kind), Some(S::StorageDead(k)) if *k == id) {
        return Err(BAD_LOOP.into());
    }
    let retired = &after[after.len() - gone.count()..];
    let types: BTreeMap<_, _> = body
        .locals
        .locals
        .iter()
        .map(|l| (l.index, l.ty.get()))
        .collect();
    let vector = *types.get(&0).ok_or(BAD_LOOP)?;
    let owner = Owner {
        id,
        vector,
        retired,
        types,
        records,
        region_count: raw["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or(BAD_LOOP)?,
    };
    let mut dead = BTreeSet::new();
    if id <= 1
        || owner.types.len() != body.locals.locals.len()
        || !matches!(start.kind, S::StorageLive(0))
        || !matches!(ret.kind, S::Return)
        || !live
            .iter()
            .all(|s| matches!(s.kind, S::StorageLive(k) if k > 1))
        || live
            .iter()
            .filter(|s| matches!(s.kind, S::StorageLive(k) if k == id))
            .count()
            != 1
        || !matches!(result.kind, l::PlaceKind::Local(0))
        || mode != "Yes"
        || !same_type(result.ty.get(), vector)
        || !same_type(owner.types.get(&id).ok_or(BAD_LOOP)?, vector)
        || !records.vectors.validate_new_call(new, false)?
        || !retired.iter().all(|s| {
            matches!(s.kind, S::StorageDead(k)
            if k != 0 && k != id && owner.types.contains_key(&k) && dead.insert(k))
        })
        || !dead.contains(&1)
    {
        return Err(BAD_LOOP.into());
    }
    for place in [&new.dest, first, moved] {
        owner.check(place)?;
    }
    owner.resume(&new.on_unwind.statements)?;
    owner.release(drop, false)?;
    for s in initialized {
        match &s.kind {
            S::StorageLive(k) if *k > 1 && *k != id => {}
            S::Assign(p, l::Rvalue::Use(..)) | S::Borrowck(l::Borrowck::FakeRead(p))
                if p.ty.get().unsigned("Usize") && local(p)? > 1 => {}
            _ => return Err(BAD_LOOP.into()),
        }
    }
    check_loop(block, raw, &owner)
}

fn check_loop<'a>(block: &'a l::Block, raw: &Value, owner: &Owner<'_, '_>) -> Result<Returned<'a>> {
    let mut plan = Returned {
        owner: owner.id,
        appends: vec![],
        calls: vec![],
    };
    let mut active = BTreeSet::new();
    let mut pending = None;
    let [steps @ .., back] = block.statements.as_slice() else {
        return Err(BAD_LOOP.into());
    };
    if !matches!(back.kind, S::Continue(0)) {
        return Err(BAD_LOOP.into());
    }
    for s in steps {
        match &s.kind {
            S::StorageLive(k) if *k > 1 && *k != owner.id && active.insert(*k) => {}
            S::StorageDead(k) if active.remove(k) => {
                if matches!(pending, Some((_, loan, _)) if *k == loan) {
                    return Err(BAD_LOOP.into());
                }
            }
            S::Switch(switch)
                if pending.is_none()
                    && switch.branches.iter().all(|b| {
                        matches!(
                            b.statements.as_slice(),
                            [] | [l::Statement { kind: S::Break(0) }]
                        )
                    }) => {}
            S::Assign(dest, l::Rvalue::Ref(receiver))
                if matches!(receiver.kind, l::BorrowKind::TwoPhaseMut) =>
            {
                owner.check(&receiver.place)?;
                let loan = local(dest)?;
                let l::Type::Ref(region, inner, l::Mutability::Mut) = dest.ty.get() else {
                    return Err(BAD_LOOP.into());
                };
                if pending.is_some()
                    || !active.contains(&loan)
                    || !same_type(inner.get(), owner.vector)
                    || !same_loan(owner.types.get(&loan).ok_or(BAD_LOOP)?, dest.ty.get())
                    || body_region(region).is_none_or(|i| i >= owner.region_count)
                    || local_place_occurrences(raw, loan) != 2
                {
                    return Err(BAD_LOOP.into());
                }
                pending = Some((s, loan, receiver));
            }
            S::Assign(p, l::Rvalue::Ref(_) | l::Rvalue::Use(..) | l::Rvalue::BinaryOp(..))
                if local(p)? > 1
                    && (matches!(p.ty.get(), l::Type::Scalar(_))
                        || byte_slices::slice(p.ty.get())) => {}
            S::Call(call) => {
                let records = owner.records;
                match byte_slices::intrinsic(call, &records.byte_intrinsics)? {
                    Some(byte_slices::Intrinsic::Index) => continue,
                    Some(byte_slices::Intrinsic::Length | byte_slices::Intrinsic::Empty) => {}
                    None if records.vectors.validate_returned_push(call)? => {
                        let (reservation, loan, receiver) = pending.take().ok_or(BAD_LOOP)?;
                        let [l::Operand::Move(arg), l::Operand::Move(value)] =
                            call.call.args.as_slice()
                        else {
                            return Err(BAD_LOOP.into());
                        };
                        let l::Function::Regular(method) = &call.call.func;
                        check_borrow(receiver, call.dest.ty.get())?;
                        if local(arg)? != loan
                            || !same_loan(owner.types[&loan], arg.ty.get())
                            || !active.contains(&local(value)?)
                            || !byte_slices::byte(value.ty.get())
                            || body_region(&method.generics["regions"][0])
                                .is_none_or(|i| i >= owner.region_count)
                        {
                            return Err(BAD_LOOP.into());
                        }
                        plan.appends.push(Append {
                            reservation,
                            loan,
                            receiver,
                            call,
                        });
                    }
                    _ => return Err(BAD_LOOP.into()),
                }
                let (release, resume) = call.on_unwind.statements.split_first().ok_or(CLEANUP)?;
                owner.release(release, true)?;
                owner.resume(resume)?;
                plan.calls.push(call);
            }
            _ => return Err(BAD_LOOP.into()),
        }
    }
    // Only new, its fake read, the transfer and final drop may mention the owner
    // outside the reservations and per-call unwind drops. Count dead code too.
    if pending.is_some()
        || plan.appends.is_empty()
        || local_place_occurrences(raw, owner.id) != 4 + plan.appends.len() + plan.calls.len()
        || local_place_occurrences(raw, 0) != 1
    {
        return Err(BAD_LOOP.into());
    }
    Ok(plan)
}
