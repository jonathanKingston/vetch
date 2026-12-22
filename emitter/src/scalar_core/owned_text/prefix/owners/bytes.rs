//! An immutable byte view of one fresh String. The producer, loan and
//! consumer are adjacent apart from retiring the producer's temporary.
//! Only scalar work and checked byte operations precede the owner's drop.
use super::*;
use crate::scalar_core::{byte_slices, local_place_occurrences, owned_text::view};
use l::StatementKind as S;

const BAD: &str =
    "String::as_bytes requires an adjacent fresh local String and a scoped shared loan";

fn local(p: &l::Place) -> Result<l::Id> {
    match p.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err(BAD.into()),
    }
}

impl Scope<'_, '_> {
    fn shared_string(&self, ty: &l::Type) -> Result<u64> {
        let l::Type::Ref(r, inner, l::Mutability::Shared) = ty else {
            return Err(BAD.into());
        };
        if !self.records.owned_text.is_string(inner.get())
            || !wire_views::body_region(r, self.bound)
        {
            return Err(BAD.into());
        }
        r["Body"].as_u64().ok_or_else(|| BAD.into())
    }

    pub(super) fn byte_window(&self, block: &l::Block, owners: &mut Owners) -> Result<()> {
        let text = &self.records.owned_text;
        if !self.plan.is_empty()
            || self.records.wire_scope
            || !self.records.host_regions.is_empty()
            || self.records.shared_profile.is_none()
            || !matches!(self.locals.get(&0), Some(l::Type::Scalar(_)))
        {
            return Err(BAD.into());
        }
        let steps = &block.statements;
        let (index, call) = steps
            .iter()
            .enumerate()
            .find_map(|(i, step)| match &step.kind {
                S::Call(call) if text.as_bytes.contains_key(&byte_slices::function_id(call)) => {
                    Some((i, call))
                }
                _ => None,
            })
            .ok_or(BAD)?;
        text.as_bytes[&byte_slices::function_id(call)]
            .as_ref()
            .map_err(Clone::clone)?;
        let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
            return Err(BAD.into());
        };
        let l::Function::Regular(method) = &call.call.func;
        let [.., producer, reservation, retired] = &steps[..index] else {
            return Err(BAD.into());
        };
        let (S::Call(new), S::Assign(loan, l::Rvalue::Ref(borrow)), S::StorageDead(temp)) =
            (&producer.kind, &reservation.kind, &retired.kind)
        else {
            return Err(BAD.into());
        };
        let [l::Operand::Move(input)] = new.call.args.as_slice() else {
            return Err(BAD.into());
        };
        let l::Function::Regular(from) = &new.call.func;
        let owner = local(&new.dest)?;
        let borrowed = local(loan)?;
        let result = local(&call.dest)?;
        let region = self.shared_string(loan.ty.get())?;
        let slots = BTreeSet::from([owner, borrowed, result, *temp]);
        view::check_borrow(borrow, self.records)?;
        if slots.len() != 4
            || slots.iter().any(|id| *id <= self.args)
            || !text.validate_from_str_call(new, false)?
            || !wire_views::body_region(&from.generics["regions"][0], self.bound)
            || !matches!(input.ty.get(), l::Type::Ref(r, inner, l::Mutability::Shared)
                if wire_views::body_region(r,self.bound) && text.canonical_str(inner.get()))
            || local(input)? != *temp
            || local(&borrow.place)? != owner
            || !self.string(owner)
            || !text.is_string(new.dest.ty.get())
            || local(receiver)? != borrowed
            || self.shared_string(receiver.ty.get())? != region
            || self.shared_string(self.locals.get(&borrowed).ok_or(BAD)?)? != region
            || local_place_occurrences(self.raw, borrowed) != 2
            || !byte_slices::slice(call.dest.ty.get())
            || !matches!(call.dest.ty.get(),l::Type::Ref(r,_,_) if wire_views::body_region(r,self.bound))
            || !byte_slices::slice(self.locals.get(&result).ok_or(BAD)?)
            || call.call.safety != "Inherit"
            || method.generics.len() != 4
            || !matches!(method.generics.get("regions").map(Vec::as_slice),Some([r]) if wire_views::body_region(r,self.bound))
            || !["types", "const_generics", "trait_refs"]
                .iter()
                .all(|k| method.generics.get(*k).is_some_and(Vec::is_empty))
            || !matches!(steps.get(index+1).map(|s| &s.kind),Some(S::StorageDead(n)) if *n==borrowed)
        {
            return Err(BAD.into());
        }
        let raw = &self.raw["body"]["statements"];
        let slot = Slot {
            id: owner,
            assigned: true,
            live: true,
        };
        let mut live = BTreeSet::new();
        let mut released = false;
        for (i, step) in steps.iter().enumerate() {
            let original = &raw[i]["kind"];
            match &step.kind {
                S::StorageLive(id) if !released && live.insert(*id) => {}
                S::StorageDead(id) if *id != owner || released => {
                    live.remove(id);
                }
                S::Return if released && i + 1 == steps.len() && !live.contains(&owner) => {}
                _ if released => return Err(BAD.into()),
                S::Call(_) if i == index - 3 && slots.iter().all(|id| live.contains(id)) => {}
                S::Assign(..) if i == index - 2 => {}
                S::Call(c) if i >= index => {
                    if i != index {
                        match byte_slices::intrinsic(c, &self.records.byte_intrinsics)? {
                            Some(byte_slices::Intrinsic::Index) => continue,
                            Some(
                                byte_slices::Intrinsic::Length | byte_slices::Intrinsic::Empty,
                            ) => {}
                            _ => return Err(BAD.into()),
                        }
                    }
                    self.unwind(
                        &original["Call"]["on_unwind"],
                        std::slice::from_ref(&slot),
                        None,
                    )?;
                    owners.calls.insert(ptr::from_ref(c));
                }
                S::Assign(
                    dest,
                    l::Rvalue::Use(..) | l::Rvalue::BinaryOp(..) | l::Rvalue::UnaryOp(..),
                ) if matches!(dest.ty.get(), l::Type::Scalar(_)) => {}
                S::Assign(_, l::Rvalue::Ref(borrow))
                    if matches!(borrow.kind, l::BorrowKind::Shared) => {}
                S::Drop { .. } if i > index => {
                    let d = &original["Drop"];
                    self.drop(d, owner)?;
                    self.unwind(&d["on_unwind"], &[], None)?;
                    owners.drops.insert(ptr::from_ref(step));
                    released = true;
                }
                _ => return Err(BAD.into()),
            }
        }
        if !released
            || !matches!(steps.last().map(|s| &s.kind), Some(S::Return))
            || local_place_occurrences(self.raw, owner) != 3 + owners.calls.len()
        {
            return Err(BAD.into());
        }
        owners.receivers.insert(borrowed);
        owners.byte_view = Some(ptr::from_ref(call));
        Ok(())
    }
}
