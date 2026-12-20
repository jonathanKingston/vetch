//! Definite owned-value initialization on the original paths to a mixed suffix.
use super::*;

pub(super) fn validate(
    prefix: &[l::Statement],
    body: &l::StructuredBody,
    wire_records: &BTreeSet<l::Id>,
    transferred: &BTreeSet<l::Id>,
) -> Result<()> {
    if transferred.is_empty() {
        return Ok(());
    }
    let tracked = body
        .locals
        .locals
        .iter()
        .filter_map(|local| match shape(local.ty.get()) {
            Ok(Shape::Record(record)) if !wire_records.contains(&record) => Some(local.index),
            _ => None,
        })
        .collect();
    let live = walk(prefix, &tracked, BTreeSet::new())?.unwrap_or_default();
    if !transferred.is_subset(&live) {
        return Err(
            "mixed storage transfer requires a live owned record on each incoming path".into(),
        );
    }
    Ok(())
}

fn root(place: &l::Place) -> Option<l::Id> {
    match &place.kind {
        l::PlaceKind::Local(id) => Some(*id),
        l::PlaceKind::Projection(base, _) => root(base),
        l::PlaceKind::Global(_) => None,
    }
}

fn read(
    place: &l::Place,
    tracked: &BTreeSet<l::Id>,
    live: &BTreeSet<l::Id>,
) -> Result<Option<l::Id>> {
    let local = root(place).filter(|id| tracked.contains(id));
    if local.is_some_and(|id| !live.contains(&id)) {
        return Err("mixed storage prelude reads an uninitialized or moved record".into());
    }
    Ok(local)
}

fn operands<'a>(
    values: impl IntoIterator<Item = &'a l::Operand>,
    tracked: &BTreeSet<l::Id>,
    live: &mut BTreeSet<l::Id>,
) -> Result<()> {
    for value in values {
        match value {
            l::Operand::Read(_) => {
                return Err("mixed storage prelude refuses const item reads".into());
            }
            l::Operand::Move(place) => {
                if let Some(id) = read(place, tracked, live)? {
                    if !matches!(place.kind, l::PlaceKind::Local(_)) {
                        return Err("mixed storage prelude refuses partial record moves".into());
                    }
                    live.remove(&id);
                }
            }
            l::Operand::Copy(place, _) => {
                if read(place, tracked, live)?.is_some()
                    && matches!(place.ty.get(), l::Type::Adt(_))
                {
                    return Err("mixed storage prelude refuses whole record copies".into());
                }
            }
            l::Operand::Const(_) => {}
        }
    }
    Ok(())
}

fn store(place: &l::Place, tracked: &BTreeSet<l::Id>, live: &mut BTreeSet<l::Id>) -> Result<()> {
    let Some(id) = root(place).filter(|id| tracked.contains(id)) else {
        return Ok(());
    };
    if !matches!(place.kind, l::PlaceKind::Local(_)) || !live.insert(id) {
        return Err("mixed storage prelude requires a fresh whole-record destination".into());
    }
    Ok(())
}

fn walk(
    statements: &[l::Statement],
    tracked: &BTreeSet<l::Id>,
    mut live: BTreeSet<l::Id>,
) -> Result<Option<BTreeSet<l::Id>>> {
    for statement in statements {
        match &statement.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                live.remove(id);
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                read(place, tracked, &live)?;
            }
            l::StatementKind::Assign(dest, value) => {
                match value {
                    l::Rvalue::Use(value, mode) => {
                        if matches!(value, l::Operand::Move(p) if root(p).is_some_and(|id| tracked.contains(&id)))
                            && mode != "Yes"
                        {
                            return Err(
                                "mixed storage requires an exact prelude record move".into()
                            );
                        }
                        operands([value], tracked, &mut live)?;
                    }
                    l::Rvalue::UnaryOp(_, value) => operands([value], tracked, &mut live)?,
                    l::Rvalue::BinaryOp(_, a, b) => operands([a, b], tracked, &mut live)?,
                    l::Rvalue::Aggregate(_, fields) => operands(fields, tracked, &mut live)?,
                    l::Rvalue::Discriminant(place) => {
                        read(place, tracked, &live)?;
                    }
                    l::Rvalue::Ref(borrow) => {
                        if root(&borrow.place).is_some_and(|local| tracked.contains(&local)) {
                            return Err("mixed storage prelude cannot loan an owned record".into());
                        }
                    }
                }
                store(dest, tracked, &mut live)?;
            }
            l::StatementKind::Call(call) => {
                operands(&call.call.args, tracked, &mut live)?;
                store(&call.dest, tracked, &mut live)?;
            }
            l::StatementKind::Drop { place, .. } => {
                if let Some(id) = root(place) {
                    if tracked.contains(&id) && !matches!(place.kind, l::PlaceKind::Local(_)) {
                        return Err("mixed storage prelude refuses partial record drops".into());
                    }
                    live.remove(&id);
                }
            }
            l::StatementKind::Switch(switch) => {
                match &switch.data.scrutinee {
                    l::Scrutinee::Value(value) => operands([value], tracked, &mut live)?,
                    l::Scrutinee::Discriminant(place) => {
                        read(place, tracked, &live)?;
                    }
                }
                let mut joined: Option<BTreeSet<l::Id>> = None;
                for branch in &switch.branches {
                    if let Some(exit) = walk(&branch.statements, tracked, live.clone())? {
                        if let Some(state) = &mut joined {
                            state.retain(|id| exit.contains(id));
                        } else {
                            joined = Some(exit);
                        }
                    }
                }
                let Some(joined) = joined else {
                    return Ok(None);
                };
                live = joined;
            }
            l::StatementKind::Return | l::StatementKind::Panic(_) => return Ok(None),
            _ => {
                return Err(
                    "mixed storage record transfer requires an acyclic checked prelude".into(),
                );
            }
        }
    }
    Ok(Some(live))
}
