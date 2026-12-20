//! A checked wire element can be observed until its shared loan terminates.
//! The original-body place inventory disallows every operation that captures,
//! mutates or otherwise uses the element beyond the admitted observations.
use super::{RecordContext, Result, c, l, local, local_place_occurrences, same_ref, wire_views};
use serde_json::Value;

pub(super) const REFUSAL: &str =
    "wire Vec::index requires one immediate shared element observation without escapes";

pub(super) fn field<'a>(
    place: &'a l::Place,
    reference: &l::Place,
    element: &l::Type,
) -> Option<&'a l::Type> {
    let l::PlaceKind::Projection(record, l::Projection::Field(None, _)) = &place.kind else {
        return None;
    };
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &record.kind else {
        return None;
    };
    (local(base).is_some()
        && local(base) == local(reference)
        && same_ref(base.ty.get(), reference.ty.get())
        && wire_views::same_record(record.ty.get(), element))
    .then_some(place.ty.get())
}

pub(super) struct Observation<'a, 'source> {
    pub(super) owner: l::Id,
    pub(super) result: l::Id,
    pub(super) reference: &'a l::Place,
    pub(super) element: &'a l::Type,
    pub(super) records: &'a RecordContext<'source>,
}

impl Observation<'_, '_> {
    pub(super) fn validate(
        &self,
        statements: &[l::Statement],
        raw: &Value,
        text_fold: bool,
    ) -> Result<()> {
        let alias = local(self.reference).expect("checked wire element alias");
        if text_fold && !statements.windows(2).any(|pair|matches!(
            (&pair[0].kind,&pair[1].kind),
            (l::StatementKind::StorageDead(a),l::StatementKind::StorageDead(b)) if *a==self.result && *b==alias)) {
            return Err(REFUSAL.into());
        }
        // Retain the older direct scalar observation path for callers that use
        // no text borrow or conditional element lifetime.
        if let [
            l::Statement {
                kind: l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Copy(value, _), _)),
            },
            l::Statement {
                kind: l::StatementKind::StorageDead(result),
            },
            l::Statement {
                kind: l::StatementKind::StorageDead(reference),
            },
            ..,
        ] = statements
        {
            if *result != self.result
                || *reference != alias
                || local(dest).is_none()
                || !self.scalar(value)
                || local_place_occurrences(raw, alias) != 3
            {
                return Err(REFUSAL.into());
            }
            return Ok(());
        }
        let first = statements
            .iter()
            .find(|statement| !matches!(statement.kind, l::StatementKind::StorageLive(_)));
        // The private fold may observe scalar fields before the text
        // projection. Every use and the lifetime of the element loan
        // are still checked by the walk and the raw occurrence count.
        if !text_fold
            && !matches!(first, Some(l::Statement {
            kind: l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
        }) if self.string_borrow(borrow))
        {
            return Err(REFUSAL.into());
        }
        let counts = &mut Counts {
            references: 2, // canonical reborrow assignment and FakeRead
            opened_text: false,
        };
        let live = Liveness {
            result: true,
            alias: true,
        };
        if self.walk(statements, counts, live, true)?.is_some()
            || !counts.opened_text
            || local_place_occurrences(raw, alias) != counts.references
        {
            return Err(REFUSAL.into());
        }
        Ok(())
    }

    fn scalar(&self, place: &l::Place) -> bool {
        field(place, self.reference, self.element).is_some_and(|ty| {
            matches!(
                crate::scalar_core::ty(ty),
                Ok(c::Type::UInt(c::UInt::U32) | c::Type::Bool)
            )
        })
    }

    fn string_borrow(&self, borrow: &l::Borrow) -> bool {
        matches!(borrow.kind, l::BorrowKind::Shared)
            && field(&borrow.place, self.reference, self.element)
                .is_some_and(|ty| self.records.owned_text.is_string(ty))
    }

    fn walk(
        &self,
        statements: &[l::Statement],
        counts: &mut Counts,
        mut live: Liveness,
        outer: bool,
    ) -> Result<Option<Liveness>> {
        let alias = local(self.reference).expect("checked wire element alias");
        for statement in statements {
            match &statement.kind {
                l::StatementKind::StorageDead(local) if *local == self.result => {
                    if !live.result {
                        return Err(REFUSAL.into());
                    }
                    live.result = false;
                }
                l::StatementKind::StorageDead(local) if *local == alias => {
                    if !live.alias {
                        return Err(REFUSAL.into());
                    }
                    live.alias = false;
                }
                l::StatementKind::StorageLive(local)
                    if [self.result, alias, self.owner].contains(local) =>
                {
                    return Err(REFUSAL.into());
                }
                l::StatementKind::StorageDead(local)
                    if *local == self.owner && (live.alias || live.result) =>
                {
                    return Err(REFUSAL.into());
                }
                l::StatementKind::Assign(
                    destination,
                    l::Rvalue::Use(l::Operand::Copy(place, _), _),
                ) if self.scalar(place) => {
                    if !live.alias
                        || local(destination)
                            .is_none_or(|id| [self.result, alias, self.owner].contains(&id))
                    {
                        return Err(REFUSAL.into());
                    }
                    counts.references += 1;
                }
                l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))
                    if self.string_borrow(borrow) =>
                {
                    if !live.alias
                        || counts.opened_text
                        || local(destination)
                            .is_none_or(|id| [self.result, alias, self.owner].contains(&id))
                    {
                        return Err(REFUSAL.into());
                    }
                    // The separately required String-view plan must validate
                    // its exact pointer metadata, call and readonly scope.
                    counts.opened_text = true;
                    counts.references += 1;
                }
                l::StatementKind::Switch(choice) => {
                    if matches!(&choice.data.scrutinee, l::Scrutinee::Value(l::Operand::Move(place))
                        if base(place) == Some(self.owner))
                    {
                        return Err(REFUSAL.into());
                    }
                    let mut joined = None;
                    for branch in &choice.branches {
                        let Some(next) = self.walk(&branch.statements, counts, live, false)? else {
                            continue;
                        };
                        if joined.is_some_and(|previous| previous != next) {
                            return Err(REFUSAL.into());
                        }
                        joined = Some(next);
                    }
                    let Some(joined) = joined else {
                        return Ok(None);
                    };
                    live = joined;
                }
                l::StatementKind::Loop(_) => return Err(REFUSAL.into()),
                l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                | l::StatementKind::Return => {
                    return Ok(None);
                }
                _ if live.alias || live.result => self.preserve_owner(statement)?,
                _ => {}
            }
            if outer && !live.alias && !live.result {
                return Ok(None);
            }
        }
        Ok(Some(live))
    }

    fn preserve_owner(&self, statement: &l::Statement) -> Result<()> {
        let read = |operand: &l::Operand| match operand {
            l::Operand::Const(_) => true,
            l::Operand::Read(_) => false,
            l::Operand::Move(place) => base(place) != Some(self.owner),
            l::Operand::Copy(place, _) => {
                base(place) != Some(self.owner)
                    || matches!(
                        crate::scalar_core::ty(place.ty.get()),
                        Ok(c::Type::UInt(_) | c::Type::Bool)
                    )
            }
        };
        let allowed = match &statement.kind {
            l::StatementKind::Assign(dest, value) => {
                base(dest) != Some(self.owner)
                    && match value {
                        l::Rvalue::Ref(borrow) => {
                            base(&borrow.place) != Some(self.owner)
                                || matches!(borrow.kind, l::BorrowKind::Shared)
                        }
                        l::Rvalue::Aggregate(_, values) => values.iter().all(read),
                        l::Rvalue::Use(value, _) | l::Rvalue::UnaryOp(_, value) => read(value),
                        l::Rvalue::BinaryOp(_, left, right) => read(left) && read(right),
                        l::Rvalue::Discriminant(_) => true,
                    }
            }
            l::StatementKind::Call(call) => {
                base(&call.dest) != Some(self.owner)
                    && call.call.args.iter().all(|arg| match arg {
                        l::Operand::Const(_) => true,
                        l::Operand::Read(_) => false,
                        l::Operand::Move(place) | l::Operand::Copy(place, _) => {
                            base(place) != Some(self.owner)
                        }
                    })
            }
            l::StatementKind::Drop { place, .. } => base(place) != Some(self.owner),
            _ => true,
        };
        if !allowed {
            return Err(REFUSAL.into());
        }
        Ok(())
    }
}

pub(super) fn base(place: &l::Place) -> Option<l::Id> {
    match &place.kind {
        l::PlaceKind::Local(id) => Some(*id),
        l::PlaceKind::Projection(base, _) => self::base(base),
        l::PlaceKind::Global(_) => None,
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Liveness {
    result: bool,
    alias: bool,
}
struct Counts {
    references: usize,
    opened_text: bool,
}
