//! Charon may switch directly on the Copy payload or put the Some guard
//! after an early-returning None arm. In these shapes the projected copies
//! are the final uses of the scrutinee. Bind the payload to that now-vacant
//! slot only on the Some edge, never as a generally readable enum field.
use super::{
    Captures, Result, SOME_TAG, adt, body_region, l, local, local_place_occurrences,
    optional_records, unit_metadata,
};
use crate::scalar_core::{RecordContext, c, ty};
use serde_json::Value;
use std::{collections::BTreeSet, ptr};

const INVALID: &str = "invalid scalar Option payload projection or guard";

impl Captures<'_> {
    pub(crate) fn payload_switch(&self, switch: &l::Switch) -> bool {
        self.payload_switches.contains(&ptr::from_ref(switch))
    }

    pub(crate) fn payload_copy(&self, operand: &l::Operand) -> Option<l::Id> {
        self.payload_copies.get(&ptr::from_ref(operand)).copied()
    }

    pub(super) fn bind_patterns(
        &mut self,
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<()> {
        let Some(source) = records.pattern_source else {
            return Ok(());
        };
        let statements = &body.body.statements;
        for (index, statement) in statements.iter().enumerate() {
            let l::StatementKind::Switch(switch) = &statement.kind else {
                continue;
            };
            let l::Scrutinee::Discriminant(option) = &switch.data.scrutinee else {
                continue;
            };
            let (Some(owner), Some(adt)) = (local(option), adt(option)) else {
                continue;
            };
            if owner <= body.locals.arg_count || !records.is_optional(adt) {
                continue;
            }
            // Inspect the source payload before asking for a Core carrier.
            // In particular, strip_prefix returns Option<&str>. Its borrow
            // must be discharged by the text-view plan, not a scalar capture.
            let Some(element) = records.optional_payload(adt)? else {
                continue;
            };
            let Ok(payload @ (c::Type::Bool | c::Type::I32 | c::Type::UInt(c::UInt::U32))) =
                ty(element.get())
            else {
                continue;
            };
            let (none, some) = optional_records::scalar_arms(switch, adt)?;
            let some = &switch.branches[some].statements;
            let site = Site {
                owner,
                adt,
                payload,
                raw: &raw["Structured"],
                locals: &body.locals,
            };
            let guard = some.is_empty()
                && switch.branches[none]
                    .statements
                    .last()
                    .is_some_and(|s| matches!(s.kind, l::StatementKind::Return));
            let mut copies = vec![];
            let guards = if guard {
                let rest = &statements[index + 1..];
                if !matches!(
                    rest.get(1).map(|s| &s.kind),
                    Some(l::StatementKind::Assign(_, l::Rvalue::Ref(_)))
                ) {
                    continue;
                }
                site.guard(source, rest, self).ok_or(INVALID)?;
                site.collect(&rest[4..], &mut copies);
                3
            } else if some
                .first()
                .is_some_and(|s| matches!(s.kind, l::StatementKind::Switch(_)))
            {
                site.collect(some, &mut copies);
                if copies.is_empty() {
                    continue;
                }
                0
            } else {
                continue;
            };
            // Require one initialization before this switch. Counting every
            // raw place rules out hidden writes, aliases and escaping uses.
            let initialized = statements[..index]
                .iter()
                .rev()
                .find(|s| !matches!(s.kind, l::StatementKind::StorageDead(_)))
                .is_some_and(|s| match &s.kind {
                    l::StatementKind::Call(call) => local(&call.dest) == Some(owner),
                    l::StatementKind::Assign(dest, _) => local(dest) == Some(owner),
                    _ => false,
                });
            if !initialized
                || local_place_occurrences(&site.raw["body"], owner) != 2 + guards + copies.len()
            {
                return Err(INVALID.into());
            }
            for operand in copies {
                self.payload_copies.insert(ptr::from_ref(operand), owner);
            }
            self.payload_switches.insert(ptr::from_ref(switch));
        }
        Ok(())
    }
}

struct Site<'a> {
    owner: l::Id,
    adt: &'a l::Adt,
    payload: c::Type,
    raw: &'a Value,
    locals: &'a l::Locals,
}

impl Site<'_> {
    fn subject(&self, p: &l::Place) -> bool {
        local(p) == Some(self.owner) && adt(p) == Some(self.adt)
    }
    fn field(&self, p: &l::Place) -> bool {
        matches!(&p.kind,l::PlaceKind::Projection(parent,l::Projection::Field(Some(SOME_TAG),0)) if self.subject(parent))
            && ty(p.ty.get()) == Ok(self.payload)
    }
    fn collect<'a>(&self, statements: &'a [l::Statement], copies: &mut Vec<&'a l::Operand>) {
        for statement in statements {
            let operand = match &statement.kind {
                l::StatementKind::Assign(_, l::Rvalue::Use(o, mode)) if mode == "Yes" => o,
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        self.collect(&branch.statements, copies)
                    }
                    let l::Scrutinee::Value(o) = &switch.data.scrutinee else {
                        continue;
                    };
                    o
                }
                _ => continue,
            };
            if matches!(operand,l::Operand::Copy(p,_) if self.field(p)) {
                copies.push(operand)
            }
        }
    }
    fn reference<'a>(&self, ty_in: &'a l::Type, owner: bool) -> Option<&'a Value> {
        let l::Type::Ref(region, inner, l::Mutability::Shared) = ty_in else {
            return None;
        };
        let matches = if owner {
            matches!(inner.get(),l::Type::Adt(a) if a==self.adt)
        } else {
            ty(inner.get()) == Ok(self.payload)
        };
        (matches && body_region(region, self.raw["bound_body_regions"].as_u64()?)).then_some(region)
    }
    fn guard(
        &self,
        source: &l::Source,
        statements: &[l::Statement],
        captures: &mut Captures<'_>,
    ) -> Option<()> {
        let [live, shared, whole, field, tail @ ..] = statements else {
            return None;
        };
        let l::StatementKind::StorageLive(read) = live.kind else {
            return None;
        };
        let mut loans = BTreeSet::new();
        for (statement, owner, shallow) in [
            (shared, false, false),
            (whole, true, true),
            (field, false, true),
        ] {
            let l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) = &statement.kind else {
                return None;
            };
            let id = local(dest)?;
            let region = self.reference(dest.ty.get(), owner)?;
            let decl = self.locals.locals.get(id)?;
            if id <= self.locals.arg_count
                || id != decl.index
                || self.reference(decl.ty.get(), owner)? != region
                || !matches!(
                    (&borrow.kind, shallow),
                    (l::BorrowKind::Shared, false) | (l::BorrowKind::Shallow, true)
                )
                || (id == read) == shallow
                || !(if owner {
                    self.subject(&borrow.place)
                } else {
                    self.field(&borrow.place)
                })
                || unit_metadata(source, borrow).is_err()
                || local_place_occurrences(&self.raw["body"], id) != if shallow { 2 } else { 3 }
                || !captures.scalar_markers.insert(id)
            {
                return None;
            }
            loans.insert((id, owner));
            captures.statements.insert(ptr::from_ref(statement));
        }
        let mut copied = false;
        for statement in tail {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if loans.iter().any(|(var, _)| var == id) =>
                {
                    return None;
                }
                l::StatementKind::Assign(_, l::Rvalue::Use(op @ l::Operand::Copy(p, _), mode))
                    if matches!(&p.kind,l::PlaceKind::Projection(base,l::Projection::Deref) if local(base)==Some(read)
                        && self.reference(base.ty.get(),false)==self.reference(self.locals.locals[read].ty.get(),false)) =>
                {
                    if copied || mode != "Yes" || ty(p.ty.get()) != Ok(self.payload) {
                        return None;
                    }
                    captures
                        .payload_copies
                        .insert(ptr::from_ref(op), self.owner);
                    copied = true;
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) => {
                    let Some(id) = local(p) else { continue };
                    let Some((_, owner)) = loans.iter().copied().find(|(var, _)| *var == id) else {
                        continue;
                    };
                    if !copied
                        || self.reference(p.ty.get(), owner)?
                            != self.reference(self.locals.locals[id].ty.get(), owner)?
                    {
                        return None;
                    }
                    captures.statements.insert(ptr::from_ref(statement));
                    loans.remove(&(id, owner));
                }
                _ => {}
            }
        }
        (copied && loans.is_empty()).then_some(())
    }
}
