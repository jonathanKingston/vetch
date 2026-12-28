//! Scalar Option predicates consume a fresh, single-use loan. Reading the
//! original value at the call is valid only if no effect can intervene.
use super::{
    Captures, Result, adt, body_region, cleanup_free_call, l, local, local_place_occurrences,
    shared, unit_metadata,
};
use crate::scalar_core::{RecordContext, c};
use serde_json::Value;
use std::ptr;

const INVALID: &str = "invalid standard Option predicate";

impl<'body> Captures<'body> {
    pub(super) fn bind_predicates(
        &mut self,
        body: &'body l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<()> {
        let (Some(source), Some(option)) = (records.pattern_source, records.option_declaration)
        else {
            return Ok(());
        };
        let sites = Sites {
            source,
            option: option.def_id,
            records,
            raw: &raw["Structured"],
            locals: &body.locals,
        };
        sites.walk(&body.body, self)
    }

    pub(crate) fn marker_locals(&self) -> impl Iterator<Item = l::Id> + '_ {
        self.scalar_markers.iter().copied()
    }

    pub(crate) fn predicate(&self, call: &l::CallStatement) -> Option<(bool, &'body l::Place)> {
        let &is_some = self.predicates.get(&ptr::from_ref(call))?;
        Some((is_some, self.field(call, 0)?))
    }
}

struct Sites<'a> {
    source: &'a l::Source,
    option: l::Id,
    records: &'a RecordContext<'a>,
    raw: &'a Value,
    locals: &'a l::Locals,
}

impl Sites<'_> {
    fn walk<'body>(&self, block: &'body l::Block, captures: &mut Captures<'body>) -> Result<()> {
        for (index, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                l::StatementKind::Loop(inner) => self.walk(inner, captures)?,
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        self.walk(branch, captures)?;
                    }
                }
                l::StatementKind::Call(call) => {
                    let l::Function::Regular(target) = &call.call.func;
                    let l::FunctionKind::Fun(id) = target.kind;
                    let Some(is_some) = super::super::sum_methods::predicate(
                        &self.source.translated,
                        id,
                        self.option,
                    )?
                    else {
                        continue;
                    };
                    let (assignment, loan, receiver) = self
                        .receiver(&block.statements[..index], call, target)
                        .ok_or(INVALID)?;
                    if !captures.statements.insert(ptr::from_ref(assignment))
                        || captures.needs_marker(loan)
                        || !captures.scalar_markers.insert(loan)
                        || captures
                            .arguments
                            .insert((ptr::from_ref(call), 0), receiver)
                            .is_some()
                    {
                        return Err(INVALID.into());
                    }
                    captures.predicates.insert(ptr::from_ref(call), is_some);
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn local_type(&self, id: l::Id) -> Option<&l::Type> {
        Some(
            self.locals
                .locals
                .get(id)
                .filter(|x| x.index == id)?
                .ty
                .get(),
        )
    }

    fn receiver<'body>(
        &self,
        before: &'body [l::Statement],
        call: &l::CallStatement,
        target: &l::FunctionRef,
    ) -> Option<(&'body l::Statement, l::Id, &'body l::Place)> {
        let [l::Operand::Move(argument)] = call.call.args.as_slice() else {
            return None;
        };
        let loan = local(argument)?;
        let (region, option) = shared(argument.ty.get())?;
        let bound = self.raw["bound_body_regions"].as_u64()?;
        let [call_region] = target.generics.get("regions")?.as_slice() else {
            return None;
        };
        let mut expected = option.generics.clone();
        expected.insert("regions".into(), vec![call_region.clone()]);
        if loan <= self.locals.arg_count
            || shared(self.local_type(loan)?) != Some((region, option))
            || !body_region(region, bound)
            || !body_region(call_region, bound)
            || target.generics != expected
            || call.call.safety != "Inherit"
            || !matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool))
            || cleanup_free_call(call).is_err()
            || !matches!(
                self.records.general_option(option).ok()??,
                c::OptionPayload::UInt(c::UInt::U32)
                    | c::OptionPayload::I32
                    | c::OptionPayload::Bool
                    | c::OptionPayload::F64
            )
            || local_place_occurrences(&self.raw["body"], loan) != 2
        {
            return None;
        }
        let index = before
            .iter()
            .rposition(|s| !matches!(s.kind, l::StatementKind::StorageDead(_)))?;
        let assignment = &before[index];
        let l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) = &assignment.kind else {
            return None;
        };
        let owner = local(&borrow.place)?;
        if local(dest)? != loan
            || shared(dest.ty.get()) != Some((region, option))
            || !matches!(borrow.kind, l::BorrowKind::Shared)
            || unit_metadata(self.source, borrow).is_err()
            || adt(&borrow.place)? != option
            || !matches!(self.local_type(owner)?, l::Type::Adt(ty) if ty == option)
            || before[index + 1..].iter().any(|s| matches!(s.kind, l::StatementKind::StorageDead(id) if id == loan || id == owner))
        {
            return None;
        }
        Some((assignment, loan, &borrow.place))
    }
}
