//! Only generated release of owned text and its standard carriers is
//! allocation-only. In particular, never discard user unwind code.
use super::{Frame, Result, Ty, l};
use crate::scalar_core::wire_drop;
use serde_json::json;

impl Frame<'_, '_> {
    pub(super) fn cleanup(&self, block: &l::Block) -> Result<()> {
        let invalid = "expected a drop-only DOM cleanup";
        let (end, rest) = block.statements.split_last().ok_or(invalid)?;
        if !matches!(end.kind, l::StatementKind::UnwindResume) {
            return Err(invalid.into());
        }
        for s in rest {
            match &s.kind {
                l::StatementKind::StorageDead(id) if self.ty(*id)? != &Ty::Pointer => {}
                l::StatementKind::Drop { .. } => self.release(s, true)?,
                _ => return Err(invalid.into()),
            }
        }
        Ok(())
    }

    pub(super) fn release(&self, s: &l::Statement, unwinding: bool) -> Result<()> {
        let invalid = "unsupported DOM destructor";
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &s.kind
        else {
            return Err(invalid.into());
        };
        let l::PlaceKind::Local(id) = place.kind else {
            return Err(invalid.into());
        };
        let l::Type::Adt(adt) = place.ty.get() else {
            return Err(invalid.into());
        };
        let ty = self.ty(id)?;
        if &self.cx.ty(place.ty.get())? != ty {
            return Err(invalid.into());
        }
        let types = adt.generics.get("types").ok_or(invalid)?;
        let c = &*self.cx;
        match ty {
            Ty::Option(t) if **t == Ty::Text => c
                .records
                .option_drops
                .check_drop(fn_ptr, kind, adt, self.bound)?,
            Ty::Result(ok, err) if matches!(**err, Ty::Record(_)) => {
                // The standard Result destructor itself delegates to payloads.
                // Require witnesses for both arms, even when one was not taken.
                let [yes, no] = types.as_slice() else {
                    return Err(invalid.into());
                };
                let error: l::Untagged<l::Type> = super::parse(no)?;
                let l::Type::Adt(error) = error.get() else {
                    return Err(invalid.into());
                };
                wire_drop::Releases::returned_text_field(c.source, &c.records, error)?;
                match ok.as_ref() {
                    Ty::Unit | Ty::Word => {}
                    Ty::Text => {
                        c.records.owned_text.standard_destructor(c.source)?;
                    }
                    Ty::Option(t) if matches!(**t, Ty::Record(_)) => {
                        let option: l::Untagged<l::Type> = super::parse(yes)?;
                        let l::Type::Adt(option) = option.get() else {
                            return Err(invalid.into());
                        };
                        let inner: l::Untagged<l::Type> =
                            super::parse(&option.generics["types"][0])?;
                        let l::Type::Adt(element) = inner.get() else {
                            return Err(invalid.into());
                        };
                        wire_drop::Releases::require_trivial_element(
                            c.source, &c.records, element,
                        )?;
                    }
                    _ => return Err(invalid.into()),
                }
                let glue = c.records.option_drops.result_destructor()?;
                wire_drop::check_pointer(
                    fn_ptr,
                    kind,
                    "Conditional",
                    glue,
                    json!(types),
                    self.bound,
                )?;
            }
            Ty::Text => {
                let glue = c.records.owned_text.standard_destructor(c.source)?;
                wire_drop::check_pointer(fn_ptr, kind, "Conditional", glue, json!([]), self.bound)?;
            }
            Ty::Record(_)
                if c.records
                    .wire_releases
                    .accepts(adt, fn_ptr, kind, self.bound)? => {}
            _ => return Err(format!("{invalid} for {ty:?}")),
        }
        let cleanup = on_unwind;
        let on_unwind: l::Block = super::parse(cleanup)?;
        if unwinding {
            let (end, rest) = on_unwind.statements.split_last().ok_or(invalid)?;
            if !matches!(end.kind, l::StatementKind::UnwindTerminate(_)) {
                return Err(invalid.into());
            }
            for statement in rest {
                if !matches!(statement.kind, l::StatementKind::StorageDead(id)
                    if id < self.locals.len() && self.locals[id] != Ty::Pointer)
                {
                    return Err(invalid.into());
                }
            }
            let id = l::generated_destruct::panic_in_cleanup(c.source)?.ok_or(invalid)?;
            if cleanup["statements"][rest.len()]["kind"]
                != json!({"UnwindTerminate":["InCleanup",{"id":id,
                 "generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]})
            {
                return Err(invalid.into());
            }
            return Ok(());
        }
        self.cleanup(&on_unwind)
    }
}
