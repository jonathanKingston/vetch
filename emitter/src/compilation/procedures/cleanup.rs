//! A JS exception can bypass only storage bookkeeping and compiler-proved
//! inert closure drops. Refuse observable cleanup before building the graph.
use super::*;

impl Lower<'_> {
    fn dead(&self, s: &l::Statement) -> bool {
        matches!(s.kind, l::StatementKind::StorageDead(i) if i < self.locals.len())
    }

    pub(super) fn unwind(&mut self, block: &l::Block, array_intrinsic: bool) -> Result<()> {
        use l::StatementKind::*;
        let (end, rest) = block.statements.split_last().ok_or("missing cleanup")?;
        match end.kind {
            UndefinedBehavior if array_intrinsic && rest.is_empty() => return Ok(()),
            UnwindResume => {}
            _ => return Err("unexpected procedure unwind target".into()),
        }
        for s in rest {
            if !self.dead(s) {
                self.inert_drop(&s.kind, true)?;
            }
        }
        Ok(())
    }

    pub(super) fn inert_drop(
        &mut self,
        statement: &l::StatementKind,
        unwinding: bool,
    ) -> Result<()> {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = statement
        else {
            return Err("observable procedure cleanup".into());
        };
        let bad = "expected untracked destruction of a closure";
        let l::Type::Adt(ty) = place.ty.get() else {
            return Err(bad.into());
        };
        self.place(place)?;
        if kind != "Conditional"
            || !matches!(place.kind, l::PlaceKind::Local(_))
            || !self
                .t
                .type_decls
                .get(ty.id)
                .and_then(Option::as_ref)
                .is_some_and(|t| {
                    t.item_meta.is_local
                        && t.item_meta.name.last().is_some_and(l::PathPart::closure)
                })
        {
            return Err(bad.into());
        }
        let method = &fn_ptr["kind"]["Trait"];
        let witness = &method[0]["Untagged"];
        let decl = &witness["trait_decl_ref"];
        let id = flag(&decl["id"])?;
        let tr = self
            .t
            .trait_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(bad)?;
        if tr.def_id != id
            || tr.item_meta.is_local
            || tr.item_meta.is_extern
            || tr.item_meta.lang_item.as_deref() != Some("Destruct")
            || path(&tr.item_meta) != "core::marker::Destruct"
            || method[1] != 0
            || witness["kind"]["BuiltinOrAuto"]["builtin_data"] != "UntrackedDestruct"
            || decl["generics"]["types"][0]["Untagged"]["Adt"]["id"] != ty.id
        {
            return Err(bad.into());
        }
        let cleanup: l::Block = decode(on_unwind)?;
        let (end, rest) = cleanup
            .statements
            .split_last()
            .ok_or("missing closure cleanup")?;
        if !rest.iter().all(|s| self.dead(s))
            || !matches!(
                (&end.kind, unwinding),
                (l::StatementKind::UnwindResume, false)
                    | (l::StatementKind::UnwindTerminate(_), true)
            )
        {
            return Err("unexpected closure cleanup".into());
        }
        Ok(())
    }
}
