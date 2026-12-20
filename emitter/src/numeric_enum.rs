//! Lower fieldless repr(u32) enums to their unsigned discriminants.
use super::*;

impl Module {
    /// `call`, `call_mut` or `call_once` of a closure. Its state is the
    /// closure's captures, which `closure_capture` keeps to JS values.
    pub(super) fn is_closure_method(&self, decl: &Declaration) -> bool {
        let Some(Ok(source)) = decl.src.get("TraitImpl").map(decode::<TraitMethodSource>) else {
            return false;
        };
        let Some(trait_decl) = self.traits.get(&source.trait_ref.id) else {
            return false;
        };
        let Ok(signature): Result<Signature> = decode(&decl.signature) else {
            return false;
        };
        let state = match signature.inputs.first().map(|input| input.get()) {
            Some(Type::Ref(_, state, _)) => state.get(),
            Some(state) => state,
            None => return false,
        };
        matches!(trait_decl.item_meta.name.as_slice(), [root, ops, function, item]
            if root.ident() == Some("core") && ops.ident() == Some("ops")
                && function.ident() == Some("function")
                && matches!(item.ident(), Some("Fn" | "FnMut" | "FnOnce")))
            && matches!(state, Type::Adt(adt) if self.closure_state(adt))
    }

    pub(super) fn is_enum_clone(&self, decl: &Declaration) -> bool {
        let Some(source) = decl.src.get("TraitImpl") else {
            return false;
        };
        let Ok(source): Result<TraitMethodSource> = decode(source) else {
            return false;
        };
        let Some(trait_decl) = self.traits.get(&source.trait_ref.id) else {
            return false;
        };
        let Ok(signature): Result<Signature> = decode(&decl.signature) else {
            return false;
        };
        let ([input], Type::Adt(output)) = (signature.inputs.as_slice(), signature.output.get())
        else {
            return false;
        };
        !source.reuses_default
            && !trait_decl.item_meta.is_local
            && decl.item_meta.name.last().and_then(PathPart::ident) == Some("clone")
            && matches!(trait_decl.item_meta.name.as_slice(), [root, module, item]
                if root.ident() == Some("core") && module.ident() == Some("clone")
                    && item.ident() == Some("Clone"))
            && matches!(input.get(), Type::Ref(_, ty, Mutability::Shared)
                if matches!(ty.get(), Type::Adt(input) if input == output))
            && self.u32_variants(output).is_ok()
    }

    pub(super) fn u32_variants(&self, adt: &Adt) -> Result<BTreeMap<Id, u32>> {
        u32_enum_variants(lookup(&self.records, adt.id, "enum")?, adt)
    }
}

impl FunctionEmitter<'_> {
    pub(super) fn enum_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let labels = enum_labels(switch, adt.id, self.module.u32_variants(adt)?)?;
        self.switch_arms(
            &self.place(place, false)?,
            labels.into_iter().zip(&switch.branches),
            depth,
            lines,
        )
    }

    // When the first switch only checks a raw tag and constructs the same
    // numeric value, the adjacent dispatch can use that tag directly.
    pub(super) fn fuse_enum_switch(
        &mut self,
        decode: &Switch,
        rest: &[Statement],
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<Option<usize>> {
        let Scrutinee::Value(code) = &decode.data.scrutinee else {
            return Ok(None);
        };
        let Some((index, dispatch)) = rest
            .iter()
            .enumerate()
            .find(|(_, stmt)| !ignored(&stmt.kind))
        else {
            return Ok(None);
        };
        let StatementKind::Switch(dispatch) = &dispatch.kind else {
            return Ok(None);
        };
        let Scrutinee::Discriminant(place) = &dispatch.data.scrutinee else {
            return Ok(None);
        };
        let (PlaceKind::Local(local), Type::Adt(adt)) = (&place.kind, place.ty.get()) else {
            return Ok(None);
        };
        let Some(fallback) = decode.data.fallback else {
            return Ok(None);
        };
        let Some(default) = decode.branches.get(fallback) else {
            return Ok(None);
        };
        let Ok(variants) = self.module.u32_variants(adt) else {
            return Ok(None);
        };
        if !code.ty().unsigned("U32")
            || decode.data.branches.len() != variants.len()
            || decode.branches.len() != variants.len() + 1
            || self.uses.get(local) != Some(&(variants.len() + 1))
            || !matches!(
                default
                    .statements
                    .iter()
                    .rev()
                    .find(|stmt| !ignored(&stmt.kind)),
                Some(Statement {
                    kind: StatementKind::Return
                })
            )
            || !identity_enum_decode(decode, fallback, *local, adt, &variants)
        {
            return Ok(None);
        }

        let labels = enum_labels(dispatch, adt.id, variants)?;
        let arms = labels
            .into_iter()
            .zip(&dispatch.branches)
            .chain([(vec!["default:".into()], default)]);
        self.switch_arms(&self.operand(code)?, arms, depth, lines)?;
        self.discarded.insert(*local);
        Ok(Some(index + 1))
    }
}

fn identity_enum_decode(
    decode: &Switch,
    fallback: usize,
    local: Id,
    adt: &Adt,
    variants: &BTreeMap<Id, u32>,
) -> bool {
    let mut seen = BTreeSet::new();
    decode.data.branches.iter().all(|(label, index)| {
        let Some(arm) = decode.branches.get(*index) else {
            return false;
        };
        let label = label.get();
        let ConstantKind::Integer(IntegerConstant::Unsigned(width, value)) = &label.kind else {
            return false;
        };
        let mut statements = arm.statements.iter().filter(|stmt| !ignored(&stmt.kind));
        let Some(StatementKind::Assign(
            dest,
            Rvalue::Aggregate(Aggregate::Adt(constructor, Some(variant), None), fields),
        )) = statements.next().map(|stmt| &stmt.kind)
        else {
            return false;
        };
        let Some(tag) = variants.get(variant).copied() else {
            return false;
        };
        *index != fallback
            && matches!(dest.kind, PlaceKind::Local(id) if id == local)
            && matches!(dest.ty.get(), Type::Adt(target) if target.id == adt.id)
            && constructor.id == adt.id
            && constructor.builtin.is_none()
            && constructor.generics.values().all(Vec::is_empty)
            && fields.is_empty()
            && statements.next().is_none()
            && label.ty.get().unsigned("U32")
            && width == "U32"
            && value.parse::<u32>() == Ok(tag)
            && seen.insert(tag)
    })
}

pub(super) fn enum_labels(
    switch: &Switch,
    enum_id: Id,
    mut variants: BTreeMap<Id, u32>,
) -> Result<Vec<Vec<String>>> {
    if switch.data.fallback.is_some() {
        return Err("expected an exhaustive repr(u32) enum match".into());
    }
    let mut labels = vec![Vec::new(); switch.branches.len()];
    for (label, branch) in &switch.data.branches {
        let label = label.get();
        let ConstantKind::Discriminant(kind, variant) = &label.kind else {
            return Err("expected an enum variant label".into());
        };
        if kind.id != enum_id || !label.ty.get().unsigned("U32") {
            return Err("invalid enum variant label".into());
        }
        let tag = variants
            .remove(variant)
            .ok_or("unknown or repeated enum variant")?;
        labels
            .get_mut(*branch)
            .ok_or("missing enum arm")?
            .push(format!("case {tag}:"));
    }
    if !variants.is_empty() || labels.iter().any(Vec::is_empty) {
        return Err("expected an exhaustive repr(u32) enum match".into());
    }
    Ok(labels)
}
