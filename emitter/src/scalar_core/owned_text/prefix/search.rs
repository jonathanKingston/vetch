//! Boolean &str patterns share the same Pattern and StrSearcher evidence
//! as strip_prefix/strip_suffix. No borrowed suffix or owner escapes here.
use super::{CALL, DECL, Method, Result, adt, l, method_target, wire_views};
use crate::scalar_core::{
    RecordContext, cleanup_free_call, dispatch_prefix::nominals,
    owned_text::projected_mut::schedule::shared_str_copy, promoted_str, readonly_host_leaf,
};
use core_ir::TextSearch;

pub(crate) fn classify(d: &l::Declaration) -> Option<TextSearch> {
    let [krate, module, _, method] = d.item_meta.name.as_slice() else {
        return None;
    };
    if d.item_meta.is_local || krate.ident()? != "core" || module.ident()? != "str" {
        return None;
    }
    Some(match method.ident()? {
        "contains" => TextSearch::Contains,
        "starts_with" => TextSearch::StartsWith,
        "ends_with" => TextSearch::EndsWith,
        _ => return None,
    })
}

pub(crate) fn candidate(
    records: &RecordContext<'_>,
    call: &l::CallStatement,
) -> Option<TextSearch> {
    let l::Function::Regular(target) = &call.call.func;
    let l::FunctionKind::Fun(id) = target.kind;
    let decl = records
        .pattern_source?
        .translated
        .fun_decls
        .get(id)?
        .as_ref()?;
    classify(decl)
}

/// The typed operand decoder omits Copy provenance. Authenticate it against
/// the original LLBC before a pattern argument can become a Core operand.
pub(crate) fn check_copies(source: &l::Source, d: &l::Declaration) -> Result<()> {
    let limit = d.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or(CALL)?;
    let mut copy_u32 = None;
    readonly_host_leaf::check_copies(&d.body, |place, witness| {
        let ty: l::Untagged<l::Type> =
            serde_json::from_value(place["ty"].clone()).map_err(|_| CALL)?;
        if let l::Type::Ref(region, t, l::Mutability::Shared) = ty.get()
            && let l::Type::Adt(view) = t.get()
            && promoted_str::is_str(t.get())
            && (!wire_views::body_region(region, limit)
                || !shared_str_copy(source, witness, &adt(view.id, Some("Str")), limit))
        {
            return Err("invalid str pattern Copy witness".into());
        }
        if ty.get().unsigned("U32") {
            if copy_u32.is_none() {
                copy_u32 = Some(readonly_host_leaf::copy_u32(source)?);
            }
            if copy_u32.as_ref() != Some(witness) {
                return Err("invalid u32 Copy in str pattern control flow".into());
            }
        }
        Ok(())
    })
}

pub(crate) fn checked(
    records: &RecordContext<'_>,
    call: &l::CallStatement,
    limit: u64,
) -> Result<Option<Method>> {
    let Some(kind) = candidate(records, call) else {
        return Ok(None);
    };
    let source = records.pattern_source.ok_or(DECL)?;
    let l::Function::Regular(target) = &call.call.func;

    let [l::Operand::Move(receiver), l::Operand::Move(pattern)] = call.call.args.as_slice() else {
        return Err(CALL.into());
    };
    if call.call.safety != "Inherit"
        || !matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || !matches!(call.dest.kind, l::PlaceKind::Local(_))
    {
        return Err(CALL.into());
    }
    for p in [receiver, pattern] {
        if !matches!(p.kind, l::PlaceKind::Local(_))
            || !matches!(p.ty.get(),
            l::Type::Ref(region,t,l::Mutability::Shared)
            if wire_views::body_region(region,limit) && records.owned_text.canonical_str(t.get()))
        {
            return Err(CALL.into());
        }
    }
    let l::Type::Ref(_, inner, _) = receiver.ty.get() else {
        return Err(CALL.into());
    };
    let l::Type::Adt(view) = inner.get() else {
        return Err(CALL.into());
    };
    cleanup_free_call(call)?;
    let method = Method::Search(kind);
    if self::target(source, target, view.id, limit)? != kind {
        return Err(DECL.into());
    }
    Ok(Some(method))
}

/// The caller checks both moved views, the Boolean result and every
/// normal/unwind edge. The same Pattern evidence applies in FnOnce bodies.
pub(crate) fn target(
    source: &l::Source,
    target: &l::FunctionRef,
    view: usize,
    limit: u64,
) -> Result<TextSearch> {
    let l::FunctionKind::Fun(id) = target.kind;
    let d = nominals::function(source, id)?;
    let kind = classify(d).ok_or(DECL)?;
    if !d.item_meta.attr_info.public
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|f| classify(f) == Some(kind))
            .count()
            != 1
    {
        return Err(DECL.into());
    }

    method_target(source, d, Method::Search(kind), view, None, None, ())?
        .check_args(target, limit)?;
    Ok(kind)
}
