//! Return literal text owned by the caller. Aeneas supplies the checked
//! value computation. Charon supplies the literal, move and cleanup evidence
//! erased by functional extraction. No LLBC instructions are emitted here.
use super::*;
use crate::{
    llbc as l,
    scalar_core::{self, RecordContext, owned_text::prefix, promoted_str},
};
use l::StatementKind as S;
use serde_json::json;

const BAD: &str = "expected a bound String literal and optional fresh record";
pub(super) const PREFIX: &[u8] = br#"{"aeneas_owned_literals":"#;

fn declaration<'a>(source: &'a l::Source, ns: &str, name: &str) -> Result<&'a l::Declaration> {
    let mut matching = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && qualified_rust_declaration(ns, source, d.def_id).as_deref() == Some(name)
    });
    let d = matching.next().ok_or(BAD)?;
    if matching.next().is_some()
        || d.src != "Normal"
        || d.item_meta.name.first().and_then(l::PathPart::ident)
            != Some(source.translated.crate_name.as_str())
        || !d.generics.values().all(Vec::is_empty)
        || d.signature["is_unsafe"] != false
        || d.signature["abi"] != "Rust"
        || d.signature["is_variadic"] != false
        || d.signature["inputs"] != json!([])
    {
        return Err(BAD.into());
    }
    Ok(d)
}

fn body(d: &l::Declaration) -> Result<l::StructuredBody> {
    let l::Body::Structured(body) = serde_json::from_value(d.body.clone()).map_err(|_| BAD)? else {
        return Err(BAD.into());
    };
    if body.locals.arg_count != 0
        || !body
            .locals
            .locals
            .iter()
            .enumerate()
            .all(|(i, v)| i == v.index)
        || d.signature["output"] != d.body["Structured"]["locals"]["locals"][0]["ty"]
    {
        return Err(BAD.into());
    }
    Ok(body)
}

fn literal(d: &l::Declaration, maker: &Declaration, records: &RecordContext<'_>) -> Result<()> {
    let body = body(d)?;
    let [ret, tmp] = body.locals.locals.as_slice() else {
        return Err(BAD.into());
    };
    let [start, live, init, invoke, dead, exit] = body.body.statements.as_slice() else {
        return Err(BAD.into());
    };
    let (
        S::StorageLive(0),
        S::StorageLive(1),
        S::Assign(dst, l::Rvalue::Ref(borrow)),
        S::Call(call),
        S::StorageDead(1),
        S::Return,
    ) = (
        &start.kind,
        &live.kind,
        &init.kind,
        &invoke.kind,
        &dead.kind,
        &exit.kind,
    )
    else {
        return Err(BAD.into());
    };
    let [l::Operand::Move(arg)] = call.call.args.as_slice() else {
        return Err(BAD.into());
    };
    let text = &records.owned_text;
    let value = promoted_str::literal(borrow, records)?;
    let shared = |ty: &l::Type| {
        matches!(ty, l::Type::Ref(_, inner, l::Mutability::Shared)
        if text.canonical_str(inner.get()))
    };
    if !text.canonical_str(borrow.place.ty.get())
        || !text.is_string(ret.ty.get())
        || !text.is_string(call.dest.ty.get())
        || !matches!(call.dest.kind, l::PlaceKind::Local(0))
        || !shared(tmp.ty.get())
        || ![arg, dst]
            .iter()
            .all(|p| matches!(p.kind, l::PlaceKind::Local(1)) && shared(p.ty.get()))
        || !text.validate_from_str_call(call, false)?
        || maker.body != json!(["string_from_str", ["str_literal", value.as_bytes()]])
    {
        return Err(BAD.into());
    }
    Ok(())
}

fn wrapper(
    source: &l::Source,
    records: &RecordContext<'_>,
    maker: &Declaration,
    wrap: &Declaration,
    layout: &Record,
) -> Result<()> {
    let (ns, _) = maker.name.split_once('.').ok_or(BAD)?;
    let d = declaration(source, ns, &wrap.name)?;
    let body = body(d)?;
    let l::Type::Adt(product) = body.locals.locals.first().ok_or(BAD)?.ty.get() else {
        return Err(BAD.into());
    };
    let data = &source.translated;
    let nominal = data
        .type_decls
        .get(product.id)
        .and_then(Option::as_ref)
        .ok_or(BAD)?;
    let l::RecordKind::Struct(fields) =
        serde_json::from_value(nominal.kind.clone()).map_err(|_| BAD)?;
    let ([field], [slot]) = (fields.as_slice(), layout.fields.as_slice()) else {
        return Err(BAD.into());
    };
    if nominal.def_id != product.id
        || !nominal.item_meta.is_local
        || nominal.item_meta.is_extern
        || qualified_rust_path(ns, &data.crate_name, &nominal.item_meta.name).as_ref()
            != Some(&layout.name)
        || slot.name != field.name
        || slot.ty.core() != c::Type::String
        || !records.owned_text.is_string(field.ty.get())
        || wrap.body
            != json!([
                "bind",
                "string",
                ["call", maker.name, []],
                ["ret", ["record", 0, [["local", 0]]]]
            ])
    {
        return Err(BAD.into());
    }
    // Requires the exact one-use transfer and both conditional drops,
    // including the inner unwind path and the standard String destructor.
    let plan = prefix::Plan::build(&body, &d.body, records)?;
    prefix::Owners::build(&body, &d.body, records, &plan)?;
    let Some(S::Call(call)) = body.body.statements.get(2).map(|s| &s.kind) else {
        return Err(BAD.into());
    };
    if call.call.safety != "Inherit"
        || scalar_core::direct_call(call, false)? != declaration(source, ns, &maker.name)?.def_id
    {
        return Err(BAD.into());
    }
    Ok(())
}

pub(super) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<crate::compilation::Program> {
    let bytes = input
        .strip_prefix(PREFIX)
        .and_then(|b| b.strip_suffix(b"}"))
        .ok_or(BAD)?;
    let doc = document(bytes)?;
    if !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || roots.is_empty()
        || doc.functions.iter().any(|f| !f.parameters.is_empty())
        || !doc
            .functions
            .iter()
            .map(|f| &f.name)
            .take(roots.len())
            .eq(roots)
    {
        return Err(BAD.into());
    }
    let string = |d: &Declaration| d.result.core() == c::Type::String;
    let (maker, other) = match (doc.functions.as_slice(), doc.records.as_slice()) {
        ([m], []) if string(m) => (m, None),
        ([m, w], [r]) if string(m) && roots.len() == 2 => (m, Some((w, r))),
        ([w, m], [r]) if string(m) => (m, Some((w, r))),
        _ => return Err(BAD.into()),
    };
    let (ns, _) = maker.name.split_once('.').ok_or(BAD)?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let mut records =
        crate::llbc_unit::source_records(&source, c::PointerWidth::Bits64, &[], false)?;
    records.returned_text_fields = true;
    if source
        .translated
        .global_decls
        .iter()
        .enumerate()
        .any(|(i, g)| g.as_ref().is_some_and(|v| v.def_id != i))
    {
        return Err(BAD.into());
    }
    for name in roots {
        if !declaration(&source, ns, name)?.item_meta.attr_info.public {
            return Err(BAD.into());
        }
    }
    literal(declaration(&source, ns, &maker.name)?, maker, &records)?;
    if let Some((w, r)) = other {
        if w.result.core() != c::Type::Record(c::RecordId(0)) || w.name == maker.name {
            return Err(BAD.into());
        }
        wrapper(&source, &records, maker, w, r)?;
    }
    lower_scalar_document(doc, roots, Features::PromotedText)
}
