//! Borrowed numeric slices and Vec iteration share the guarded array boundary.
//! Keep source signatures, the pointer metadata borrow, dispatch evidence and
//! every observable operation together before choosing a Core action.
mod folds;
mod origins;
use super::*;
use crate::scalar_core::{byte_slices, ranges::evidence, slice_iterators};
use core_ir::word_vectors::Observation;

const INVALID: &str = "unsupported borrowed numeric slice or vector observation";

fn region(n: usize) -> Value {
    json!({"Body":n})
}
fn shared(ty: &Value, n: usize) -> Value {
    loan(ty, region(n), "Shared")
}
fn input(ty: &Value) -> Value {
    loan(ty, json!({"Var":{"Free":0}}), "Shared")
}
fn slice(ty: &Value) -> Value {
    json!({"Untagged":{"Slice":[ty,null]}})
}
fn project(base: Value, field: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[base,field]},"ty":ty})
}
fn deref(base: Value, ty: &Value) -> Value {
    project(base, json!("Deref"), ty)
}
fn reborrow(destination: Value, owner: Value, ty: &Value) -> Value {
    let metadata = project(owner.clone(), json!("PtrMetadata"), &size());
    json!({"Assign":[destination,{"Ref":{"place":deref(owner,ty),"kind":"Shared","ptr_metadata":{"Read":metadata}}}]})
}
fn cast(to: Value, from: Value) -> Value {
    json!({"Assign":[to,{"UnaryOp":[{"Cast":to["ty"]["Untagged"]},{"Move":from}]}]})
}
fn moved(to: Value, from: Value) -> Value {
    json!({"Assign":[to,{"Use":[{"Move":from},"Yes"]}]})
}
fn checked(op: &str, to: Value, left: Value, right: Value, copy: &Value) -> Value {
    json!({"Assign":[to,{"BinaryOp":[{(op):"Panic"},{"Copy":[left,copy]},{"Copy":[right,copy]}]}]})
}

fn pointer(row: &Value) -> &Value {
    &row["Call"]["call"]["func"]["Regular"]
}

/// Compare the target, result, argument moves and cleanup as one call. The
/// caller authenticates the actual method and substitutions independently.
fn invocation(
    row: &Value,
    destination: Value,
    arguments: Value,
    cleanup: &[usize],
) -> Result<Value> {
    let ptr = pointer(row);
    let unwind = &row["Call"]["on_unwind"];
    let mut expected: Vec<_> = cleanup.iter().copied().map(dead).collect();
    expected.push(if cleanup.is_empty() {
        json!("UndefinedBehavior")
    } else {
        json!("UnwindResume")
    });
    if kinds(unwind)?.into_iter().ne(expected.iter())
        || ptr["kind"]["Fun"].as_u64().is_none()
        || *ptr != json!({"kind":{"Fun":ptr["kind"]["Fun"]},"generics":ptr["generics"]})
    {
        return Err(INVALID.into());
    }
    Ok(
        json!({"Call":{"call":{"func":{"Regular":ptr},"args":arguments,"safety":"Inherit"},"dest":destination,"on_unwind":unwind}}),
    )
}

fn slice_method(
    source: &l::Source,
    row: &Value,
    kind: byte_slices::Intrinsic,
    ty: &Value,
    lifetime: Value,
) -> Result<()> {
    let (path, lang) = match kind {
        byte_slices::Intrinsic::Index => ("core::slice::index::impl::index", None),
        byte_slices::Intrinsic::Length => ("core::slice::impl::len", Some("SliceLen")),
        _ => return Err(INVALID.into()),
    };
    let ptr = pointer(row);
    let (function, _) = evidence::function(&source.translated, ptr, path, lang).ok_or(INVALID)?;
    // The declaration check is generic in T. The original byte path retains
    // its u8-only call gate; here the concrete element comes from the owner.
    if !matches!(byte_slices::identify(source)?.get(&function.def_id), Some(Ok(actual)) if *actual==kind)
        || ptr["generics"]
            != json!({"regions":[lifetime],"types":[ty],"const_generics":[],"trait_refs":[]})
    {
        return Err(INVALID.into());
    }
    Ok(())
}

pub(super) fn slice_element(d: &l::Declaration) -> Option<Element> {
    let owner = &d.signature["inputs"][0]["Untagged"]["Ref"];
    (owner[2] == "Shared").then(|| {
        [Element::U32, Element::I32]
            .into_iter()
            .find(|&kind| owner[1] == slice(&scalar(kind)))
    })?
}

pub(super) fn action(
    intrinsics: &Intrinsics,
    source: &l::Source,
    d: &l::Declaration,
    kind: Element,
    is_slice: bool,
) -> Result<Action> {
    let body = &d.body["Structured"];
    let rows = kinds(&body["body"])?;
    let ty = scalar(kind);
    match (body["locals"]["arg_count"].as_u64(), is_slice, kind) {
        (Some(1), true, _) if rows.len() == 10 => plain_length(source, d, &rows, &ty),
        (Some(1), _, Element::U32) => folds::action(intrinsics, source, d, &rows, is_slice),
        (Some(2), true, _) if d.signature["output"] == ty && rows.len() == 17 => {
            indexed(source, d, &rows, kind)
        }
        (Some(2), true, _) if rows.len() == 20 => length(source, d, &rows, &ty),
        _ => Err(INVALID.into()),
    }
}

fn indexed(
    source: &l::Source,
    d: &l::Declaration,
    rows: &[&Value],
    kind: Element,
) -> Result<Action> {
    let ty = scalar(kind);
    let base = slice(&ty);
    let layout = [
        ty.clone(),
        shared(&base, 1),
        word(),
        size(),
        word(),
        loan(&base, json!("Erased"), "Shared"),
        loan(&ty, json!("Erased"), "Shared"),
    ];
    check_layout(
        d,
        &layout,
        &[true, false, false, false, true, true, true],
        5,
        nominals::signature(&[&input(&base), &word()], &ty),
        true,
    )?;
    let local = |n| slot(n, &layout[n]);
    slice_method(
        source,
        rows[9],
        byte_slices::Intrinsic::Index,
        &ty,
        json!("Erased"),
    )?;
    let args =
        json!([{"Copy":[local(3),readonly_host_leaf::copy_usize(source)?]},{"Move":local(5)}]);
    let expected = [
        live(0),
        live(3),
        live(4),
        copied(local(4), local(2), &readonly_host_leaf::copy_u32(source)?),
        cast(local(3), local(4)),
        dead(4),
        live(5),
        reborrow(local(5), local(1), &base),
        live(6),
        invocation(rows[9], local(6), args, &[])?,
        copied(local(0), deref(local(6), &ty), &witness(source, kind)?),
        dead(3),
        dead(2),
        dead(1),
        dead(6),
        dead(5),
        json!("Return"),
    ];
    if rows.iter().copied().ne(&expected) {
        return Err(INVALID.into());
    }
    Ok(Action::ReadArgument)
}

fn plain_length(
    source: &l::Source,
    d: &l::Declaration,
    rows: &[&Value],
    ty: &Value,
) -> Result<Action> {
    let base = slice(ty);
    let layout = [word(), shared(&base, 1), size(), shared(&base, 2)];
    check_layout(
        d,
        &layout,
        &[true, false, true, true],
        7,
        nominals::signature(&[&input(&base)], &word()),
        true,
    )?;
    let local = |n| slot(n, &layout[n]);
    slice_method(
        source,
        rows[4],
        byte_slices::Intrinsic::Length,
        ty,
        region(6),
    )?;
    let expected = [
        live(0),
        live(2),
        live(3),
        reborrow(local(3), local(1), &base),
        invocation(rows[4], local(2), json!([{"Move":local(3)}]), &[1])?,
        dead(3),
        cast(local(0), local(2)),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if rows.iter().copied().ne(&expected) {
        return Err(INVALID.into());
    }
    Ok(Action::Observe(Observation::Length))
}

fn length(source: &l::Source, d: &l::Declaration, rows: &[&Value], ty: &Value) -> Result<Action> {
    let base = slice(ty);
    let layout = [
        word(),
        shared(&base, 1),
        word(),
        word(),
        size(),
        shared(&base, 2),
        word(),
        word(),
    ];
    check_layout(
        d,
        &layout,
        &[true, false, false, true, true, true, true, true],
        7,
        nominals::signature(&[&input(&base), &word()], &word()),
        true,
    )?;
    let local = |n| slot(n, &layout[n]);
    let copy = readonly_host_leaf::copy_u32(source)?;
    slice_method(
        source,
        rows[6],
        byte_slices::Intrinsic::Length,
        ty,
        region(6),
    )?;
    let expected = [
        live(0),
        live(7),
        live(3),
        live(4),
        live(5),
        reborrow(local(5), local(1), &base),
        invocation(rows[6], local(4), json!([{"Move":local(5)}]), &[7, 2, 1])?,
        dead(5),
        cast(local(3), local(4)),
        dead(4),
        live(6),
        copied(local(6), local(2), &copy),
        checked("Add", local(7), local(3), local(6), &copy),
        moved(local(0), local(7)),
        dead(6),
        dead(3),
        dead(7),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if rows.iter().copied().ne(&expected) {
        return Err(INVALID.into());
    }
    Ok(Action::Observe(Observation::LengthPlusArgument))
}
