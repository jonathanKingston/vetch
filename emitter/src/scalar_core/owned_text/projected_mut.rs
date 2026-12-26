//! A source-only reservation of a direct field of a borrowed parent.
//! The prefix and the consuming callee still require their ordinary checks.
//! This witness never authorizes an external root, a host call, or a store.
#![allow(dead_code)] // The external nested-capture planner consumes this separately.
use super::{Intrinsics, Result, arguments, host_window, l, parameters, tag};
use crate::scalar_core::{local_place_occurrences, promoted_str, wire_drop};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(crate) mod change_click;
pub(crate) mod edits;
pub(crate) mod hash_change;
pub(crate) mod schedule;
pub(crate) mod submit;

const SHAPE: &str =
    "projected mutable call requires its original closed reservation and String preparation";
const ESCAPE: &str = "projected mutable call contains an escaping or reused local";
const CLEANUP: &str = "projected mutable call requires ordered allocation-only String cleanup";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Sites {
    pub(crate) parent: l::Id,
    pub(crate) field: usize,
    pub(crate) capture: usize,
    pub(crate) reserve: usize,
    pub(crate) string_view: usize,
    pub(crate) activate: usize,
    /// Exclusive end of the normal reservation. The ordinary suffix is intact.
    pub(crate) end: usize,
}

pub(crate) fn check(
    source: &l::Source,
    caller: l::Id,
    capture: usize,
    callee: l::Id,
) -> Result<Sites> {
    source.translated.pointer_width()?;
    if source.has_errors
        || source.translated.preset != "Aeneas"
        || source.charon_version != "0.1.343"
    {
        return Err(SHAPE.into());
    }
    let declaration = declared(source, caller)?;
    if declaration.src != "Normal"
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.opacity != "Transparent"
    {
        return Err(SHAPE.into());
    }
    let string = Intrinsics::identify(source)?;
    let raw = &declaration.body["Structured"];
    let bound = raw["bound_body_regions"].as_u64().ok_or(SHAPE)?;
    let slots = raw["locals"]["locals"].as_array().ok_or(SHAPE)?;
    let rows = raw["body"]["statements"].as_array().ok_or(SHAPE)?;
    let prefix_end = capture.checked_sub(3).ok_or(SHAPE)?;
    let end = capture.checked_add(15).ok_or(SHAPE)?;
    let [
        result_live,
        reservation_live,
        capture_live,
        capture_row,
        reserve,
        argument_live,
        view_live,
        string_loan_live,
        string_loan,
        view_call,
        argument,
        loan_dead,
        activate,
        argument_dead,
        reservation_dead,
        result_read,
        view_dead,
        capture_dead,
    ] = rows.get(prefix_end..end).ok_or(SHAPE)?
    else {
        return Err(SHAPE.into());
    };

    let parent = 1;
    let argument_count = raw["locals"]["arg_count"].as_u64().ok_or(SHAPE)? as usize;
    let cleanup_order: Vec<_> = (1..=argument_count).rev().collect();
    if argument_count != 2
        || rows[..prefix_end].iter().any(|row| {
            let kind = &row["kind"];
            local_place_occurrences(kind, parent) != 0
                || !matches!(kind.as_object(),
                    Some(fields) if fields.len() == 1 && fields.keys().all(|key|
                        ["Assign", "Borrowck", "Call", "StorageLive", "StorageDead"]
                            .contains(&key.as_str())))
                || kind["StorageDead"] == parent
                || kind["StorageLive"] == parent
        })
    {
        return Err(ESCAPE.into());
    }
    let parent_ref = local_type(slots, parent)?;
    let parent_type = reference(parent_ref, "Mut", bound)?;
    let (capture_place, child, metadata) = borrow(capture_row, "Mut")?;
    let capture_local = check_local(slots, capture_place)?;
    let event_ref = local_type(slots, 2)?;
    let event_type = reference(event_ref, "Shared", bound)?;
    record(source, event_type)?;
    let formal =
        |index, referent, access| tag(json!({"Ref":[{"Var":{"Free":index}},referent,access]}));
    if declaration.signature
        != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
        "inputs":[formal(0,parent_type,"Mut"),formal(1,event_type,"Shared")],
        "output":declaration.signature["output"]})
        || serde_json::to_value(&declaration.generics).ok() != Some(two_late_bound_regions())
    {
        return Err(SHAPE.into());
    }
    let path = &child["kind"]["Projection"];
    let field = path
        .pointer("/1/Field/1")
        .and_then(Value::as_u64)
        .ok_or(SHAPE)? as usize;
    let child_type = &child["ty"];
    if *path != json!([dereference(parent, parent_ref, parent_type), {"Field":[null,field]}])
        || reference(&capture_place["ty"], "Mut", bound)? != child_type
        || record_field(source, parent_type, field)? != *child_type
    {
        return Err(SHAPE.into());
    }
    record(source, child_type)?;
    let unit = declaration.signature["output"].clone();
    if !unit_type(&unit) || unit != *local_type(slots, 0)? || *metadata != thin(&unit) {
        return Err(SHAPE.into());
    }
    let (reserve_place, reserved, two_phase_metadata) = borrow(reserve, "TwoPhaseMut")?;
    let reservation = check_local(slots, reserve_place)?;
    if *reserved != dereference(capture_local, &capture_place["ty"], child_type)
        || reference(&reserve_place["ty"], "Mut", bound)? != child_type
        || reserve_place["ty"] == capture_place["ty"]
        || *two_phase_metadata != thin(&unit)
    {
        return Err(SHAPE.into());
    }

    let (string_loan_place, owned, metadata) = borrow(string_loan, "Shared")?;
    let string_loan_local = check_local(slots, string_loan_place)?;
    let owner = check_local(slots, owned)?;
    let owner_ty = parse_type(&owned["ty"])?;
    if owner <= argument_count
        || !string.is_string(owner_ty.get())
        || reference(&string_loan_place["ty"], "Shared", bound)? != &owned["ty"]
        || *metadata != thin(&unit)
    {
        return Err(SHAPE.into());
    }
    let view = typed_call(view_call)?;
    declared(source, host_window::target(&view))?;
    let view_place = &view_call["kind"]["Call"]["dest"];
    let view_local = check_local(slots, view_place)?;
    let view_type = reference(&view_place["ty"], "Shared", bound)?;
    if !string.validate_as_str_call(&view, true)?
        || !host_window::call_arguments(&view, 1, bound)
        || view_call["kind"]["Call"]["call"]["args"] != json!([{"Move":string_loan_place}])
    {
        return Err(SHAPE.into());
    }
    let (argument_place, _, _) = borrow(argument, "Shared")?;
    let argument_local = check_local(slots, argument_place)?;
    let l::StatementKind::Assign(_, l::Rvalue::Ref(view_borrow)) = typed_statement(argument)?.kind
    else {
        return Err(SHAPE.into());
    };
    if reference(&argument_place["ty"], "Shared", bound)? != view_type
        || argument["kind"]["Assign"][1]["Ref"]["place"]
            != dereference(view_local, &view_place["ty"], view_type)
        || !matches!(promoted_str::reborrow(&view_borrow)?.kind, l::PlaceKind::Local(local) if local == view_local)
        || argument["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]
            != *view_place
    {
        return Err(SHAPE.into());
    }

    let call = typed_call(activate)?;
    let result_place = &activate["kind"]["Call"]["dest"];
    let result_local = check_local(slots, result_place)?;
    if host_window::target(&call) != callee
        || !host_window::call_arguments(&call, 2, bound)
        || activate["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0]
            == activate["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][1]
        || activate["kind"]["Call"]["call"]["args"]
            != json!([{"Move":reserve_place},{"Move":argument_place}])
        || result_place["ty"] != tag(json!({"Scalar":"Bool"}))
    {
        return Err(SHAPE.into());
    }
    callee_signature(source, callee, child_type, view_type, &result_place["ty"])?;

    let scoped = [
        result_local,
        capture_local,
        reservation,
        string_loan_local,
        view_local,
        argument_local,
        owner,
    ];
    if scoped.iter().copied().collect::<BTreeSet<_>>().len() != scoped.len()
        || scoped.iter().any(|id| *id <= argument_count)
    {
        return Err(ESCAPE.into());
    }
    for (row, operation, local) in [
        (result_live, "StorageLive", result_local),
        (reservation_live, "StorageLive", reservation),
        (capture_live, "StorageLive", capture_local),
        (argument_live, "StorageLive", argument_local),
        (view_live, "StorageLive", view_local),
        (string_loan_live, "StorageLive", string_loan_local),
        (loan_dead, "StorageDead", string_loan_local),
        (argument_dead, "StorageDead", argument_local),
        (reservation_dead, "StorageDead", reservation),
        (view_dead, "StorageDead", view_local),
        (capture_dead, "StorageDead", capture_local),
    ] {
        if row["kind"] != json!({ operation: local }) {
            return Err(SHAPE.into());
        }
    }
    if result_read["kind"] != json!({"Borrowck":{"FakeRead":result_place}}) {
        return Err(SHAPE.into());
    }

    // No source use (including a read hidden under an unwind edge or in a
    // later arm) may escape the exact prefix/window/suffix partition.
    for local in [
        capture_local,
        reservation,
        string_loan_local,
        view_local,
        argument_local,
    ] {
        if rows[..prefix_end]
            .iter()
            .chain(&rows[end..])
            .any(|row| mentions(row, local))
        {
            return Err(ESCAPE.into());
        }
    }
    let prefix = &rows[..prefix_end];
    let mut initializers = prefix
        .iter()
        .enumerate()
        .filter_map(|(index, row)| (row["kind"]["Call"]["dest"] == *owned).then_some(index));
    let initialize = initializers.next().ok_or(ESCAPE)?;
    let live = prefix
        .iter()
        .position(|row| row["kind"] == json!({"StorageLive":owner}))
        .ok_or(ESCAPE)?;
    if initializers.next().is_some()
        || live >= initialize
        || prefix.iter().enumerate().any(|(index, row)| {
            if index == initialize {
                local_place_occurrences(&row["kind"], owner) != 1
            } else {
                index != live
                    && !(index > initialize
                        && row["kind"] == json!({"Borrowck":{"FakeRead":owned}}))
                    && mentions(row, owner)
            }
        })
    {
        return Err(ESCAPE.into());
    }
    if prefix.iter().any(|row| mentions(row, result_local)) {
        return Err(ESCAPE.into());
    }

    let glue = string.standard_destructor(source)?;
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(CLEANUP)?;
    let view_region = check_cleanup(view_call, owned, &cleanup_order, bound, glue, panic)?;
    let activation_region = check_cleanup(activate, owned, &cleanup_order, bound, glue, panic)?;
    if view_region != activation_region {
        return Err(CLEANUP.into());
    }
    Ok(Sites {
        parent,
        field,
        capture,
        reserve: capture + 1,
        string_view: capture + 6,
        activate: capture + 9,
        end,
    })
}

fn typed_statement(row: &Value) -> Result<l::Statement> {
    serde_json::from_value(row.clone()).map_err(|_| SHAPE.into())
}

fn typed_call(row: &Value) -> Result<l::CallStatement> {
    match typed_statement(row)?.kind {
        l::StatementKind::Call(call) => Ok(call),
        _ => Err(SHAPE.into()),
    }
}

fn borrow<'a>(row: &'a Value, expected: &str) -> Result<(&'a Value, &'a Value, &'a Value)> {
    let [destination, value] = row["kind"]["Assign"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(SHAPE)?
    else {
        return Err(SHAPE.into());
    };
    let r = &value["Ref"];
    if r["kind"] != expected
        || !matches!(
            typed_statement(row)?.kind,
            l::StatementKind::Assign(_, l::Rvalue::Ref(_))
        )
    {
        return Err(SHAPE.into());
    }
    Ok((destination, &r["place"], &r["ptr_metadata"]))
}

fn local_type(slots: &[Value], local: l::Id) -> Result<&Value> {
    let mut matches = slots.iter().filter(|slot| slot["index"] == local);
    let slot = matches.next().ok_or(SHAPE)?;
    if matches.next().is_some() || slot["drop_flag_for"] != Value::Null {
        return Err(SHAPE.into());
    }
    Ok(&slot["ty"])
}

fn check_local(slots: &[Value], place: &Value) -> Result<l::Id> {
    let local = place["kind"]["Local"].as_u64().ok_or(SHAPE)? as usize;
    if *place != local_place(local, local_type(slots, local)?) {
        return Err(SHAPE.into());
    }
    Ok(local)
}

fn local_place(local: l::Id, ty: &Value) -> Value {
    json!({"kind":{"Local":local},"ty":ty})
}

fn dereference(local: l::Id, reference: &Value, referent: &Value) -> Value {
    json!({"kind":{"Projection":[local_place(local,reference),"Deref"]},"ty":referent})
}

fn reference<'a>(ty: &'a Value, access: &str, bound: u64) -> Result<&'a Value> {
    let [region, referent, kind] = ty["Untagged"]["Ref"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(SHAPE)?
    else {
        return Err(SHAPE.into());
    };
    if kind != access
        || !crate::scalar_core::wire_views::body_region(region, bound)
        || *ty != tag(json!({"Ref":[region,referent,kind]}))
    {
        return Err(SHAPE.into());
    }
    Ok(referent)
}

fn record<'a>(source: &'a l::Source, ty: &Value) -> Result<&'a l::TypeDeclaration> {
    let id = ty["Untagged"]["Adt"]["id"].as_u64().ok_or(SHAPE)? as usize;
    let mut choices = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id);
    let choice = choices.next().ok_or(SHAPE)?;
    if choices.next().is_some()
        || *ty != super::adt(id, None)
        || choice.src != "Normal"
        || choice.ptr_metadata != "None"
        || !choice.item_meta.is_local
        || choice.item_meta.is_extern
        || choice.item_meta.opacity != "Transparent"
        || choice
            .kind
            .get("Struct")
            .and_then(Value::as_array)
            .is_none()
        || serde_json::to_value(&choice.generics).ok() != Some(parameters(json!([])))
    {
        return Err(SHAPE.into());
    }
    Ok(choice)
}

fn record_field(source: &l::Source, ty: &Value, field: usize) -> Result<Value> {
    let owner = record(source, ty)?;
    let entry = owner.kind["Struct"].get(field).ok_or(SHAPE)?;
    if entry["name"].as_str().is_none() || entry["is_positional"] != false {
        return Err(SHAPE.into());
    }
    Ok(entry["ty"].clone())
}

fn unit_type(unit: &Value) -> bool {
    unit["Untagged"]["Adt"]["id"]
        .as_u64()
        .is_some_and(|id| *unit == super::adt(id as usize, Some("Tuple")))
}

fn thin(unit: &Value) -> Value {
    json!({"Const":tag(json!({"kind":{"Adt":[null,[]]},"ty":unit}))})
}

fn parse_type(ty: &Value) -> Result<l::Untagged<l::Type>> {
    serde_json::from_value(ty.clone()).map_err(|_| SHAPE.into())
}

fn callee_signature(
    source: &l::Source,
    id: l::Id,
    child: &Value,
    view: &Value,
    result: &Value,
) -> Result<()> {
    let choice = declared(source, id)?;
    let formal =
        |index, referent, access| tag(json!({"Ref":[{"Var":{"Free":index}},referent,access]}));
    if choice.src != "Normal"
        || !choice.item_meta.is_local
        || choice.item_meta.is_extern
        || choice.item_meta.opacity != "Transparent"
        || serde_json::to_value(&choice.generics).ok() != Some(two_late_bound_regions())
        || choice.body.get("Structured").is_none()
        || choice.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[formal(0,child,"Mut"),formal(1,view,"Shared")],"output":result})
    {
        return Err(SHAPE.into());
    }
    Ok(())
}

fn two_late_bound_regions() -> Value {
    parameters(json!([0, 1].map(|index| json!({"index":index,"name":null,
        "variance":"Covariant","mutability":"Unknown","late_bound":true}))))
}

fn declared(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    let mut choices = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == id);
    let choice = choices.next().ok_or(SHAPE)?;
    if choices.next().is_some() {
        return Err(SHAPE.into());
    }
    Ok(choice)
}

fn mentions(value: &Value, local: l::Id) -> bool {
    fn storage(value: &Value, local: l::Id) -> bool {
        match value {
            Value::Object(fields) => {
                value
                    .get("StorageLive")
                    .or_else(|| value.get("StorageDead"))
                    == Some(&json!(local))
                    || fields.values().any(|value| storage(value, local))
            }
            Value::Array(items) => items.iter().any(|value| storage(value, local)),
            _ => false,
        }
    }
    local_place_occurrences(value, local) != 0 || storage(value, local)
}

fn check_cleanup(
    row: &Value,
    owner: &Value,
    cleanup_order: &[l::Id],
    bound: u64,
    glue: l::Id,
    panic: l::Id,
) -> Result<Value> {
    let edge = row["kind"]["Call"]["on_unwind"]["statements"]
        .as_array()
        .ok_or(CLEANUP)?;
    let (first, rest) = edge.split_first().ok_or(CLEANUP)?;
    let drop = &first["kind"]["Drop"];
    if drop["place"] != *owner {
        return Err(CLEANUP.into());
    }
    wire_drop::check_pointer(
        &drop["fn_ptr"],
        &drop["kind"],
        "Conditional",
        glue,
        json!([]),
        bound,
    )
    .map_err(|_| CLEANUP)?;
    let kills_then = |statements: &[Value], terminal: Value| {
        statements.len() == cleanup_order.len() + 1
            && statements
                .iter()
                .zip(cleanup_order)
                .all(|(row, id)| row["kind"] == json!({"StorageDead": id}))
            && statements.last().is_some_and(|row| row["kind"] == terminal)
    };
    let nested = drop["on_unwind"]["statements"].as_array().ok_or(CLEANUP)?;
    if !kills_then(rest, json!("UnwindResume"))
        || !kills_then(
            nested,
            json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":arguments(json!([]),json!([]))}]}),
        )
    {
        return Err(CLEANUP.into());
    }
    Ok(drop["fn_ptr"]["generics"]["regions"][0].clone())
}

#[cfg(test)]
mod tests;
