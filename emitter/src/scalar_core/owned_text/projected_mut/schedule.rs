//! The effect order of a checked external product append followed by a checked
//! increment. This witnesses the typed source operands, not JS normalization or
//! aliasing. The consuming frontend still checks storage and unwind edges.
use super::super::view::method::Method;
use super::*;
use crate::scalar_core::{readonly_host_leaf, vectors, wire_views};

mod cleanup;

const SCHEDULE: &str = "external append/increment source schedule mismatch";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Schedule {
    pub(crate) scalar_field: usize,
    pub(crate) vector_field: usize,
    /// Exact raw statement IDs. Each is also fixed to its verified branch/position.
    pub(crate) trim: u64,
    pub(crate) empty: u64,
    pub(crate) guard_read: u64,
    pub(crate) guard_equals_max: u64,
    pub(crate) element_read: u64,
    pub(crate) capture_vector: u64,
    pub(crate) own_text: u64,
    pub(crate) construct: u64,
    pub(crate) append: u64,
    pub(crate) increment: u64,
    pub(crate) write: u64,
}

pub(crate) fn check_body(source: &l::Source, callee: l::Id) -> Result<Schedule> {
    source.translated.pointer_width()?;
    if source.has_errors
        || source.translated.preset != "Aeneas"
        || source.charon_version != "0.1.343"
    {
        return Err(SCHEDULE.into());
    }
    let declaration = declared(source, callee)?;
    let body = &declaration.body["Structured"];
    let slots = body["locals"]["locals"].as_array().ok_or(SCHEDULE)?;
    let bound = body["bound_body_regions"].as_u64().ok_or(SCHEDULE)?;
    let bool_ty = tag(json!({"Scalar":"Bool"}));
    let u32_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
    let model_ref = local_type(slots, 1)?;
    let model = reference(model_ref, "Mut", bound)?;
    let input_ref = local_type(slots, 2)?;
    let str_ty = reference(input_ref, "Shared", bound)?;
    let string = Intrinsics::identify(source)?;
    let copy_u32 = readonly_host_leaf::copy_u32(source)?;
    callee_signature(source, callee, model, str_ty, &bool_ty)?;
    if body["locals"]["arg_count"] != 2
        || local_type(slots, 0)? != &bool_ty
        || !string.canonical_str(parse_type(str_ty)?.get())
    {
        return Err(SCHEDULE.into());
    }
    let model_place = dereference(1, model_ref, model);
    let input = local_place(2, input_ref);
    let result = local_place(0, &bool_ty);

    let prefix = effects(&body["body"], slots)?;
    let [
        trim_loan,
        trim,
        empty_loan,
        empty,
        short_circuit,
        no,
        root_exit,
    ] = prefix.as_slice()
    else {
        return Err(SCHEDULE.into());
    };
    let trim_loan = view_borrow(trim_loan, &input, str_ty, slots, bound)?;
    let title = string_method(trim, &trim_loan, Method::Trim, &string, bound, slots)?;
    if reference(&title["ty"], "Shared", bound)? != str_ty {
        return Err(SCHEDULE.into());
    }
    let empty_loan = view_borrow(empty_loan, title, str_ty, slots, bound)?;
    let is_empty = string_method(empty, &empty_loan, Method::IsEmpty, &string, bound, slots)?;
    if is_empty["ty"] != bool_ty || root_exit["kind"] != "Return" {
        return Err(SCHEDULE.into());
    }
    check_assignment(
        no,
        &result,
        &json!({"Use":[literal(&bool_ty,json!({"Bool":false})),"Yes"]}),
    )?;
    let (empty_arm, not_empty) = arms(short_circuit, is_empty)?;
    let next = effects(not_empty, slots)?;
    let [guard_read, equals_max, guard] = next.as_slice() else {
        return Err(SCHEDULE.into());
    };
    if !effects(empty_arm, slots)?.is_empty() {
        return Err(SCHEDULE.into());
    }
    let (read_dest, read_value) = assignment(guard_read)?;
    let scalar_place = &read_value["Use"][0]["Copy"][0];
    let scalar_field = projection(scalar_place, &model_place)?;
    if scalar_place["ty"] != u32_ty
        || read_dest["ty"] != u32_ty
        || record_field(source, model, scalar_field)? != u32_ty
        || *read_value != json!({"Use":[copy(scalar_place,&copy_u32),"Yes"]})
    {
        return Err(SCHEDULE.into());
    }
    check_local(slots, read_dest)?;
    let (at_max, _) = assignment(equals_max)?;
    check_local(slots, at_max)?;
    if at_max["ty"] != bool_ty {
        return Err(SCHEDULE.into());
    }
    check_assignment(
        equals_max,
        at_max,
        &json!({"BinaryOp":["Eq", moved(read_dest), literal(&u32_ty,json!({"Integer":{"Unsigned":["U32","4294967295"]}}))]}),
    )?;

    let (full, append_arm) = arms(guard, at_max)?;
    let mutation = effects(append_arm, slots)?;
    let [
        element_read,
        capture,
        id_copy,
        view_copy,
        own_text,
        construct,
        release,
        append,
        increment,
        write,
        yes,
        exit,
    ] = mutation.as_slice()
    else {
        return Err(SCHEDULE.into());
    };
    if !effects(full, slots)?.is_empty() || exit["kind"] != "Return" {
        return Err(SCHEDULE.into());
    }
    let (element_id, _) = assignment(element_read)?;
    let (task_id, _) = assignment(id_copy)?;
    for value in [element_id, task_id] {
        check_local(slots, value)?;
        if value["ty"] != u32_ty {
            return Err(SCHEDULE.into());
        }
    }
    check_assignment(
        element_read,
        element_id,
        &json!({"Use":[copy(scalar_place,&copy_u32),"Yes"]}),
    )?;
    check_assignment(
        id_copy,
        task_id,
        &json!({"Use":[copy(element_id,&copy_u32),"Yes"]}),
    )?;

    let (vector_loan, vector_place, metadata) = borrow(capture, "TwoPhaseMut")?;
    let vector_field = projection(vector_place, &model_place)?;
    let vector_ty = reference(&vector_loan["ty"], "Mut", bound)?;
    if vector_field == scalar_field
        || *vector_ty != record_field(source, model, vector_field)?
        || *vector_ty != vector_place["ty"]
    {
        return Err(SCHEDULE.into());
    }
    check_local(slots, vector_loan)?;

    let (view_dest, view_value) = assignment(view_copy)?;
    check_local(slots, view_dest)?;
    if reference(&view_dest["ty"], "Shared", bound)? != str_ty
        || view_value["Use"][0]["Copy"][0] != *title
        || view_value["Use"][1] != "Yes"
        || !shared_str_copy(source, &view_value["Use"][0]["Copy"][1], str_ty, bound)
    {
        return Err(SCHEDULE.into());
    }
    let make_title = typed_call(own_text)?;
    declared(source, host_window::target(&make_title))?;
    let title_value = call_destination(own_text, slots, &[view_dest])?;
    if !host_window::call_arguments(&make_title, 1, bound)
        || !string.validate_from_str_call(&make_title, true)?
        || !string.is_string(parse_type(&title_value["ty"])?.get())
    {
        return Err(SCHEDULE.into());
    }

    let (item, _) = assignment(construct)?;
    check_local(slots, item)?;
    let item_record = record(source, &item["ty"])?;
    let item_fields = item_record.kind["Struct"].as_array().ok_or(SCHEDULE)?;
    if item_fields.len() != 3
        || record_field(source, &item["ty"], 0)? != u32_ty
        || record_field(source, &item["ty"], 1)? != bool_ty
        || record_field(source, &item["ty"], 2)? != title_value["ty"]
    {
        return Err(SCHEDULE.into());
    }
    check_assignment(
        construct,
        item,
        &json!({
            "Aggregate":[{"Adt":[item["ty"]["Untagged"]["Adt"],null,null]},
            [moved(task_id),literal(&bool_ty,json!({"Bool":false})),moved(title_value)]]
        }),
    )?;
    let drop = &release["kind"]["Drop"];
    if drop["place"] != *title_value {
        return Err(SCHEDULE.into());
    }
    wire_drop::check_pointer(
        &drop["fn_ptr"],
        &drop["kind"],
        "Conditional",
        string.standard_destructor(source)?,
        json!([]),
        bound,
    )?;

    let push = typed_call(append)?;
    let push_decl = declared(source, host_window::target(&push))?;
    let pushed_to = call_destination(append, slots, &[vector_loan, item])?;
    let unit = &pushed_to["ty"];
    let push_region = &append["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0];
    if !unit_type(unit)
        || push_decl.signature["output"] != *unit
        || *metadata != thin(unit)
        || !wire_views::body_region(push_region, bound)
        || !vectors::Intrinsics::identify(source)?.validate_push_call(&push)?
    {
        return Err(SCHEDULE.into());
    }

    let (sum, _) = assignment(increment)?;
    check_local(slots, sum)?;
    if sum["ty"] != u32_ty {
        return Err(SCHEDULE.into());
    }
    check_assignment(
        increment,
        sum,
        &json!({"BinaryOp":[{"Add":"Panic"},
        copy(scalar_place,&copy_u32),literal(&u32_ty,json!({"Integer":{"Unsigned":["U32","1"]}}))]}),
    )?;
    check_assignment(write, scalar_place, &json!({"Use":[moved(sum),"Yes"]}))?;
    check_assignment(
        yes,
        &result,
        &json!({"Use":[literal(&bool_ty,json!({"Bool":true})),"Yes"]}),
    )?;

    let temps = [
        &trim_loan,
        title,
        &empty_loan,
        is_empty,
        read_dest,
        at_max,
        element_id,
        task_id,
        vector_loan,
        view_dest,
        title_value,
        item,
        pushed_to,
        sum,
    ];
    let mut distinct = BTreeSet::new();
    if temps
        .iter()
        .any(|place| !check_local(slots, place).is_ok_and(|id| id > 2 && distinct.insert(id)))
    {
        return Err(SCHEDULE.into());
    }
    let mut ids = BTreeSet::new();
    let mut occurrences = std::collections::BTreeMap::new();
    count_statement_ids(&body["body"], &mut occurrences);
    let mut selected = |row: &Value| {
        row["id"]
            .as_u64()
            .filter(|id| ids.insert(*id) && occurrences.get(id) == Some(&1))
            .ok_or(SCHEDULE)
    };
    cleanup::check(
        source,
        cleanup::Normal {
            root: &body["body"],
            empty: empty_arm,
            nonempty: not_empty,
            full,
            mutation: append_arm,
            locals: [
                check_local(slots, sum)?,
                check_local(slots, item)?,
                check_local(slots, title_value)?,
                check_local(slots, vector_loan)?,
                check_local(slots, pushed_to)?,
            ],
            root_rows: [trim, empty, own_text, short_circuit, no, root_exit],
            mutation_rows: [
                capture, construct, release, append, increment, write, yes, exit,
            ],
            task: item,
            bound,
        },
    )?;
    Ok(Schedule {
        scalar_field,
        vector_field,
        trim: selected(trim)?,
        empty: selected(empty)?,
        guard_read: selected(guard_read)?,
        guard_equals_max: selected(equals_max)?,
        element_read: selected(element_read)?,
        capture_vector: selected(capture)?,
        own_text: selected(own_text)?,
        construct: selected(construct)?,
        append: selected(append)?,
        increment: selected(increment)?,
        write: selected(write)?,
    })
}

pub(super) fn count_statement_ids(
    value: &Value,
    counts: &mut std::collections::BTreeMap<u64, usize>,
) {
    match value {
        Value::Object(fields) => {
            if fields.contains_key("kind")
                && fields.contains_key("span")
                && let Some(id) = value["id"].as_u64()
            {
                *counts.entry(id).or_default() += 1;
            }
            fields
                .values()
                .for_each(|item| count_statement_ids(item, counts));
        }
        Value::Array(items) => items
            .iter()
            .for_each(|item| count_statement_ids(item, counts)),
        _ => {}
    }
}

fn effects<'a>(block: &'a Value, slots: &[Value]) -> Result<Vec<&'a Value>> {
    block["statements"]
        .as_array()
        .ok_or(SCHEDULE)?
        .iter()
        .filter_map(|row| {
            let kind = &row["kind"];
            if let Some(storage) = kind.get("StorageLive").or_else(|| kind.get("StorageDead")) {
                return storage
                    .as_u64()
                    .filter(|local| local_type(slots, *local as usize).is_ok())
                    .is_none()
                    .then_some(Err(SCHEDULE.into()));
            }
            if let Some(borrowck) = kind.get("Borrowck") {
                return check_local(slots, &borrowck["FakeRead"]).err().map(Err);
            }
            Some(Ok(row))
        })
        .collect()
}

fn projection(place: &Value, base: &Value) -> Result<usize> {
    let field = place
        .pointer("/kind/Projection/1/Field/1")
        .and_then(Value::as_u64)
        .ok_or(SCHEDULE)?;
    if place["kind"] != json!({"Projection":[base,{"Field":[null,field]}]}) {
        return Err(SCHEDULE.into());
    }
    Ok(field as usize)
}

fn assignment(row: &Value) -> Result<(&Value, &Value)> {
    let Some([place, value]) = row["kind"]["Assign"].as_array().map(Vec::as_slice) else {
        return Err(SCHEDULE.into());
    };
    Ok((place, value))
}

fn check_assignment(row: &Value, destination: &Value, value: &Value) -> Result<()> {
    if assignment(row)? != (destination, value) {
        return Err(SCHEDULE.into());
    }
    Ok(())
}

fn moved(place: &Value) -> Value {
    json!({"Move":place})
}

fn copy(place: &Value, witness: &Value) -> Value {
    json!({"Copy":[place,witness]})
}

fn literal(ty: &Value, kind: Value) -> Value {
    json!({"Const":tag(json!({"kind":kind,"ty":ty}))})
}

fn view_borrow(
    row: &Value,
    origin: &Value,
    str_ty: &Value,
    slots: &[Value],
    bound: u64,
) -> Result<Value> {
    let (dest, place, metadata) = borrow(row, "Shared")?;
    let local = check_local(slots, origin)?;
    check_local(slots, dest)?;
    let usize_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}}));
    if reference(&dest["ty"], "Shared", bound)? != str_ty
        || *place != dereference(local, &origin["ty"], str_ty)
        || *metadata != json!({"Read":{"kind":{"Projection":[origin,"PtrMetadata"]},"ty":usize_ty}})
    {
        return Err(SCHEDULE.into());
    }
    Ok(dest.clone())
}

fn call_destination<'a>(
    row: &'a Value,
    slots: &[Value],
    arguments: &[&Value],
) -> Result<&'a Value> {
    let call = &row["kind"]["Call"];
    let dest = &call["dest"];
    check_local(slots, dest)?;
    if call["call"]["args"] != Value::Array(arguments.iter().map(|place| moved(place)).collect()) {
        return Err(SCHEDULE.into());
    }
    Ok(dest)
}

fn string_method<'a>(
    row: &'a Value,
    loan: &Value,
    method: Method,
    string: &Intrinsics,
    bound: u64,
    slots: &[Value],
) -> Result<&'a Value> {
    let call = typed_call(row)?;
    if !host_window::call_arguments(&call, 1, bound)
        || string.validate_str_method(&call, true)? != Some(method)
    {
        return Err(SCHEDULE.into());
    }
    call_destination(row, slots, &[loan])
}

fn arms<'a>(row: &'a Value, condition: &Value) -> Result<(&'a Value, &'a Value)> {
    let switch = &row["kind"]["Switch"];
    let bool_false = tag(json!({"kind":{"Bool":false},"ty":condition["ty"]}));
    let Some([yes, no]) = switch["branches"].as_array().map(Vec::as_slice) else {
        return Err(SCHEDULE.into());
    };
    if switch["data"]
        != json!({"scrutinee":{"Value":moved(condition)},"branches":[[bool_false,1]],"fallback":0})
    {
        return Err(SCHEDULE.into());
    }
    Ok((yes, no))
}

pub(crate) fn shared_str_copy(
    source: &l::Source,
    witness: &Value,
    str_ty: &Value,
    bound: u64,
) -> bool {
    let implementation = &witness["Untagged"]["kind"]["TraitImpl"];
    let trait_ref = &witness["Untagged"]["trait_decl_ref"];
    let Some(inferred) = trait_ref.pointer("/generics/types/0/Untagged/Ref/0") else {
        return false;
    };
    let region = &implementation["generics"]["regions"][0];
    let implementation_id = &implementation["id"];
    let trait_id = &trait_ref["id"];
    let inferred_type = tag(json!({"Ref":[inferred,str_ty,"Shared"]}));
    wire_views::body_region(inferred,bound) && wire_views::body_region(region,bound)
        && source.translated.trait_decls.iter().flatten().any(|decl|
            *trait_id == decl.def_id && decl.item_meta.lang_item.as_deref() == Some("Copy")
            && !decl.item_meta.is_extern && !decl.item_meta.is_local)
        && source.translated.trait_impls.iter().flatten().filter(|entry| {
            entry["def_id"].is_number() && entry["def_id"] == *implementation_id
                && entry["item_meta"]["is_local"] == false && entry["src"] == "Normal"
                && entry["impl_trait"] == json!({"id":trait_id,"generics":arguments(json!([]),
                    json!([tag(json!({"Ref":[{"Var":{"Free":0}},tag(json!({"TypeVar":{"Free":0}})),"Shared"]}))]))})
                && entry["is_unsafe"] == false && entry["is_negative"] == false
                && entry["methods"] == json!([])
        }).count() == 1
        && *witness == tag(json!({
            "kind":{"TraitImpl":{"id":implementation_id,"generics":arguments(json!([region]),json!([str_ty]))}},
            "trait_decl_ref":{"id":trait_id,"generics":arguments(json!([]),json!([inferred_type]))}
        }))
}
