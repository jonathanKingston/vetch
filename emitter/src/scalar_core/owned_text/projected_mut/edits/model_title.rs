//! Check the selected-row title replacement and its original standard IndexMut.
//! The caller separately authorizes the external record and private remove call.
use super::replacement::{DropSites, replacement_edges};
use super::*;
use crate::scalar_core::readonly_host_leaf;

pub(crate) struct Authority<'a> {
    pub(crate) editor: &'a l::Declaration,
    pub(crate) remove: &'a l::Declaration,
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) vector_field: usize,
    pub(crate) id_field: usize,
    pub(crate) title_field: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) editor: l::Id,
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) id_field: usize,
    pub(crate) vector_field: usize,
    pub(crate) title_field: usize,
    pub(crate) loop_site: u64,
    pub(crate) length: u64,
    pub(crate) bound: u64,
    pub(crate) increment: u64,
    pub(crate) remove: l::Id,
    pub(crate) remove_site: u64,
    pub(crate) no_match: u64,
    pub(crate) index_site: u64,
    pub(crate) index_declaration: l::Id,
    pub(crate) trimmed: l::Id,
    pub(crate) compare: u64,
    pub(crate) construct: u64,
    pub(crate) release_old: u64,
    pub(crate) write: u64,
    pub(crate) write_on_unwind: u64,
    pub(crate) retire_temporary: u64,
}

pub(crate) fn check(
    source: &l::Source,
    records: &RecordContext<'_>,
    auth: Authority<'_>,
) -> Result<Witness> {
    source.translated.pointer_width()?;
    if source.has_errors
        || source.translated.preset != "Aeneas"
        || source.charon_version != "0.1.343"
        || !matches!(
            serde_json::from_value::<l::Body>(auth.editor.body.clone()),
            Ok(l::Body::Structured(_))
        )
        || auth.model == auth.task
        || auth.id_field == auth.title_field
        || auth.remove.def_id == auth.editor.def_id
    {
        return Err(SOURCE.into());
    }
    let extracted = &auth.editor.body["Structured"];
    let root = &extracted["body"];
    let slots = array(&extracted["locals"]["locals"])?;
    let bound = extracted["bound_body_regions"].as_u64().ok_or(SOURCE)?;
    let signedness = |width| tag(json!({"Scalar":{"Integer":{"Unsigned":width}}}));
    let bool_ty = boolean();
    let uint = signedness("U32");
    let index_ty = signedness("Usize");
    let model_ref = local_type(slots, 1)?;
    let model = reference(model_ref, "Mut", bound)?;
    let input_ref = local_type(slots, 3)?;
    let text = reference(input_ref, "Shared", bound)?;
    if extracted["locals"]["arg_count"] != 3
        || *local_type(slots, 0)? != bool_ty
        || *local_type(slots, 2)? != uint
        || !records.owned_text.canonical_str(parse_type(text)?.get())
        || record(source, model)?.def_id != auth.model
    {
        return Err(SOURCE.into());
    }
    closed(
        source,
        auth.editor,
        2,
        &[
            formal(0, model, "Mut"),
            uint.clone(),
            formal(1, text, "Shared"),
        ],
        &bool_ty,
    )?;
    closed(
        source,
        auth.remove,
        1,
        &[formal(0, model, "Mut"), uint.clone()],
        &bool_ty,
    )?;
    let unit = crate::scalar_core::owned_text::adt(
        records.owned_text.view_unit.ok_or(SOURCE)?,
        Some("Tuple"),
    );
    let mut ids = BTreeMap::new();
    schedule::count_statement_ids(root, &mut ids);
    let scope = Scope {
        body: root,
        slots,
        bound,
        unit: &unit,
        ids,
    };
    let vector = record_field(source, model, auth.vector_field)?;
    let task = crate::scalar_core::owned_text::adt(auth.task, None);
    if records
        .vectors
        .element(parse_type(&vector)?.get())?
        .is_none()
        || vector.pointer("/Untagged/Adt/generics/types/0") != Some(&task)
    {
        return Err(SOURCE.into());
    }
    let title = record_field(source, &task, auth.title_field)?;
    if record(source, &task)?.def_id != auth.task
        || !records.owned_text.is_string(parse_type(&title)?.get())
        || record_field(source, &task, auth.id_field)? != uint
    {
        return Err(SOURCE.into());
    }
    let model_place = dereference(1, model_ref, model);
    let vector_place = field(&model_place, None, auth.vector_field, &vector);
    let [
        output_live,
        cursor_scratch_live,
        trim_live,
        text_live,
        borrow_text,
        trim,
        text_end,
        confirm,
        empty_live,
        empty_loan_live,
        prepare_empty,
        empty,
        entry,
        close_trim,
        exit @ ..,
    ] = rows(root)?
    else {
        return Err(SOURCE.into());
    };
    marker(output_live, "StorageLive", 0)?;
    let scratch = cursor_scratch_live["kind"]["StorageLive"]
        .as_u64()
        .ok_or(SOURCE)? as l::Id;
    if scratch <= 3 || *local_type(slots, scratch)? != uint {
        return Err(SOURCE.into());
    }
    let unwind = [scratch, 3, 2, 1];
    let base = local_place(3, input_ref);
    let input = scope.string_reborrow(borrow_text, &base, text)?;
    let trim_call = typed_call(trim)?;
    if records.owned_text.validate_str_method(&trim_call, true)?
        != Some(crate::scalar_core::owned_text::view::method::Method::Trim)
    {
        return Err(SOURCE.into());
    }
    let result = &trim["kind"]["Call"]["dest"];
    let trimmed = scope.call(
        trim,
        host_window::target(&trim_call),
        1,
        &[moved(input)],
        &result["ty"],
        &unwind,
    )?;
    if reference(&trimmed["ty"], "Shared", bound)? != text {
        return Err(SOURCE.into());
    }
    fake_read(confirm, trimmed)?;
    let view = scope.string_reborrow(prepare_empty, trimmed, text)?;
    let empty_call = typed_call(empty)?;
    if records.owned_text.validate_str_method(&empty_call, true)?
        != Some(crate::scalar_core::owned_text::view::method::Method::IsEmpty)
    {
        return Err(SOURCE.into());
    }
    let is_empty = scope.call(
        empty,
        host_window::target(&empty_call),
        1,
        &[moved(view)],
        &bool_ty,
        &unwind,
    )?;
    for (row, op, value) in [
        (trim_live, "StorageLive", trimmed),
        (text_live, "StorageLive", input),
        (text_end, "StorageDead", input),
        (empty_live, "StorageLive", is_empty),
        (empty_loan_live, "StorageLive", view),
    ] {
        mark(&scope, row, op, value)?;
    }
    mark(&scope, close_trim, "StorageDead", trimmed)?;
    endings(exit, &unwind, "Return")?;
    let (blank, not_empty) = bool_arms(entry, is_empty)?;
    let [
        blank_view_end,
        receiver_live,
        borrow_model,
        id_live,
        copy_id,
        remove,
        id_end,
        receiver_end,
        blank_test_end,
    ] = rows(blank)?
    else {
        return Err(SOURCE.into());
    };
    let copy = readonly_host_leaf::copy_u32(source)?;
    let receiver = mutable_borrow(&scope, borrow_model, "TwoPhaseMut", &model_place, model)?;
    let remove_id = use_value(
        &scope,
        copy_id,
        &uint,
        &json!({"Copy":[local_place(2,&uint),copy]}),
    )?;
    let removed = scope.call(
        remove,
        auth.remove.def_id,
        1,
        &[moved(receiver), moved(remove_id)],
        &bool_ty,
        &unwind,
    )?;
    if *removed != local_place(0, &bool_ty) {
        return Err(SOURCE.into());
    }
    for (row, op, value) in [
        (blank_view_end, "StorageDead", view),
        (receiver_live, "StorageLive", receiver),
        (id_live, "StorageLive", remove_id),
        (id_end, "StorageDead", remove_id),
        (receiver_end, "StorageDead", receiver),
        (blank_test_end, "StorageDead", is_empty),
    ] {
        mark(&scope, row, op, value)?;
    }
    let [
        empty_loan_end,
        empty_end,
        cursor_live,
        start,
        confirm_cursor,
        loop_row,
        length_on_break,
        index_on_break,
        bound_on_break,
        no_match,
        cursor_on_break,
        trim_on_break,
        no_tail @ ..,
    ] = rows(not_empty)?
    else {
        return Err(SOURCE.into());
    };
    mark(&scope, empty_loan_end, "StorageDead", view)?;
    mark(&scope, empty_end, "StorageDead", is_empty)?;
    let cursor = use_value(&scope, start, &uint, &uint_literal("U32", "0"))?;
    mark(&scope, cursor_live, "StorageLive", cursor)?;
    fake_read(confirm_cursor, cursor)?;
    let [
        in_bounds_live,
        index_live,
        cursor_read_live,
        cursor_read,
        index_widen,
        cursor_read_end,
        length_live,
        length_loan_live,
        borrow_len,
        length,
        length_loan_end,
        in_bounds,
        guard,
        length_end,
        index_end,
        task_live,
        result_loan_live,
        vec_live,
        borrow_vec,
        access_live,
        access_copy_live,
        access_copy,
        access_widen,
        access_copy_end,
        index,
        access_end,
        vec_end,
        reborrow,
        confirm_row,
        equal_live,
        left_live,
        read_id,
        right_live,
        input_id,
        equal,
        dispatch,
    ] = rows(&loop_row["kind"]["Loop"])?
    else {
        return Err(SOURCE.into());
    };
    let observed = use_value(&scope, cursor_read, &uint, &json!({"Copy":[cursor,copy]}))?;
    let position = cast_usize(&scope, index_widen, observed, &index_ty)?;
    let length_receiver = scope.shared(borrow_len, &vector_place, &vector)?;
    let length_call = typed_call(length)?;
    if !records.vectors.validate_len_call(&length_call)? {
        return Err(SOURCE.into());
    }
    let length_raw = &length["kind"]["Call"];
    let length_parameters = &length_raw["call"]["func"]["Regular"]["generics"];
    let len = &length_raw["dest"];
    scope.temp(len, &index_ty)?;
    if length_raw["call"]["args"] != json!([moved(length_receiver)])
        || !matches!(array(&length_parameters["regions"])?,[region] if crate::scalar_core::wire_views::body_region(region,bound))
    {
        return Err(SOURCE.into());
    }
    endings(rows(&length_raw["on_unwind"])?, &unwind, "UnwindResume")?;
    let bound_test = binary(&scope, in_bounds, &bool_ty, "Lt", position, len)?;
    let (go, stop) = bool_arms(guard, bound_test)?;
    if !rows(go)?.is_empty() || !matches!(rows(stop)?,[only] if only["kind"]==json!({"Break":0})) {
        return Err(SOURCE.into());
    }
    let vec_loan = mutable_borrow(&scope, borrow_vec, "Mut", &vector_place, &vector)?;
    let second = use_value(&scope, access_copy, &uint, &json!({"Copy":[cursor,copy]}))?;
    let access = cast_usize(&scope, access_widen, second, &index_ty)?;
    let index_call = typed_call(index)?;
    let call = &index["kind"]["Call"];
    let indexed = &call["dest"];
    let generics = &call["call"]["func"]["Regular"]["generics"];
    if call["call"]["args"] != json!([moved(vec_loan), moved(access)])
        || call["call"]["safety"] != "Inherit"
        || !matches!(array(&generics["regions"])?,[region] if crate::scalar_core::wire_views::body_region(region,bound))
        || generics["types"] != json!([task, index_ty, length_parameters["types"][1], task])
        || generics["const_generics"] != json!([])
        || array(&generics["trait_refs"])?.len() != 1
        || reference(&indexed["ty"], "Mut", bound)? != &task
    {
        return Err(SOURCE.into());
    }
    endings(rows(&call["on_unwind"])?, &unwind, "UnwindResume")?;
    let index_declaration = host_window::target(&index_call);
    crate::scalar_core::vectors::bounded_map::set_all::check_index_mut(
        source,
        &records.vectors,
        index,
        &task,
    )?;
    let indexed_id = check_local(slots, indexed)?;
    let row = mutable_borrow(
        &scope,
        reborrow,
        "Mut",
        &dereference(indexed_id, &indexed["ty"], &task),
        &task,
    )?;
    fake_read(confirm_row, row)?;
    let row_place = dereference(check_local(slots, row)?, &row["ty"], &task);
    let row_id = field(&row_place, None, auth.id_field, &uint);
    let left = use_value(&scope, read_id, &uint, &json!({"Copy":[row_id,copy]}))?;
    let right = use_value(
        &scope,
        input_id,
        &uint,
        &json!({"Copy":[local_place(2,&uint),copy]}),
    )?;
    let matches = binary(&scope, equal, &bool_ty, "Eq", left, right)?;
    let slots_started = [
        (in_bounds_live, bound_test),
        (index_live, position),
        (cursor_read_live, observed),
        (length_live, len),
        (length_loan_live, length_receiver),
        (task_live, row),
        (result_loan_live, indexed),
        (vec_live, vec_loan),
        (access_live, access),
        (access_copy_live, second),
        (equal_live, matches),
        (left_live, left),
        (right_live, right),
    ];
    for (live, local) in slots_started {
        mark(&scope, live, "StorageLive", local)?;
    }
    for (end, local) in [
        (cursor_read_end, observed),
        (length_loan_end, length_receiver),
        (length_end, len),
        (index_end, position),
        (access_copy_end, second),
        (access_end, access),
        (vec_end, vec_loan),
    ] {
        mark(&scope, end, "StorageDead", local)?;
    }
    for (row, local) in [
        (length_on_break, len),
        (index_on_break, position),
        (bound_on_break, bound_test),
        (cursor_on_break, cursor),
        (trim_on_break, trimmed),
    ] {
        mark(&scope, row, "StorageDead", local)?;
    }
    if use_value(
        &scope,
        no_match,
        &bool_ty,
        &json!({"Const":bool_constant(false)}),
    )? != &local_place(0, &bool_ty)
    {
        return Err(SOURCE.into());
    }
    endings(no_tail, &unwind, "Return")?;
    let mut observed_places = vec![input, trimmed, view, is_empty, cursor, receiver, remove_id];
    observed_places.extend(slots_started.map(|(_, place)| place));
    let (yes, no) = bool_arms(dispatch, matches)?;
    let [
        no_right,
        no_left,
        no_id_match_end,
        increment,
        commit,
        no_observation,
        no_row,
        no_bound,
        restart,
    ] = rows(no)?
    else {
        return Err(SOURCE.into());
    };
    let sum = local_place(scratch, &uint);
    if increment["kind"]
        != json!({"Assign":[sum,{"BinaryOp":[{"Add":"Panic"},{"Copy":[cursor,copy]},uint_literal("U32","1")]}]})
        || commit["kind"] != json!({"Assign":[cursor,{"Use":[moved(&sum),"Yes"]}]})
        || restart["kind"] != json!({"Continue":0})
    {
        return Err(SOURCE.into());
    }
    for (end, local) in [
        (no_right, right),
        (no_left, left),
        (no_id_match_end, matches),
        (no_observation, indexed),
        (no_row, row),
        (no_bound, bound_test),
    ] {
        mark(&scope, end, "StorageDead", local)?;
    }
    let storage = field(&row_place, None, auth.title_field, &title);
    let [
        right_end,
        left_end,
        title_live,
        view_live,
        copy_view,
        construct,
        view_end,
        release_old,
        write,
        retire,
        title_end,
        yes_result,
        matches_end,
        indexed_end,
        row_end,
        bound_end,
        cursor_end,
        trim_end,
        tail @ ..,
    ] = rows(yes)?
    else {
        return Err(SOURCE.into());
    };
    for (end, local) in [
        (right_end, right),
        (left_end, left),
        (matches_end, matches),
        (indexed_end, indexed),
        (row_end, row),
        (bound_end, bound_test),
        (cursor_end, cursor),
        (trim_end, trimmed),
    ] {
        mark(&scope, end, "StorageDead", local)?;
    }
    if use_value(
        &scope,
        yes_result,
        &bool_ty,
        &json!({"Const":bool_constant(true)}),
    )? != &local_place(0, &bool_ty)
    {
        return Err(SOURCE.into());
    }
    endings(tail, &unwind, "Return")?;
    let (title_view, operand) = assigned(copy_view)?;
    check_local(slots, title_view)?;
    let copy_str = &operand["Use"][0]["Copy"][1];
    if reference(&title_view["ty"], "Shared", bound)? != text
        || *operand != json!({"Use":[{"Copy":[trimmed,copy_str]},"Yes"]})
        || !schedule::shared_str_copy(source, copy_str, text, bound)
    {
        return Err(SOURCE.into());
    }
    let make = typed_call(construct)?;
    if !records.owned_text.validate_from_str_call(&make, true)? {
        return Err(SOURCE.into());
    }
    let replacement = scope.call(
        construct,
        host_window::target(&make),
        1,
        &[moved(title_view)],
        &title,
        &unwind,
    )?;
    mark(&scope, title_live, "StorageLive", replacement)?;
    mark(&scope, title_end, "StorageDead", replacement)?;
    mark(&scope, view_live, "StorageLive", title_view)?;
    mark(&scope, view_end, "StorageDead", title_view)?;
    observed_places.extend([replacement, title_view, &sum]);
    scope.distinct(3, &observed_places)?;
    let replay = replacement_edges(
        source,
        records,
        &scope,
        DropSites {
            release_old,
            write,
            retire,
        },
        &storage,
        replacement,
        &unwind,
    )?;
    Ok(Witness {
        editor: auth.editor.def_id,
        model: auth.model,
        task: auth.task,
        id_field: auth.id_field,
        vector_field: auth.vector_field,
        title_field: auth.title_field,
        loop_site: scope.site(loop_row)?,
        length: scope.site(length)?,
        bound: scope.site(in_bounds)?,
        increment: scope.site(increment)?,
        remove: auth.remove.def_id,
        remove_site: scope.site(remove)?,
        no_match: scope.site(no_match)?,
        index_site: scope.site(index)?,
        index_declaration,
        trimmed: check_local(slots, trimmed)?,
        compare: scope.site(equal)?,
        construct: scope.site(construct)?,
        release_old: scope.site(release_old)?,
        write: scope.site(write)?,
        write_on_unwind: scope.site(replay)?,
        retire_temporary: scope.site(retire)?,
    })
}

fn use_value<'a>(
    scope: &Scope<'_>,
    row: &'a Value,
    ty: &Value,
    operand: &Value,
) -> Result<&'a Value> {
    let (place, rvalue) = assigned(row)?;
    scope.temp(place, ty)?;
    if *rvalue != json!({"Use":[operand,"Yes"]}) {
        return Err(SOURCE.into());
    }
    Ok(place)
}

fn binary<'a>(
    scope: &Scope<'_>,
    row: &'a Value,
    ty: &Value,
    operator: &str,
    left: &Value,
    right: &Value,
) -> Result<&'a Value> {
    let (place, rvalue) = assigned(row)?;
    scope.temp(place, ty)?;
    if *rvalue != json!({"BinaryOp":[operator,moved(left),moved(right)]}) {
        return Err(SOURCE.into());
    }
    Ok(place)
}

fn cast_usize<'a>(
    scope: &Scope<'_>,
    row: &'a Value,
    operand: &Value,
    ty: &Value,
) -> Result<&'a Value> {
    let (place, value) = assigned(row)?;
    scope.temp(place, ty)?;
    if *value
        != json!({"UnaryOp":[{"Cast":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}},moved(operand)]})
    {
        return Err(SOURCE.into());
    }
    Ok(place)
}

fn uint_literal(width: &str, value: &str) -> Value {
    let ty = tag(json!({"Scalar":{"Integer":{"Unsigned":width}}}));
    json!({"Const":tag(json!({"kind":{"Integer":{"Unsigned":[width,value]}},"ty":ty}))})
}

fn mutable_borrow<'a>(
    scope: &Scope<'_>,
    row: &'a Value,
    kind: &str,
    from: &Value,
    ty: &Value,
) -> Result<&'a Value> {
    let (loan, place, metadata) = borrow(row, kind)?;
    check_local(scope.slots, loan)?;
    if place != from
        || reference(&loan["ty"], "Mut", scope.bound)? != ty
        || *metadata != thin(scope.unit)
    {
        return Err(SOURCE.into());
    }
    Ok(loan)
}

fn mark(scope: &Scope<'_>, row: &Value, operation: &str, place: &Value) -> Result<()> {
    marker(row, operation, check_local(scope.slots, place)?)
}

#[cfg(test)]
mod tests;
