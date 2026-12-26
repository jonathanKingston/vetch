//! Source-only inventory for a checked observation and conditional field
//! assignment on each indexed mutable Vec element. Captures are independent.
#![allow(dead_code)] // A target lowering must be admitted separately.
use super::*;
use crate::scalar_core::readonly_host_leaf;

pub(crate) mod index_mut;
pub(crate) use index_mut::check_declaration as check_index_mut_declaration;

/// Check the standard method independently of the surrounding traversal.
pub(crate) fn check_index_mut(
    source: &l::Source,
    vectors: &Intrinsics,
    statement: &Value,
    task: &Value,
) -> Result<()> {
    index_mut::check(source, vectors, (0, statement), task)
}

const TRAVERSAL: &str =
    "mutable Vec traversal requires the original checked cursor and conditional field write";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) pointer_width: core_ir::PointerWidth,
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) vector_field: usize,
    pub(crate) item_field: usize,
    pub(crate) traversal: Site,
    pub(crate) guard_capture: Site,
    pub(crate) length: Site,
    pub(crate) guard: Site,
    pub(crate) index_capture: Site,
    pub(crate) index_mut: Site,
    pub(crate) element_loan: Site,
    pub(crate) read: Site,
    pub(crate) inequality: Site,
    pub(crate) compare_branch: Site,
    pub(crate) write: Site,
    pub(crate) mark_changed: Site,
    pub(crate) increment: Site,
    pub(crate) advance: Site,
    pub(crate) backedge: Site,
}

pub(crate) fn check(source: &l::Source, target: l::Id) -> Result<Witness> {
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
    {
        return Err(TRAVERSAL.into());
    }
    let pointer_width = source.translated.pointer_width()?;
    let mut matches = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == target);
    let decl = matches.next().ok_or(TRAVERSAL)?;
    let raw = &decl.body["Structured"];
    let locals = array(&raw["locals"]["locals"])?;
    let vectors = Intrinsics::identify(source)?;
    let context = Source {
        crate_: source,
        vectors: &vectors,
        text: &owned_text::Intrinsics::default(),
        locals: locals
            .iter()
            .map(|var| Ok((id(&var["index"])?, &var["ty"])))
            .collect::<Result<_>>()?,
        regions: raw["bound_body_regions"].as_u64().ok_or(TRAVERSAL)?,
    };
    let bool_ty = json!({"Untagged":{"Scalar":"Bool"}});
    let parent_ref = context.locals.get(&1).ok_or(TRAVERSAL)?;
    let (_, parent) = context.reference(parent_ref, "Mut")?;
    let model = nominal(parent)?;
    let generics = json!({
        "regions":[{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}],
        "types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
    });
    if matches.next().is_some()
        || context.locals.len() != locals.len()
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.opacity != "Transparent"
        || decl.src != "Normal"
        || raw["locals"]["arg_count"] != 2
        || context.locals.get(&0) != Some(&&bool_ty)
        || context.locals.get(&2) != Some(&&bool_ty)
        || serde_json::to_value(&decl.generics).ok() != Some(generics)
        || decl.signature
            != json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
            "inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}},parent,"Mut"]}},bool_ty],
            "output":bool_ty})
    {
        return Err(TRAVERSAL.into());
    }
    context.fields(parent)?;
    context.check_places(&raw["body"]["statements"])?;
    check_statement_ids(&raw["body"], &mut BTreeSet::new())?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;
    let u32_copy = readonly_host_leaf::copy_u32(source)?;

    let root = activity(&raw["body"])?;
    let [changed, cursor, loop_, final_copy, ret] = root.as_slice() else {
        return Err(TRAVERSAL.into());
    };
    let (state, state_init) = assign(*changed)?;
    let (index, curr_init) = assign(*cursor)?;
    let cursor = local(index)?;
    let changed = local(state)?;
    let bool_value = |value| json!({"Const":{"Untagged":{"kind":{"Bool":value},"ty":bool_ty}}});
    let usize_ty = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}});
    require(
        state["ty"] == bool_ty
            && *state_init == use_operand(bool_value(false))
            && constant(operand(curr_init, "Use")?, "0")
            && u32_type(&index["ty"])
            && kind(*ret) == "Return",
    )?;
    check_assignment(
        *final_copy,
        &local_place(0, &bool_ty),
        &use_operand(copy_operand(state, &bool_copy)),
    )?;
    let block = &kind(*loop_)["Loop"];
    let steps = activity(block)?;
    let [
        guard_copy,
        guard_cast,
        capture_len,
        length,
        compare_extent,
        guard,
        capture_index,
        index_copy,
        index_cast,
        index_mut,
        task_loan,
        read_done,
        copy_input,
        compare,
        compare_branch,
        increment,
        advance,
        backedge,
    ] = steps.as_slice()
    else {
        return Err(TRAVERSAL.into());
    };
    let check_copy_u32 = |row| require(operand(assign(row)?.1, "Use")?["Copy"][1] == u32_copy);
    check_copy_u32(*guard_copy)?;
    check_copy_u32(*index_copy)?;
    let guard_index = cast_counter(*guard_copy, *guard_cast, cursor)?;
    let index_arg = cast_counter(*index_copy, *index_cast, cursor)?;
    let first = context.borrow(*capture_len, "Shared")?;
    let second = context.borrow(*capture_index, "Mut")?;
    let vector_field = field_of(&first["place"], 1)?;
    require(first["place"] == second["place"])?;
    let task_ty = context.vector_element(&first["place"]["ty"])?;
    let task = nominal(&task_ty)?;
    context.fields(&task_ty)?;
    let len = context.method(*length, &[assign(*capture_len)?.0])?;
    require(len["ty"] == usize_ty && vectors.validate_len_call(&call(*length)?)?)?;
    let (extent, _) = assign(*compare_extent)?;
    require(extent["ty"] == bool_ty)?;
    check_assignment(
        *compare_extent,
        extent,
        &json!({"BinaryOp":["Lt",as_move(guard_index),as_move(len)]}),
    )?;
    let (inside, outside) = branches(*guard, extent)?;
    require(array(&inside["statements"])?.is_empty())?;
    let [exit] = array(&outside["statements"])? else {
        return Err(TRAVERSAL.into());
    };
    require(exit["kind"] == json!({"Break":0}))?;

    let indexed = context.method(*index_mut, &[assign(*capture_index)?.0, index_arg])?;
    index_mut::check(source, &vectors, *index_mut, &task_ty)?;
    let (indexed_region, indexed_type) = context.reference(&indexed["ty"], "Mut")?;
    let loan = context.borrow(*task_loan, "Mut")?;
    let loan_value = assign(*task_loan)?.0;
    let (loan_region, loan_type) = context.reference(&loan_value["ty"], "Mut")?;
    require(
        indexed_type == &task_ty
            && loan_type == &task_ty
            && indexed_region != loan_region
            && loan["place"]["kind"] == json!({"Projection":[indexed,"Deref"]}),
    )?;
    let element_loan = local(loan_value)?;
    let (observed, item_field) = copy_field(*read_done, element_loan)?;
    let source_field = &operand(assign(*read_done)?.1, "Use")?["Copy"][0];
    require(observed["ty"] == bool_ty)?;
    check_assignment(
        *read_done,
        observed,
        &use_operand(copy_operand(source_field, &bool_copy)),
    )?;

    let (input_value, _) = assign(*copy_input)?;
    require(input_value["ty"] == bool_ty)?;
    let input_copy = use_operand(copy_operand(&local_place(2, &bool_ty), &bool_copy));
    check_assignment(*copy_input, input_value, &input_copy)?;
    let (different, _) = assign(*compare)?;
    require(different["ty"] == bool_ty)?;
    check_assignment(
        *compare,
        different,
        &json!({"BinaryOp":["Ne",as_move(observed),as_move(input_value)]}),
    )?;
    let (update, same) = branches(*compare_branch, different)?;
    let work = activity(update)?;
    let [copy_update, write, mark] = work.as_slice() else {
        return Err(TRAVERSAL.into());
    };
    require(activity(same)?.is_empty())?;
    let (param, _) = assign(*copy_update)?;
    require(param["ty"] == bool_ty)?;
    check_assignment(*copy_update, param, &input_copy)?;
    check_assignment(*write, source_field, &use_operand(as_move(param)))?;
    check_assignment(*mark, state, &use_operand(bool_value(true)))?;

    let (plus, add) = assign(*increment)?;
    let operands = array(&add["BinaryOp"])?;
    let [op, from, by] = operands else {
        return Err(TRAVERSAL.into());
    };
    require(
        u32_type(&plus["ty"])
            && *op == json!({"Add":"Panic"})
            && *from == copy_operand(index, &u32_copy)
            && constant(by, "1"),
    )?;
    check_assignment(*advance, index, &use_operand(as_move(plus)))?;
    require(*kind(*backedge) == json!({"Continue":0}))?;
    let scratch = local(plus)?;
    for step in [length, index_mut] {
        let unwind = array(&kind(*step)["Call"]["on_unwind"]["statements"])?;
        require(unwind.iter().map(|row| row["kind"].clone()).eq([
            json!({"StorageDead":scratch}),
            json!({"StorageDead":2}),
            json!({"StorageDead":1}),
            json!("UnwindResume"),
        ]))?;
    }
    let done = local(observed)?;
    let arg = local(input_value)?;
    let changed_param = local(param)?;
    let roles = [
        changed,
        cursor,
        scratch,
        local(guard_index)?,
        local(assign(*guard_copy)?.0)?,
        local(assign(*capture_len)?.0)?,
        local(len)?,
        local(extent)?,
        local(index_arg)?,
        local(assign(*index_copy)?.0)?,
        local(assign(*capture_index)?.0)?,
        local(indexed)?,
        element_loan,
        done,
        arg,
        local(different)?,
        changed_param,
    ];
    let mut distinct = BTreeSet::new();
    require(roles.into_iter().all(|id| id > 2 && distinct.insert(id)))?;
    lifetimes(
        &raw["body"],
        &root,
        block,
        &steps,
        [update, same],
        &work,
        &roles,
    )?;
    Ok(Witness {
        pointer_width,
        model,
        task,
        vector_field,
        item_field,
        traversal: site(*loop_)?,
        guard_capture: site(*capture_len)?,
        length: site(*length)?,
        guard: site(*guard)?,
        index_capture: site(*capture_index)?,
        index_mut: site(*index_mut)?,
        element_loan: site(*task_loan)?,
        read: site(*read_done)?,
        inequality: site(*compare)?,
        compare_branch: site(*compare_branch)?,
        write: site(*write)?,
        mark_changed: site(*mark)?,
        increment: site(*increment)?,
        advance: site(*advance)?,
        backedge: site(*backedge)?,
    })
}

fn use_operand(value: Value) -> Value {
    json!({"Use":[value,"Yes"]})
}
fn copy_operand(place: &Value, proof: &Value) -> Value {
    json!({"Copy":[place,proof]})
}
fn check_assignment(row: Row<'_>, expected: &Value, value: &Value) -> Result<()> {
    require(assign(row)? == (expected, value))
}

fn branches<'a>(row: Row<'a>, condition: &Value) -> Result<(&'a Value, &'a Value)> {
    let switch = &kind(row)["Switch"];
    let [on_true, on_false] = array(&switch["branches"])? else {
        return Err(TRAVERSAL.into());
    };
    require(
        switch["data"]
            == json!({
                "scrutinee":{"Value":as_move(condition)},"fallback":0,
                "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":condition["ty"]}},1]]
            }),
    )?;
    Ok((on_true, on_false))
}

fn lifetimes(
    body: &Value,
    root: &[Row<'_>],
    loop_body: &Value,
    steps: &[Row<'_>],
    arms: [&Value; 2],
    work: &[Row<'_>],
    roles: &[l::Id; 17],
) -> Result<()> {
    let [on_write, no_write] = arms;
    let [
        changed,
        cursor,
        scratch,
        guard_size,
        guard_copy,
        guard_vec,
        len,
        extent,
        index_size,
        index_copy,
        index_vec,
        indexed,
        loan,
        done,
        arg,
        different,
        temp,
    ] = *roles;
    let alive = |local| json!({"StorageLive":local});
    let dead = |local| json!({"StorageDead":local});
    let fake = |id, ty: Value| json!({"Borrowck":{"FakeRead":local_place(id,&ty)}});
    let bool_type = json!({"Untagged":{"Scalar":"Bool"}});
    let u32_type = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let operation = |rows: &[Row<'_>], index: usize| kind(rows[index]).clone();

    exact_kinds(
        body,
        &[
            alive(0),
            alive(scratch),
            alive(changed),
            operation(root, 0),
            fake(changed, bool_type),
            alive(cursor),
            operation(root, 1),
            fake(cursor, u32_type),
            operation(root, 2),
            dead(len),
            dead(guard_size),
            dead(extent),
            operation(root, 3),
            dead(cursor),
            dead(changed),
            dead(scratch),
            dead(2),
            dead(1),
            operation(root, 4),
        ],
    )?;
    let loan_type = assign(steps[10])?.0["ty"].clone();
    exact_kinds(
        loop_body,
        &[
            alive(extent),
            alive(guard_size),
            alive(guard_copy),
            operation(steps, 0),
            operation(steps, 1),
            dead(guard_copy),
            alive(len),
            alive(guard_vec),
            operation(steps, 2),
            operation(steps, 3),
            dead(guard_vec),
            operation(steps, 4),
            operation(steps, 5),
            dead(len),
            dead(guard_size),
            alive(loan),
            alive(indexed),
            alive(index_vec),
            operation(steps, 6),
            alive(index_size),
            alive(index_copy),
            operation(steps, 7),
            operation(steps, 8),
            dead(index_copy),
            operation(steps, 9),
            dead(index_size),
            dead(index_vec),
            operation(steps, 10),
            fake(loan, loan_type),
            alive(different),
            alive(done),
            operation(steps, 11),
            alive(arg),
            operation(steps, 12),
            operation(steps, 13),
            operation(steps, 14),
            dead(different),
            operation(steps, 15),
            operation(steps, 16),
            dead(indexed),
            dead(loan),
            dead(extent),
            operation(steps, 17),
        ],
    )?;
    exact_kinds(
        on_write,
        &[
            dead(arg),
            dead(done),
            alive(temp),
            operation(work, 0),
            operation(work, 1),
            dead(temp),
            operation(work, 2),
        ],
    )?;
    exact_kinds(no_write, &[dead(arg), dead(done)])
}

fn exact_kinds(block: &Value, expected: &[Value]) -> Result<()> {
    require(
        array(&block["statements"])?
            .iter()
            .map(|row| &row["kind"])
            .eq(expected),
    )
}

#[cfg(test)]
mod tests;
