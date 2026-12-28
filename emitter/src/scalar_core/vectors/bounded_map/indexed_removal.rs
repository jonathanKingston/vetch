//! Closed source schedules for dropping elements removed at an original
//! live u32 cursor. The witness grants no target effect on its own.
#![allow(dead_code)] // The private external lowering consumes these separately.
use super::*;
use crate::scalar_core::{
    RecordContext, fieldless_enums, optional_drops, readonly_host_leaf, wire_drop,
};

pub(crate) mod change;

const REMOVAL: &str =
    "indexed removal requires its original live captures, typed cursor and allocation-only release";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Probe {
    pub(crate) capture: Site,
    pub(crate) call: Site,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Search {
    pub(crate) traversal: Site,
    pub(crate) length: Probe,
    pub(crate) guard: Site,
    pub(crate) index: Probe,
    pub(crate) read: Site,
    pub(crate) field: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Removal {
    pub(crate) capture: Site,
    pub(crate) call: Site,
    pub(crate) drop: Site,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Clear {
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) vector_field: usize,
    pub(crate) search: Search,
    pub(crate) branch: Site,
    pub(crate) removal: Removal,
    pub(crate) mark: Site,
    pub(crate) increment: Site,
    pub(crate) advance: Site,
    pub(crate) backedge: Site,
}

pub(crate) fn clear(source: &l::Source, target: l::Id) -> Result<Clear> {
    let decl = declaration(source, target)?;
    let records = records(source)?;
    let proof = types(source, decl, &records, &[])
        .map_err(|error| format!("clear completed signature or places: {error}"))?;
    let Scope {
        context,
        root,
        model,
        output,
        ..
    } = &proof;
    let activity_root = activity(root)?;
    let [changed, cursor, loop_, result, exit] = activity_root.as_slice() else {
        return Err(REMOVAL.into());
    };
    let (changed_slot, _) = assign(*changed)?;
    let (cursor_slot, _) = assign(*cursor)?;
    init(*changed, changed_slot, &boolean(false))?;
    require(u32_type(&cursor_slot["ty"]) && constant(operand(assign(*cursor)?.1, "Use")?, "0"))?;
    require(changed_slot["ty"] == bool_ty() && kind(*exit) == "Return")?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;
    let u32_copy = readonly_host_leaf::copy_u32(source)?;
    init(*result, output, &copied(changed_slot, &bool_copy))?;

    let loop_body = &kind(*loop_)["Loop"];
    let activity_loop = activity(loop_body)?;
    let [probe @ .., observation, test, backedge] = activity_loop.as_slice() else {
        return Err(REMOVAL.into());
    };
    if probe.len() != 10 || *kind(*backedge) != json!({"Continue":0}) {
        return Err(REMOVAL.into());
    }
    let window = Traversal::check(context, probe, cursor_slot, &u32_copy)
        .map_err(|error| format!("clear completed bounds and index: {error}"))?;
    let field = observation_field(*observation, window.row, &bool_ty(), &bool_copy)?;
    let (observed, _) = assign(*observation)?;
    let (yes, no) = branches(*test, observed)?;
    let yes_actions = activity(yes)?;
    let no_actions = activity(no)?;
    let [borrow, copy, cast, call, drop, mark] = yes_actions.as_slice() else {
        return Err(REMOVAL.into());
    };
    let [increase, assign_cursor] = no_actions.as_slice() else {
        return Err(REMOVAL.into());
    };
    let increment = increment(*increase, *assign_cursor, cursor_slot, &u32_copy)?;
    let drop_slot = removal(
        &proof,
        &records,
        &window,
        [*borrow, *copy, *cast, *call, *drop],
        cursor_slot,
        &u32_copy,
        increment,
    )?;
    init(*mark, changed_slot, &boolean(true))?;
    for step in window.calls() {
        quiet(step, increment, 1)?;
    }
    let row_local = local(window.row)?;
    model_path_lifetimes(
        [root, loop_body, no, yes],
        [&activity_root, &activity_loop, &yes_actions],
        &proof,
        &window,
        ClearSlots {
            changed: local(changed_slot)?,
            cursor: local(cursor_slot)?,
            increment,
            read: local(observed)?,
            row: row_local,
            removed: drop_slot,
        },
    )
    .map_err(|error| format!("clear completed storage order: {error}"))?;
    Ok(Clear {
        model: *model,
        task: nominal(&window.task)?,
        vector_field: window.field,
        search: window.search(*loop_, *observation, field)?,
        branch: site(*test)?,
        removal: removed_sites(*borrow, *call, *drop)?,
        mark: site(*mark)?,
        increment: site(*increase)?,
        advance: site(*assign_cursor)?,
        backedge: site(*backedge)?,
    })
}

struct ClearSlots {
    changed: l::Id,
    cursor: l::Id,
    increment: l::Id,
    read: l::Id,
    row: l::Id,
    removed: l::Id,
}

fn model_path_lifetimes(
    blocks: [&Value; 4],
    work: [&[Row<'_>]; 3],
    proof: &Scope<'_>,
    w: &Traversal<'_>,
    slots: ClearSlots,
) -> Result<()> {
    let [root, loop_body, no, yes] = blocks;
    let [root_work, loop_work, branch_work] = work;
    let ClearSlots {
        changed,
        cursor,
        increment,
        read,
        row,
        removed,
    } = slots;
    let [
        predicate,
        guard_usize,
        guard_copy,
        length,
        guard_vec,
        index_vec,
        index_usize,
        index_copy,
    ] = w.locals;
    let [borrow, copy, cast, call, drop, mark] = branch_work else {
        return Err(REMOVAL.into());
    };
    let write_vec = local(assign(*borrow)?.0)?;
    let copied = local(assign(*copy)?.0)?;
    let arg = local(assign(*cast)?.0)?;
    let mut seen = BTreeSet::new();
    require(
        [
            changed,
            cursor,
            increment,
            read,
            row,
            removed,
            predicate,
            guard_usize,
            guard_copy,
            length,
            guard_vec,
            index_vec,
            index_usize,
            index_copy,
            write_vec,
            copied,
            arg,
        ]
        .into_iter()
        .all(|id| id > proof.args && seen.insert(id)),
    )?;
    let op = |set: &[Row<'_>], index| kind(set[index]).clone();
    exact(
        root,
        &[
            live(0),
            live(increment),
            live(changed),
            op(root_work, 0),
            fake(changed, &bool_ty()),
            live(cursor),
            op(root_work, 1),
            fake(cursor, &u32_ty()),
            op(root_work, 2),
            dead(length),
            dead(guard_usize),
            dead(predicate),
            op(root_work, 3),
            dead(cursor),
            dead(changed),
            dead(increment),
            dead(1),
            op(root_work, 4),
        ],
    )?;
    let mut loop_kinds = w.head()?;
    loop_kinds.extend([
        live(read),
        live(row),
        live(index_vec),
        op(loop_work, 6),
        live(index_usize),
        live(index_copy),
        op(loop_work, 7),
        op(loop_work, 8),
        dead(index_copy),
        op(loop_work, 9),
        dead(index_usize),
        dead(index_vec),
        op(loop_work, 10),
        op(loop_work, 11),
        dead(read),
        dead(predicate),
        op(loop_work, 12),
    ]);
    exact(loop_body, &loop_kinds)?;
    exact(
        yes,
        &[
            dead(row),
            live(removed),
            live(write_vec),
            kind(*borrow).clone(),
            live(arg),
            live(copied),
            kind(*copy).clone(),
            kind(*cast).clone(),
            dead(copied),
            kind(*call).clone(),
            dead(arg),
            dead(write_vec),
            kind(*drop).clone(),
            dead(removed),
            kind(*mark).clone(),
        ],
    )?;
    let no_work = activity(no)?;
    let [left, right] = no_work.as_slice() else {
        return Err(REMOVAL.into());
    };
    exact(no, &[dead(row), kind(*left).clone(), kind(*right).clone()])
}

struct Scope<'a> {
    context: Source<'a>,
    root: &'a Value,
    model: l::Id,
    args: l::Id,
    output: Value,
}

fn records(source: &l::Source) -> Result<RecordContext<'_>> {
    let option = l::option_schema::identify(source)?;
    Ok(RecordContext {
        owned_text: owned_text::Intrinsics::identify(source)?,
        vectors: Intrinsics::identify(source)?,
        enums: fieldless_enums::Enums::identify(source),
        option_drops: optional_drops::Intrinsics::identify(source, option)?,
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|t| Some(t.def_id) == option),
        ..RecordContext::default()
    })
}
fn types<'a>(
    source: &'a l::Source,
    decl: &'a l::Declaration,
    records: &'a RecordContext<'a>,
    rest: &[Value],
) -> Result<Scope<'a>> {
    source.translated.pointer_width()?;
    require(
        source.charon_version == "0.1.343"
            && source.translated.preset == "Aeneas"
            && !source.has_errors,
    )?;
    let raw = &decl.body["Structured"];
    let locals = array(&raw["locals"]["locals"])?;
    let context = Source {
        crate_: source,
        vectors: &records.vectors,
        text: &records.owned_text,
        locals: locals
            .iter()
            .map(|entry| Ok((id(&entry["index"])?, &entry["ty"])))
            .collect::<Result<_>>()?,
        regions: raw["bound_body_regions"].as_u64().ok_or(REMOVAL)?,
    };
    let (_, parent) = context.reference(context.locals.get(&1).ok_or(REMOVAL)?, "Mut")?;
    context.fields(parent)?;
    let inputs = std::iter::once(json!({"Untagged":{"Ref":[{"Var":{"Free":0}},parent,"Mut"]}}))
        .chain(rest.iter().cloned())
        .collect::<Vec<_>>();
    let args = inputs.len();
    require(
        decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.opacity == "Transparent"
            && decl.src == "Normal"
            && context.locals.len() == locals.len()
            && raw["locals"]["arg_count"] == args
            && context.locals.get(&0) == Some(&&bool_ty())
            && rest
                .iter()
                .enumerate()
                .all(|(index, ty)| context.locals.get(&(index + 2)) == Some(&ty))
            && decl.signature
                == json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":bool_ty()})
            && serde_json::to_value(&decl.generics).ok()
                == Some(json!({
                    "regions":[{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}],
                    "types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
                })),
    )?;
    let model = nominal(parent)?;
    context.check_places(&raw["body"]["statements"])?;
    check_statement_ids(&raw["body"], &mut BTreeSet::new())?;
    Ok(Scope {
        context,
        root: &raw["body"],
        model,
        args,
        output: local_place(0, &bool_ty()),
    })
}

struct Traversal<'a> {
    task: Value,
    /// Complete original projection, including the same root and metadata.
    place: &'a Value,
    row: &'a Value,
    field: usize,
    steps: [Row<'a>; 10],
    locals: [l::Id; 8],
}
impl<'a> Traversal<'a> {
    fn check(
        context: &Source<'_>,
        steps: &[Row<'a>],
        cursor: &Value,
        copy_witness: &Value,
    ) -> Result<Self> {
        let &[
            copy,
            cast,
            capture,
            length,
            compare,
            guard,
            index_capture,
            index_copy,
            index_cast,
            index,
        ] = steps
        else {
            return Err(REMOVAL.into());
        };
        let cursor = local(cursor)?;
        let guard_arg = checked_cast(copy, cast, cursor, copy_witness)?;
        let guard_place = &context.borrow(capture, "Shared")?["place"];
        let index_place = &context.borrow(index_capture, "Shared")?["place"];
        require(guard_place == index_place)?;
        let field = field_of(guard_place, 1)?;
        let task = context.vector_element(&guard_place["ty"])?;
        context.fields(&task)?;
        let size = context.method(length, &[assign(capture)?.0])?;
        require(
            size["ty"] == usize_ty() && context.vectors.validate_len_call(&super::call(length)?)?,
        )?;
        let (condition, test) = assign(compare)?;
        require(
            condition["ty"] == bool_ty()
                && *test == json!({"BinaryOp":["Lt",as_move(guard_arg),as_move(size)]}),
        )?;
        let (yes, no) = branches(guard, condition)?;
        exact(yes, &[])?;
        exact(no, &[json!({"Break":0})])?;
        let index_arg = checked_cast(index_copy, index_cast, cursor, copy_witness)?;
        let row = context.method(index, &[assign(index_capture)?.0, index_arg])?;
        require(
            context.vectors.validate_wire_index(&super::call(index)?)?
                && context.reference(&row["ty"], "Shared")?.1 == &task,
        )?;
        Ok(Self {
            task,
            place: guard_place,
            row,
            field,
            steps: [
                copy,
                cast,
                capture,
                length,
                compare,
                guard,
                index_capture,
                index_copy,
                index_cast,
                index,
            ],
            locals: [
                local(condition)?,
                local(guard_arg)?,
                local(assign(copy)?.0)?,
                local(size)?,
                local(assign(capture)?.0)?,
                local(assign(index_capture)?.0)?,
                local(index_arg)?,
                local(assign(index_copy)?.0)?,
            ],
        })
    }
    fn search(&self, traversal: Row<'_>, read: Row<'_>, field: usize) -> Result<Search> {
        Ok(Search {
            traversal: site(traversal)?,
            length: probe(self.steps[2], self.steps[3])?,
            guard: site(self.steps[5])?,
            index: probe(self.steps[6], self.steps[9])?,
            read: site(read)?,
            field,
        })
    }
    fn calls(&self) -> [Row<'a>; 2] {
        [self.steps[3], self.steps[9]]
    }
    fn head(&self) -> Result<Vec<Value>> {
        let [predicate, guard_usize, guard_copy, length, guard_vec, ..] = self.locals;
        let [copy, cast, capture, call, compare, guard, ..] = self.steps;
        Ok(vec![
            live(predicate),
            live(guard_usize),
            live(guard_copy),
            kind(copy).clone(),
            kind(cast).clone(),
            dead(guard_copy),
            live(length),
            live(guard_vec),
            kind(capture).clone(),
            kind(call).clone(),
            dead(guard_vec),
            kind(compare).clone(),
            kind(guard).clone(),
            dead(length),
            dead(guard_usize),
        ])
    }
}

fn removal(
    proof: &Scope<'_>,
    records: &RecordContext<'_>,
    head: &Traversal<'_>,
    [reserve, copy, cast, call, drop]: [Row<'_>; 5],
    cursor: &Value,
    copy_witness: &Value,
    scratch: l::Id,
) -> Result<l::Id> {
    let context = &proof.context;
    let place = &context.borrow(reserve, "TwoPhaseMut")?["place"];
    require(place == head.place)?;
    let arg = checked_cast(copy, cast, local(cursor)?, copy_witness)?;
    let removed = context.method(call, &[assign(reserve)?.0, arg])?;
    let typed = super::call(call)?;
    require(typed.call.safety == "Inherit" && removed["ty"] == head.task)?;
    let actual = &kind(call)["Call"]["call"]["func"]["Regular"];
    let target = id(&actual["kind"]["Fun"])?;
    let vector = nominal(&place["ty"])?;
    let declaration = declaration(context.crate_, target)?;
    super::super::length::check_standard_vec_method(
        vector,
        declaration,
        super::super::length::StandardVecMethod::Remove,
    )?;
    let alloc = records.vectors.global_allocator.ok_or(REMOVAL)?;
    let alloc = json!({"Untagged":{"Adt":{"id":alloc,"builtin":null,"generics":{
        "regions":[],"types":[],"const_generics":[],"trait_refs":[]
    }}}});
    require(
        actual["generics"]
            == json!({
                "regions":actual["generics"]["regions"],"types":[head.task,alloc],
                "const_generics":[],"trait_refs":[]
            }),
    )?;
    quiet(call, scratch, proof.args)?;
    let drop_node = &kind(drop)["Drop"];
    require(drop_node["place"] == *removed)?;
    let parsed = parsed_type(&head.task)?;
    let l::Type::Adt(element) = parsed.get() else {
        return Err(REMOVAL.into());
    };
    let witnesses = wire_drop::Releases::identify_records(
        context.crate_,
        records,
        &BTreeSet::from([element.id]),
    );
    require(witnesses.accepts(
        element,
        &drop_node["fn_ptr"],
        &drop_node["kind"],
        context.regions,
    )?)?;
    clean(&drop_node["on_unwind"], scratch, proof.args)?;
    local(removed)
}

fn clean(block: &Value, scratch: l::Id, args: l::Id) -> Result<()> {
    let mut expected = vec![dead(scratch)];
    expected.extend((1..=args).rev().map(dead));
    expected.push(json!("UnwindResume"));
    exact(block, &expected)
}
fn quiet(row: Row<'_>, scratch: l::Id, args: l::Id) -> Result<()> {
    clean(&kind(row)["Call"]["on_unwind"], scratch, args)
}
fn checked_cast<'a>(
    copy: Row<'a>,
    cast: Row<'a>,
    cursor: l::Id,
    proof: &Value,
) -> Result<&'a Value> {
    require(operand(assign(copy)?.1, "Use")?["Copy"][1] == *proof)?;
    cast_counter(copy, cast, cursor)
}
fn increment(add: Row<'_>, advance: Row<'_>, cursor: &Value, witness: &Value) -> Result<l::Id> {
    let (slot, value) = assign(add)?;
    let [rule, before, one] = array(&value["BinaryOp"])? else {
        return Err(REMOVAL.into());
    };
    require(
        u32_type(&slot["ty"])
            && *rule == json!({"Add":"Panic"})
            && *before == copied(cursor, witness)
            && constant(one, "1"),
    )?;
    init(advance, cursor, &as_move(slot))?;
    local(slot)
}
fn observation_field(read: Row<'_>, record: &Value, ty: &Value, proof: &Value) -> Result<usize> {
    let (dest, raw) = assign(read)?;
    let observed = &operand(raw, "Use")?["Copy"][0];
    let field = field_of(observed, local(record)?)?;
    require(
        dest["ty"] == *ty && observed["ty"] == *ty && operand(raw, "Use")?["Copy"][1] == *proof,
    )?;
    Ok(field)
}
fn branches<'a>(edge: Row<'a>, test: &Value) -> Result<(&'a Value, &'a Value)> {
    let value = &kind(edge)["Switch"];
    let [yes, no] = array(&value["branches"])? else {
        return Err(REMOVAL.into());
    };
    require(
        value["data"]
            == json!({"scrutinee":{"Value":as_move(test)},"fallback":0,
        "branches":[[boolean(false)["Const"],1]]}),
    )?;
    Ok((yes, no))
}
fn init(row: Row<'_>, dest: &Value, value: &Value) -> Result<()> {
    require(assign(row)? == (dest, &json!({"Use":[value,"Yes"]})))
}
fn probe(capture: Row<'_>, call: Row<'_>) -> Result<Probe> {
    Ok(Probe {
        capture: site(capture)?,
        call: site(call)?,
    })
}
fn removed_sites(capture: Row<'_>, call: Row<'_>, drop: Row<'_>) -> Result<Removal> {
    Ok(Removal {
        capture: site(capture)?,
        call: site(call)?,
        drop: site(drop)?,
    })
}
fn declaration(source: &l::Source, target: l::Id) -> Result<&l::Declaration> {
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == target);
    let one = declarations.next().ok_or(REMOVAL)?;
    require(declarations.next().is_none())?;
    Ok(one)
}
fn bool_ty() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn u32_ty() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn usize_ty() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}})
}
fn boolean(v: bool) -> Value {
    json!({"Const":{"Untagged":{"kind":{"Bool":v},"ty":bool_ty()}}})
}
fn live(id: l::Id) -> Value {
    json!({"StorageLive":id})
}
fn dead(id: l::Id) -> Value {
    json!({"StorageDead":id})
}
fn copied(place: &Value, proof: &Value) -> Value {
    json!({"Copy":[place,proof]})
}
fn fake(id: l::Id, ty: &Value) -> Value {
    json!({"Borrowck":{"FakeRead":local_place(id,ty)}})
}
fn exact(block: &Value, kinds: &[Value]) -> Result<()> {
    require(
        array(&block["statements"])?
            .iter()
            .map(|r| &r["kind"])
            .eq(kinds),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    fn input(var: &str) -> Value {
        serde_json::from_slice(&fs::read(std::env::var_os(var).unwrap()).unwrap()).unwrap()
    }
    fn decode(doc: &Value) -> l::Source {
        serde_json::from_value(doc.clone()).unwrap()
    }
    fn named(source: &l::Source, name: &str) -> l::Id {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
            .def_id
    }

    #[test]
    #[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
    fn actual_removal_at_a_live_cursor_binds_all_three_captures_and_both_cursor_paths() {
        let mut doc = input("LLBC_INDEXED_REMOVAL_ACTUAL");
        let source = decode(&doc);
        let clear = super::clear(&source, 122).unwrap();
        assert_eq!((clear.vector_field, clear.search.field), (0, 1));
        assert_eq!(
            [
                clear.search.length.capture,
                clear.search.length.call,
                clear.search.index.capture,
                clear.search.index.call,
                clear.search.read,
                clear.branch,
                clear.removal.capture,
                clear.removal.call,
                clear.removal.drop,
                clear.mark,
                clear.increment,
                clear.advance,
                clear.backedge,
            ]
            .map(|s| s.statement_id),
            [
                2684, 2689, 2700, 2710, 2713, 2745, 2717, 2727, 2734, 2736, 2740, 2742, 2748
            ]
        );
        let change = super::change::change(&source, 115).unwrap();
        assert_eq!(
            (
                change.vector_field,
                change.search.field,
                change.toggle_field
            ),
            (0, 0, 1)
        );
        assert_eq!(
            [
                change.search.length.capture,
                change.search.index.capture,
                change.search.read,
                change.equality,
                change.found_branch,
                change.choose_remove,
                change.removal.capture,
                change.removal.call,
                change.removal.drop,
                change.toggle_index.capture,
                change.toggle_index.call,
                change.toggle_read,
                change.toggle_write_index.capture,
                change.toggle_write_index.call,
                change.toggle_write,
                change.increment,
                change.advance,
                change.backedge,
            ]
            .map(|s| s.statement_id),
            [
                2043, 2063, 2078, 2081, 2173, 2157, 2090, 2102, 2111, 2118, 2130, 2133, 2136, 2148,
                2151, 2180, 2182, 2185
            ]
        );
        assert_eq!(
            super::change::wrapper(&source, 117, &change, true)
                .unwrap()
                .change_call
                .statement_id,
            2224
        );
        assert!(super::change::wrapper(&source, 116, &change, false).is_ok());

        let clear_body =
            "/translated/fun_decls/122/Ok/body/Structured/body/statements/8/kind/Loop/statements";
        let erase = format!("{clear_body}/28/kind/Switch/branches/0/statements");
        let keep = format!("{clear_body}/28/kind/Switch/branches/1/statements");
        let change_body =
            "/translated/fun_decls/115/Ok/body/Structured/body/statements/5/kind/Loop/statements";
        let flip = format!(
            "{change_body}/32/kind/Switch/branches/0/statements/5/kind/Switch/branches/1/statements"
        );
        for (path, replacement, is_clear) in [
            (
                format!("{erase}/3/kind/Assign/1/Ref/kind"),
                json!("Mut"),
                true,
            ),
            (
                format!("{erase}/6/kind/Assign/1/Use/0/Copy/0/kind/Local"),
                json!(2),
                true,
            ),
            (
                format!("{erase}/9/kind/Call/call/func/Regular/kind/Fun"),
                json!(171),
                true,
            ),
            (
                format!("{erase}/9/kind/Call/call/func/Regular/generics/regions/0/Body"),
                json!(9999),
                true,
            ),
            (
                format!("{erase}/12/kind/Drop/fn_ptr/kind/Fun"),
                json!(196),
                true,
            ),
            (
                format!("{erase}/12/kind/Drop/on_unwind/statements/0/kind/StorageDead"),
                json!(1),
                true,
            ),
            (
                format!("{erase}/14/kind/Assign/1/Use/0/Const/Untagged/kind/Bool"),
                json!(false),
                true,
            ),
            (
                format!("{keep}/1/kind/Assign/1/BinaryOp/0/Add"),
                json!("Wrap"),
                true,
            ),
            (
                format!("{change_body}/28/kind/Assign/1/Use/0/Copy/0/kind/Projection/1/Field/1"),
                json!(1),
                false,
            ),
            (
                format!("{change_body}/31/kind/Assign/1/BinaryOp/0"),
                json!("Ne"),
                false,
            ),
            (
                format!("{change_body}/37/kind/Assign/1/BinaryOp/0/Add"),
                json!("Wrap"),
                false,
            ),
            (
                format!("{flip}/21/kind/Call/call/func/Regular/kind/Fun"),
                json!(170),
                false,
            ),
            (
                format!("{flip}/24/kind/Assign/1/UnaryOp/1/Move/kind/Local"),
                json!(17),
                false,
            ),
        ] {
            let old = std::mem::replace(doc.pointer_mut(&path).unwrap(), replacement);
            let source = decode(&doc);
            assert!(
                if is_clear {
                    super::clear(&source, 122).is_err()
                } else {
                    super::change::change(&source, 115).is_err()
                },
                "{path}"
            );
            *doc.pointer_mut(&path).unwrap() = old;
        }
        for pair in [(3, 9), (9, 12), (12, 14)] {
            doc.pointer_mut(&erase)
                .unwrap()
                .as_array_mut()
                .unwrap()
                .swap(pair.0, pair.1);
            assert!(super::clear(&decode(&doc), 122).is_err(), "{pair:?}");
            doc.pointer_mut(&erase)
                .unwrap()
                .as_array_mut()
                .unwrap()
                .swap(pair.0, pair.1);
        }
        let changed = "/translated/fun_decls/117/Ok/body/Structured/body/statements/5/kind/Call/call/args/2/Const/Untagged/kind/Bool";
        *doc.pointer_mut(changed).unwrap() = json!(false);
        assert!(super::change::wrapper(&decode(&doc), 117, &change, true).is_err());
    }

    #[test]
    #[ignore = "requires pinned fresh host or wasm32 LLBC"]
    fn fresh_removal_and_toggle_have_the_same_source_effect_dependencies() {
        let source = decode(&input("LLBC_INDEXED_REMOVAL_FIXTURE"));
        let clear = super::clear(&source, named(&source, "clear_completed")).unwrap();
        let change = super::change::change(&source, named(&source, "change")).unwrap();
        assert_eq!(
            (
                clear.vector_field,
                clear.search.field,
                change.search.field,
                change.toggle_field
            ),
            (0, 1, 0, 1)
        );
        assert!(super::change::wrapper(&source, named(&source, "remove"), &change, true).is_ok());
        assert!(super::change::wrapper(&source, named(&source, "toggle"), &change, false).is_ok());
    }
}
