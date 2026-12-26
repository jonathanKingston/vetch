//! Observe one owned local product's private Vec through a scoped readonly row.
//! The caller proves the incoming owner is private, dense and length-bounded.
use super::{Result, l, length, projected_push::Site};
use crate::scalar_core::{RecordContext, local_place_occurrences, wire_drop::Releases, wire_views};
use serde_json::{Value, json};
use std::{collections::BTreeSet, ptr};

const FLOW: &str = "private Vec observation requires a scoped readonly local field";
const CONTROL: &str = "private Vec observation requires one guarded index and readonly consumer";
const CLEANUP: &str = "private Vec observation requires exact allocation-only cleanup";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OwnedField {
    pub(crate) traversal: usize,
    pub(crate) owner: l::Id,
    pub(crate) field: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReadonlyUse {
    pub(crate) call: Site,
    pub(crate) callee: l::Id,
    pub(crate) argument: usize,
    pub(crate) element: l::Id,
}

#[derive(Debug)]
pub(crate) struct Witness<'source> {
    raw: &'source Value,
    pub(crate) field: OwnedField,
    pub(crate) owner_type: l::Id,
    pub(crate) length_result: l::Id,
    pub(crate) index_value: l::Id,
    pub(crate) forwarded: l::Id,
    pub(crate) length_capture: Site,
    pub(crate) length: Site,
    pub(crate) index_capture: Site,
    pub(crate) index: Site,
    pub(crate) element_view: Site,
    pub(crate) argument_view: Site,
    pub(crate) consumer: ReadonlyUse,
    pub(crate) vector_loans: [l::Id; 2],
    pub(crate) element_values: [l::Id; 2],
}

impl<'source> Witness<'source> {
    /// The callback must consume this exact local callee's checked readonly
    /// nonescape/footprint fact. Its signature alone is insufficient.
    pub(crate) fn certify(
        source: &'source l::Source,
        declaration: &'source l::Declaration,
        records: &RecordContext<'source>,
        field: OwnedField,
        checked_consumer: impl FnOnce(ReadonlyUse) -> bool,
    ) -> Result<Self> {
        if source.has_errors
            || source.charon_version != "0.1.343"
            || source.translated.preset != "Aeneas"
        {
            return Err(FLOW.into());
        }
        let _ = source.translated.pointer_width()?;
        let raw = &declaration.body["Structured"];
        let count = raw["bound_body_regions"].as_u64().ok_or(FLOW)?;
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|_| FLOW)?
        else {
            return Err(FLOW.into());
        };
        let raw_loop = &raw["body"]["statements"][field.traversal]["kind"]["Loop"];
        let raw_steps = raw_loop["statements"].as_array().ok_or(FLOW)?;
        let Some(l::StatementKind::Loop(body_loop)) = body
            .body
            .statements
            .get(field.traversal)
            .map(|row| &row.kind)
        else {
            return Err(FLOW.into());
        };
        if raw_steps.len() != body_loop.statements.len() || field.owner <= body.locals.arg_count {
            return Err(FLOW.into());
        }
        let mut locals = body
            .locals
            .locals
            .iter()
            .filter(|local| local.index == field.owner);
        let owner_type = locals.next().ok_or(FLOW)?.ty.get();
        let l::Type::Adt(owner) = owner_type else {
            return Err(FLOW.into());
        };
        if locals.next().is_some() || records.is_wire(owner_type) {
            return Err(FLOW.into());
        }
        let fields = nominal_fields(source, owner)?;
        let vector: l::Untagged<l::Type> =
            serde_json::from_value(fields.get(field.field).ok_or(FLOW)?["ty"].clone())
                .map_err(|_| FLOW)?;
        let element = records.vectors.element(vector.get())?.ok_or(FLOW)?;
        let l::Type::Adt(row) = element.get() else {
            return Err(FLOW.into());
        };
        if records.is_wire(element.get()) {
            return Err(FLOW.into());
        }
        let row_fields = nominal_fields(source, row)?;

        let mut lengths = vec![];
        let mut indices = vec![];
        for (position, statement) in body_loop.statements.iter().enumerate() {
            let l::StatementKind::Call(call) = &statement.kind else {
                continue;
            };
            if records.vectors.validate_len_call(call)? {
                lengths.push((position, call));
            }
            if records.vectors.validate_wire_index(call)? {
                indices.push((position, call));
            }
        }
        let [(length_position, length_call)] = lengths.as_slice() else {
            return Err(CONTROL.into());
        };
        let [(index_position, index_call)] = indices.as_slice() else {
            return Err(CONTROL.into());
        };
        let length_position = *length_position;
        let index_position = *index_position;
        let length_capture = length_position.checked_sub(1).ok_or(CONTROL)?;
        let index_capture = index_position.checked_sub(6).ok_or(CONTROL)?;
        let length_loan = only_receiver(length_call)?;
        let index_loan = only_receiver(index_call)?;
        for (position, receiver) in [(length_capture, length_loan), (index_capture, index_loan)] {
            let (dest, borrow) = loan_at(&body_loop.statements, position)?;
            length::check_borrow(borrow, records)?;
            let l::PlaceKind::Projection(base, l::Projection::Field(None, ordinal)) =
                &borrow.place.kind
            else {
                return Err(FLOW.into());
            };
            if local(base)? != field.owner
                || *ordinal != field.field
                || !wire_views::same_record(base.ty.get(), owner_type)
                || !wire_views::same_record(borrow.place.ty.get(), vector.get())
                || !shared(receiver.ty.get())
                    .is_some_and(|(_, ty)| wire_views::same_record(ty, vector.get()))
                || !same_local(dest, receiver, &body, count)
                || !matches!(position.checked_sub(1).and_then(|i|body_loop.statements.get(i)).map(|row| &row.kind),
                    Some(l::StatementKind::StorageLive(id)) if *id == local(receiver)?)
                || local_place_occurrences(&declaration.body, local(receiver)?) != 2
            {
                return Err(FLOW.into());
            }
        }
        for call in [*length_call, *index_call] {
            if !body_regions(call, count, 1) {
                return Err(FLOW.into());
            }
        }
        if !matches!(body_loop.statements.get(length_position+1).map(|row| &row.kind),
            Some(l::StatementKind::StorageDead(id)) if *id == local(length_loan)?)
        {
            return Err(FLOW.into());
        }
        let [_, l::Operand::Move(index_value)] = index_call.call.args.as_slice() else {
            return Err(CONTROL.into());
        };
        let counter = counter_cast(
            &body,
            &body_loop.statements,
            length_capture.checked_sub(4).ok_or(CONTROL)?,
        )?;
        let indexed = counter_cast(&body, &body_loop.statements, index_capture + 4)
            .map_err(|e| format!("private Vec index counter: {e}"))?;
        let length_result = local(&length_call.dest)?;
        if !is_lifetime(
            &body_loop.statements,
            length_capture.checked_sub(2),
            length_result,
        ) || !is_lifetime(
            &body_loop.statements,
            Some(index_capture + 1),
            indexed.destination,
        ) || !is_lifetime(
            &body_loop.statements,
            Some(index_capture + 2),
            indexed.temporary,
        ) || counter.source != indexed.source
            || local(index_value)? != indexed.destination
            || !matches!(index_value.ty.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="Usize")
            || !matches!(body_loop.statements.get(index_position+1).map(|row| &row.kind),
                Some(l::StatementKind::StorageDead(id)) if *id == indexed.destination)
            || !matches!(body_loop.statements.get(index_position+2).map(|row| &row.kind),
                Some(l::StatementKind::StorageDead(id)) if *id == local(index_loan)?)
        {
            return Err(CONTROL.into());
        }
        guard(
            &body_loop.statements,
            length_position,
            index_capture,
            counter.destination,
            local(&length_call.dest)?,
        )
        .map_err(|e| format!("private Vec guard: {e}"))?;

        let element_position = index_position + 3;
        let (alias, reborrow) = loan_at(&body_loop.statements, element_position)?;
        let result = &index_call.dest;
        exact_reborrow(&body, count, alias, reborrow, result, element.get())?;
        let alias_id = local(alias)?;
        let result_id = local(result)?;
        if !matches!(body_loop.statements.get(element_position+1).map(|row| &row.kind),
            Some(l::StatementKind::Borrowck(l::Borrowck::FakeRead(place))) if same_local(place, alias, &body, count))
            || !is_lifetime(
                &body_loop.statements,
                index_capture.checked_sub(2),
                result_id,
            )
            || !is_lifetime(
                &body_loop.statements,
                index_capture.checked_sub(3),
                alias_id,
            )
            || local_place_occurrences(&declaration.body, result_id) != 2
        {
            return Err(CONTROL.into());
        }

        let mut forwards = vec![];
        for (position, statement) in body_loop
            .statements
            .iter()
            .enumerate()
            .skip(element_position + 2)
        {
            if let l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow)) = &statement.kind
                && let l::PlaceKind::Projection(base, l::Projection::Deref) = &borrow.place.kind
                && local(base) == Ok(alias_id)
            {
                forwards.push((position, destination, borrow));
            }
        }
        let [(argument_position, forwarded, forwarded_borrow)] = forwards.as_slice() else {
            return Err(CONTROL.into());
        };
        let argument_position = *argument_position;
        let forwarded_id = local(forwarded)?;
        exact_reborrow(
            &body,
            count,
            forwarded,
            forwarded_borrow,
            alias,
            element.get(),
        )?;
        let (consumer_position, consumer_call) = body_loop
            .statements
            .iter()
            .enumerate()
            .skip(argument_position + 1)
            .find_map(|(position, statement)| match &statement.kind {
                l::StatementKind::Call(call) => Some((position, call)),
                _ => None,
            })
            .ok_or(CONTROL)?;
        let consumer = consumer_use(
            source,
            &body,
            count,
            row,
            forwarded,
            site(raw_steps, consumer_position)?,
            consumer_call,
        )
        .map_err(|e| format!("private Vec consumer: {e}"))?;

        if BTreeSet::from([
            field.owner,
            local(length_loan)?,
            local(index_loan)?,
            result_id,
            alias_id,
            forwarded_id,
        ])
        .len()
            != 6
            || local_place_occurrences(&declaration.body, forwarded_id) != 2
            || normal_mentions(raw_loop, field.owner) != 2
            || has_owner_marker(&body_loop.statements, field.owner)
        {
            return Err(CONTROL.into());
        }
        let allowed = ScopedElement {
            body: &body,
            count,
            alias,
            element: row,
            fields: row_fields,
            protected: [field.owner, result_id, alias_id, forwarded_id],
        };
        let forward_storage = argument_position.checked_sub(1).ok_or(CONTROL)?;
        if !matches!(body_loop.statements.get(forward_storage).map(|s| &s.kind),
            Some(l::StatementKind::StorageLive(id)) if *id==forwarded_id)
        {
            return Err(CONTROL.into());
        }
        let reads = allowed
            .observations(
                body_loop
                    .statements
                    .get(element_position + 2..forward_storage)
                    .ok_or(CONTROL)?,
            )
            .map_err(|e| format!("private Vec row observations: {e}"))?;
        if local_place_occurrences(&declaration.body, alias_id) != 3 + reads {
            return Err(CONTROL.into());
        }
        allowed
            .observations(&body_loop.statements[argument_position + 1..consumer_position])
            .map_err(|e| format!("private Vec forwarded row window: {e}"))?;
        retire(
            &body_loop.statements[consumer_position + 1..],
            &allowed.protected[1..],
        )
        .map_err(|e| format!("private Vec row retirement: {e}"))?;

        let releases = Releases::identify_records(source, records, &BTreeSet::from([owner.id]));
        let panic = records.vectors.panic_in_cleanup.ok_or(CLEANUP)?;
        let mut expected_ends = None;
        for position in [length_position, index_position, consumer_position] {
            let (drop, ends) = cleanup(
                &raw_steps[position]["kind"]["Call"]["on_unwind"],
                field.owner,
                count,
                panic,
                &body,
            )?;
            if !releases.accepts(owner, &drop["fn_ptr"], &drop["kind"], count)?
                || expected_ends
                    .as_ref()
                    .is_some_and(|original| *original != ends)
            {
                return Err(CLEANUP.into());
            }
            expected_ends = Some(ends);
        }
        if !checked_consumer(consumer) {
            return Err(
                "private Vec observation requires a checked readonly nonescaping callee".into(),
            );
        }
        let site_at = |position| site(raw_steps, position);
        Ok(Self {
            raw: &declaration.body,
            field,
            owner_type: owner.id,
            length_result,
            index_value: indexed.destination,
            forwarded: forwarded_id,
            length_capture: site_at(length_capture)?,
            length: site_at(length_position)?,
            index_capture: site_at(index_capture)?,
            index: site_at(index_position)?,
            element_view: site_at(element_position)?,
            argument_view: site_at(argument_position)?,
            consumer,
            vector_loans: [local(length_loan)?, local(index_loan)?],
            element_values: [result_id, alias_id],
        })
    }
}

fn site(rows: &[Value], position: usize) -> Result<Site> {
    Ok(Site {
        position,
        statement_id: rows.get(position).ok_or(FLOW)?["id"]
            .as_u64()
            .and_then(|id| id.try_into().ok())
            .ok_or(FLOW)?,
    })
}

fn local(place: &l::Place) -> Result<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err(FLOW.into()),
    }
}

fn only_receiver(call: &l::CallStatement) -> Result<&l::Place> {
    match call.call.args.first() {
        Some(l::Operand::Move(place)) => Ok(place),
        _ => Err(FLOW.into()),
    }
}

fn loan_at(rows: &[l::Statement], position: usize) -> Result<(&l::Place, &l::Borrow)> {
    match rows.get(position).map(|r| &r.kind) {
        Some(l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))) => {
            Ok((destination, borrow))
        }
        _ => Err(FLOW.into()),
    }
}

fn nominal_fields<'source>(source: &'source l::Source, adt: &l::Adt) -> Result<&'source [Value]> {
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|source| source.def_id == adt.id);
    let declaration = declarations.next().ok_or(FLOW)?;
    if adt.builtin.is_some()
        || adt.generics.values().any(|v| !v.is_empty())
        || declarations.next().is_some()
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || declaration.generics.values().any(|v| !v.is_empty())
    {
        return Err(FLOW.into());
    }
    declaration.kind["Struct"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| FLOW.into())
}

fn shared(ty: &l::Type) -> Option<(&Value, &l::Type)> {
    let l::Type::Ref(region, referent, l::Mutability::Shared) = ty else {
        return None;
    };
    Some((region, referent.get()))
}

fn same_local(left: &l::Place, right: &l::Place, body: &l::StructuredBody, count: u64) -> bool {
    let Ok(id) = local(left) else {
        return false;
    };
    if local(right) != Ok(id) || id <= body.locals.arg_count {
        return false;
    }
    let (Some((left_region, left_type)), Some((right_region, right_type))) =
        (shared(left.ty.get()), shared(right.ty.get()))
    else {
        return false;
    };
    let mut slots = body.locals.locals.iter().filter(|s| s.index == id);
    let Some((decl_region, decl_type)) = slots.next().and_then(|s| shared(s.ty.get())) else {
        return false;
    };
    slots.next().is_none()
        && left_region == right_region
        && left_region == decl_region
        && wire_views::body_region(left_region, count)
        && wire_views::same_record(left_type, right_type)
        && wire_views::same_record(left_type, decl_type)
}

fn exact_reborrow(
    body: &l::StructuredBody,
    count: u64,
    destination: &l::Place,
    borrow: &l::Borrow,
    source: &l::Place,
    referent: &l::Type,
) -> Result<()> {
    wire_views::check_borrow(borrow)?;
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &borrow.place.kind else {
        return Err(FLOW.into());
    };
    if !same_local(base, source, body, count)
        || !same_local(destination, destination, body, count)
        || !wire_views::same_record(borrow.place.ty.get(), referent)
        || !shared(destination.ty.get())
            .is_some_and(|(_, ty)| wire_views::same_record(ty, referent))
        || !shared(source.ty.get()).is_some_and(|(_, ty)| wire_views::same_record(ty, referent))
    {
        return Err(FLOW.into());
    }
    Ok(())
}

fn body_regions(call: &l::CallStatement, count: u64, arity: usize) -> bool {
    let l::Function::Regular(reference) = &call.call.func;
    reference.generics.get("regions").is_some_and(|regions| {
        regions.len() == arity && regions.iter().all(|r| wire_views::body_region(r, count))
    })
}

fn in_scope_regions(call: &l::CallStatement, count: u64, arity: usize) -> bool {
    let l::Function::Regular(reference) = &call.call.func;
    reference.generics.len() == 4
        && ["types", "const_generics", "trait_refs"]
            .iter()
            .all(|k| reference.generics.get(*k).is_some_and(Vec::is_empty))
        && body_regions(call, count, arity)
        && call.call.safety == "Inherit"
}

struct Cast {
    source: l::Id,
    destination: l::Id,
    temporary: l::Id,
}

fn is_lifetime(rows: &[l::Statement], position: Option<usize>, id: l::Id) -> bool {
    position
        .and_then(|at| rows.get(at))
        .is_some_and(|row| matches!(row.kind, l::StatementKind::StorageLive(local) if local == id))
}

fn counter_cast(body: &l::StructuredBody, rows: &[l::Statement], position: usize) -> Result<Cast> {
    let before = position.checked_sub(1).ok_or(CONTROL)?;
    let Some([a, b, c]) = rows.get(before..position + 2) else {
        return Err(CONTROL.into());
    };
    let l::StatementKind::Assign(word, l::Rvalue::Use(l::Operand::Copy(input, _), mode)) = &a.kind
    else {
        return Err(CONTROL.into());
    };
    let l::StatementKind::Assign(
        destination,
        l::Rvalue::UnaryOp(l::UnaryOp::Cast(target), l::Operand::Move(source)),
    ) = &b.kind
    else {
        return Err(CONTROL.into());
    };
    let word_id = local(word)?;
    let word_width = |place: &l::Type| matches!(place,l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="U32");
    let size_width = |place: &l::Type| matches!(place,l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="Usize");
    let matches_slot = |id, pred: fn(&l::Type) -> bool| {
        body.locals
            .locals
            .iter()
            .find(|s| s.index == id)
            .is_some_and(|s| pred(s.ty.get()))
    };
    if mode != "Yes"
        || word_id != local(source)?
        || !word_width(word.ty.get())
        || !word_width(input.ty.get())
        || !word_width(source.ty.get())
        || !size_width(target)
        || !size_width(destination.ty.get())
        || !matches_slot(local(input)?, word_width)
        || !matches_slot(word_id, word_width)
        || !matches_slot(local(destination)?, size_width)
        || !matches!(c.kind,l::StatementKind::StorageDead(id) if id==word_id)
    {
        return Err(CONTROL.into());
    }
    Ok(Cast {
        source: local(input)?,
        destination: local(destination)?,
        temporary: word_id,
    })
}

fn guard(
    rows: &[l::Statement],
    length: usize,
    index_capture: usize,
    bound: l::Id,
    len: l::Id,
) -> Result<()> {
    let Some(guard_rows) = rows.get(length + 2..index_capture) else {
        return Err(CONTROL.into());
    };
    let Some((comparison, rest)) = guard_rows.split_first() else {
        return Err(CONTROL.into());
    };
    let l::StatementKind::Assign(
        condition,
        l::Rvalue::BinaryOp(l::BinaryOp::Lt, l::Operand::Move(left), l::Operand::Move(right)),
    ) = &comparison.kind
    else {
        return Err(CONTROL.into());
    };
    let Some((switch, markers)) = rest.split_first() else {
        return Err(CONTROL.into());
    };
    let l::StatementKind::Switch(switch) = &switch.kind else {
        return Err(CONTROL.into());
    };
    let l::Scrutinee::Value(l::Operand::Move(tested)) = &switch.data.scrutinee else {
        return Err(CONTROL.into());
    };
    let Some([(tag, on_false)]) = Some(switch.data.branches.as_slice()) else {
        return Err(CONTROL.into());
    };
    let Some(on_true) = switch.data.fallback else {
        return Err(CONTROL.into());
    };
    if local(left)? != bound
        || local(right)? != len
        || local(tested)? != local(condition)?
        || !matches!(left.ty.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="Usize")
        || !matches!(right.ty.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="Usize")
        || !matches!(tested.ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || !matches!(condition.ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || !matches!(tag.get().kind, l::ConstantKind::Bool(false))
        || !matches!(tag.get().ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || switch.branches.len() != 2
        || *on_false == on_true
        || !matches!(switch.branches.get(*on_false).map(|b| b.statements.as_slice()),Some([only])
            if matches!(only.kind,l::StatementKind::Break(0)))
        || switch
            .branches
            .get(on_true)
            .is_none_or(|branch| !branch.statements.is_empty())
        || markers.iter().any(|s| {
            !matches!(
                s.kind,
                l::StatementKind::StorageLive(_) | l::StatementKind::StorageDead(_)
            )
        })
    {
        return Err(CONTROL.into());
    }
    Ok(())
}

fn consumer_use(
    source: &l::Source,
    body: &l::StructuredBody,
    count: u64,
    row: &l::Adt,
    forwarded: &l::Place,
    site: Site,
    call: &l::CallStatement,
) -> Result<ReadonlyUse> {
    let forwarded_id = local(forwarded)?;
    let mut uses = call
        .call
        .args
        .iter()
        .enumerate()
        .filter_map(|(index, operand)| match operand {
            l::Operand::Move(place) if same_local(place, forwarded, body, count) => Some(index),
            _ => None,
        });
    let argument = uses.next().ok_or(CONTROL)?;
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(callee) = reference.kind;
    let mut definitions = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == callee);
    let declaration = definitions.next().ok_or(CONTROL)?;
    let signature: l::Signature =
        serde_json::from_value(declaration.signature.clone()).map_err(|_| CONTROL)?;
    let l::Type::Ref(region, source_element, l::Mutability::Shared) =
        signature.inputs.get(argument).ok_or(CONTROL)?.get()
    else {
        return Err(CONTROL.into());
    };
    let binder_count = declaration.generics.get("regions").map_or(0, Vec::len);
    let binder = region
        .pointer("/Var/Free")
        .and_then(Value::as_u64)
        .ok_or(CONTROL)?;
    if uses.next().is_some()
        || definitions.next().is_some()
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.src != "Normal"
        || !declaration.body["Structured"].is_object()
        || declaration.signature["abi"] != "Rust"
        || declaration.signature["is_unsafe"] != false
        || signature.is_variadic
        || declaration
            .generics
            .iter()
            .any(|(k, v)| k != "regions" && !v.is_empty())
        || call.call.args.len() != signature.inputs.len()
        || !matches!(source_element.get(), l::Type::Adt(adt) if adt==row)
        || binder >= binder_count as u64
        || *region != json!({"Var":{"Free":binder}})
        || matches!(signature.output.get(), l::Type::Ref(..))
        || !in_scope_regions(call, count, binder_count)
        || local(&call.dest)? == forwarded_id
    {
        return Err(CONTROL.into());
    }
    Ok(ReadonlyUse {
        call: site,
        callee,
        argument,
        element: row.id,
    })
}

fn has_owner_marker(rows: &[l::Statement], owner: l::Id) -> bool {
    rows.iter().any(|row| match &row.kind {
        l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => *id == owner,
        l::StatementKind::Switch(switch) => switch
            .branches
            .iter()
            .any(|b| has_owner_marker(&b.statements, owner)),
        l::StatementKind::Loop(body) => has_owner_marker(&body.statements, owner),
        _ => false,
    })
}

fn normal_mentions(raw: &Value, owner: l::Id) -> usize {
    match raw {
        Value::Object(object) => {
            usize::from(object.len() == 1 && object.get("Local") == Some(&json!(owner)))
                + object
                    .iter()
                    .filter(|(key, _)| key.as_str() != "on_unwind")
                    .map(|(_, value)| normal_mentions(value, owner))
                    .sum::<usize>()
        }
        Value::Array(values) => values
            .iter()
            .map(|value| normal_mentions(value, owner))
            .sum(),
        _ => 0,
    }
}

struct ScopedElement<'a> {
    body: &'a l::StructuredBody,
    count: u64,
    alias: &'a l::Place,
    element: &'a l::Adt,
    fields: &'a [Value],
    protected: [l::Id; 4],
}

impl ScopedElement<'_> {
    fn observations(&self, statements: &[l::Statement]) -> Result<usize> {
        let mut reads = 0;
        for statement in statements {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if !self.protected.contains(id) => {}
                l::StatementKind::Assign(destination, value)
                    if local(destination).is_ok_and(|id| !self.protected.contains(&id))
                        && matches!(
                            value,
                            l::Rvalue::Use(..)
                                | l::Rvalue::UnaryOp(..)
                                | l::Rvalue::BinaryOp(
                                    l::BinaryOp::Eq
                                        | l::BinaryOp::Ne
                                        | l::BinaryOp::Lt
                                        | l::BinaryOp::Le
                                        | l::BinaryOp::Gt
                                        | l::BinaryOp::Ge,
                                    ..
                                )
                        ) =>
                {
                    if let l::Rvalue::Use(l::Operand::Copy(place, _), mode) = value
                        && let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) =
                            &place.kind
                        && let l::PlaceKind::Projection(alias, l::Projection::Deref) = &base.kind
                        && local(alias) == local(self.alias)
                    {
                        let ty = crate::scalar_core::ty(place.ty.get())?;
                        if mode != "Yes"
                            || !same_local(alias, self.alias, self.body, self.count)
                            || !matches!(base.ty.get(),l::Type::Adt(adt) if adt==self.element)
                            || !matches!(
                                ty,
                                core_ir::Type::UInt(core_ir::UInt::U32) | core_ir::Type::Bool
                            )
                            || crate::scalar_core::ty(destination.ty.get())? != ty
                            || self
                                .fields
                                .get(*field)
                                .and_then(|f| {
                                    serde_json::from_value::<l::Untagged<l::Type>>(f["ty"].clone())
                                        .ok()
                                })
                                .is_none_or(|field| crate::scalar_core::ty(field.get()) != Ok(ty))
                        {
                            return Err(CONTROL.into());
                        }
                        reads += 1;
                    }
                }
                l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))
                    if local(destination).is_ok_and(|id| !self.protected.contains(&id)) =>
                {
                    // Another readonly argument may be prepared alongside the
                    // indexed row. The original occurrence inventory below
                    // excludes any of our protected owners or aliases here.
                    wire_views::check_borrow(borrow)?;
                }
                l::StatementKind::PlaceMention(_)
                | l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        reads += self.observations(&branch.statements)?;
                    }
                }
                _ => return Err(CONTROL.into()),
            }
        }
        Ok(reads)
    }
}

fn retire(rows: &[l::Statement], protected: &[l::Id]) -> Result<()> {
    let mut active: BTreeSet<_> = protected.iter().copied().collect();
    let Some((last, steps)) = rows.split_last() else {
        return Err(CONTROL.into());
    };
    if !matches!(last.kind, l::StatementKind::Continue(0)) {
        return Err(CONTROL.into());
    }
    for statement in steps {
        match statement.kind {
            l::StatementKind::StorageDead(id) if protected.contains(&id) => {
                if !active.remove(&id) {
                    return Err(CONTROL.into());
                }
            }
            l::StatementKind::StorageLive(id) if protected.contains(&id) => {
                return Err(CONTROL.into());
            }
            l::StatementKind::Assign(..)
            | l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_) => {}
            _ => return Err(CONTROL.into()),
        }
    }
    if !active.is_empty() {
        return Err(CONTROL.into());
    }
    Ok(())
}

fn cleanup<'a>(
    raw: &'a Value,
    owner: l::Id,
    count: u64,
    panic: l::Id,
    body: &l::StructuredBody,
) -> Result<(&'a Value, Vec<l::Id>)> {
    let (first, tail) = raw["statements"]
        .as_array()
        .and_then(|v| v.split_first())
        .ok_or(CLEANUP)?;
    let drop = &first["kind"]["Drop"];
    let (outer_end, lifetimes) = tail.split_last().ok_or(CLEANUP)?;
    let ends = lifetimes
        .iter()
        .map(|row| {
            let kind = &row["kind"];
            let id: l::Id = kind["StorageDead"]
                .as_u64()
                .and_then(|n| n.try_into().ok())
                .ok_or(CLEANUP)?;
            if !kind.as_object().is_some_and(|fields| fields.len() == 1)
                || id == owner
                || id == 0
                || !body.locals.locals.iter().any(|local| local.index == id)
            {
                return Err(CLEANUP.into());
            }
            Ok(id)
        })
        .collect::<Result<Vec<_>>>()?;
    let (terminated, nested) = drop["on_unwind"]["statements"]
        .as_array()
        .and_then(|r| r.split_last())
        .ok_or(CLEANUP)?;
    if drop["place"]["kind"] != json!({"Local":owner})
        || !matches!(drop["fn_ptr"]["generics"]["regions"].as_array().map(Vec::as_slice),Some([region])
            if wire_views::body_region(region,count))
        || outer_end["kind"] != "UnwindResume"
        || terminated["kind"]
            != json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{
                "regions":[],"types":[],"const_generics":[],"trait_refs":[]
            }}]})
        || nested
            .iter()
            .map(|r| &r["kind"])
            .ne(lifetimes.iter().map(|r| &r["kind"]))
        || ends.iter().copied().collect::<BTreeSet<_>>().len() != ends.len()
        || !(1..=body.locals.arg_count).rev().eq(ends
            .iter()
            .copied()
            .filter(|id| *id <= body.locals.arg_count))
    {
        return Err(CLEANUP.into());
    }
    Ok((drop, ends))
}

pub(super) struct Binding<'body> {
    pub(super) input: (l::Id, usize),
    pub(super) vectors: [l::Id; 2],
    pub(super) elements: [l::Id; 2],
    pub(super) captures: [&'body l::Borrow; 2],
    pub(super) view: &'body l::Borrow,
    pub(super) forward: &'body l::Borrow,
    pub(super) length: &'body l::CallStatement,
    pub(super) index: &'body l::CallStatement,
    pub(super) consumer: &'body l::CallStatement,
}

impl Witness<'_> {
    pub(crate) fn uses(&self, local: l::Id) -> usize {
        local_place_occurrences(self.raw, local)
    }

    /// Bind only the typed decode of the same original body.
    pub(crate) fn bind<'body>(
        &self,
        body: &'body l::StructuredBody,
        raw: &Value,
    ) -> Result<super::bounded_map::observations::Bound<'body>> {
        if !ptr::eq(self.raw, raw) {
            return Err(FLOW.into());
        }
        let Some(l::StatementKind::Loop(block)) = body
            .body
            .statements
            .get(self.field.traversal)
            .map(|s| &s.kind)
        else {
            return Err(FLOW.into());
        };
        let call = |site: Site| match block.statements.get(site.position).map(|s| &s.kind) {
            Some(l::StatementKind::Call(call)) => Ok(call),
            _ => Err(FLOW.to_owned()),
        };
        let capture =
            |site: Site| loan_at(&block.statements, site.position).map(|(_, borrow)| borrow);
        Ok(super::bounded_map::observations::Bound::owned_projection(
            Binding {
                input: (self.field.owner, self.field.field),
                vectors: self.vector_loans,
                elements: self.element_values,
                captures: [capture(self.length_capture)?, capture(self.index_capture)?],
                view: capture(self.element_view)?,
                forward: capture(self.argument_view)?,
                length: call(self.length)?,
                index: call(self.index)?,
                consumer: call(self.consumer.call)?,
            },
        ))
    }
}

#[cfg(test)]
mod tests;
