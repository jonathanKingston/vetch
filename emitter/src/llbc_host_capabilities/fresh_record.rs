//! Source-only check for a promoted key and a scoped shared borrow of a fresh
//! owned result at one resolved host write. Branch admission, producer
//! lowering, and host conversion remain independent.

use super::{ResolvedCapability, Result, Schemas, l};
use crate::scalar_core::{RecordContext, owned_text, promoted_str, vectors, wire_drop::Releases};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) use crate::scalar_core::fresh_host_records::Witness;

struct Scope<'a> {
    source: &'a l::Source,
    raw: &'a Value,
    locals: BTreeMap<l::Id, &'a l::Type>,
    args: usize,
    bound: u64,
}

impl Scope<'_> {
    fn check(&self, place: &l::Place) -> Result<l::Id> {
        let wrong = || "fresh host write local identity or type mismatch".to_owned();
        let id = local(place).ok_or_else(wrong)?;
        if !self
            .locals
            .get(&id)
            .is_some_and(|expected| same_type(expected, place.ty.get()))
        {
            return Err(wrong());
        }
        Ok(id)
    }

    fn is_temporary(&self, id: l::Id) -> bool {
        id > self.args
    }

    fn check_scope(&self, prefix: &[l::Statement], id: l::Id, places: usize) -> Result<()> {
        if !self.is_temporary(id)
            || !prefix.iter().any(|statement| {
                matches!(
                statement.kind, l::StatementKind::StorageLive(live) if live == id)
            })
            || occurrences(self.raw, "Local", id) != places
            || occurrences(self.raw, "StorageLive", id) != 1
            || occurrences(self.raw, "StorageDead", id) != 1
        {
            return Err("fresh host write local escapes or does not have a unique scope".into());
        }
        Ok(())
    }
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn same_type(left: &l::Type, right: &l::Type) -> bool {
    match (left, right) {
        (l::Type::Adt(a), l::Type::Adt(b)) => a == b,
        (
            l::Type::Ref(a, inner_a, l::Mutability::Shared),
            l::Type::Ref(b, inner_b, l::Mutability::Shared),
        ) => a == b && same_type(inner_a.get(), inner_b.get()),
        (
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(a))),
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(b))),
        ) => a == b,
        _ => false,
    }
}

fn shared(ty: &l::Type) -> Option<(&Value, &l::Adt)> {
    match ty {
        l::Type::Ref(region, inner, l::Mutability::Shared) => match inner.get() {
            l::Type::Adt(adt) => Some((region, adt)),
            _ => None,
        },
        _ => None,
    }
}

fn owned(ty: &l::Type) -> Option<&l::Adt> {
    match ty {
        l::Type::Adt(adt) => Some(adt),
        _ => None,
    }
}

fn body_region(value: &Value, count: u64) -> bool {
    value.as_object().is_some_and(|object| object.len() == 1)
        && value["Body"].as_u64().is_some_and(|index| index < count)
}

fn close_arguments(statements: &[l::Statement], count: usize) -> bool {
    let Some((last, prefix)) = statements.split_last() else {
        return false;
    };
    prefix.len() == count
        && prefix.iter().zip((1..=count).rev()).all(|(statement, id)|
            matches!(statement.kind, l::StatementKind::StorageDead(retired) if retired == id))
        && matches!(last.kind, l::StatementKind::UnwindResume)
}

fn occurrences(raw: &Value, key: &str, id: l::Id) -> usize {
    match raw {
        Value::Object(fields) => {
            usize::from(
                fields.len() == 1 && fields.get(key).and_then(Value::as_u64) == Some(id as u64),
            ) + fields
                .values()
                .map(|value| occurrences(value, key, id))
                .sum::<usize>()
        }
        Value::Array(values) => values.iter().map(|value| occurrences(value, key, id)).sum(),
        _ => 0,
    }
}

fn original_id(statement: &Value) -> Result<l::Id> {
    statement["id"]
        .as_u64()
        .and_then(|id| id.try_into().ok())
        .ok_or("fresh host write requires original statement identities".into())
}

fn find_block<'a>(block: &'a Value, statement: l::Id, matches: &mut Vec<(&'a Value, usize)>) {
    if let Some(statements) = block["statements"].as_array() {
        for (position, raw) in statements.iter().enumerate() {
            if raw["id"] == statement {
                matches.push((block, position));
            }
            // Loop-carried ownership is deliberately outside this witness.
            if let Some(branches) = raw["kind"]["Switch"]["branches"].as_array() {
                for branch in branches {
                    find_block(branch, statement, matches);
                }
            }
        }
    }
}

fn function(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    let mut functions = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == id);
    let declaration = functions
        .next()
        .ok_or("fresh host write unknown function")?;
    if functions.next().is_some() || !declaration.item_meta.is_local {
        return Err("fresh host write requires a unique local declaration".into());
    }
    Ok(declaration)
}

fn signature(decl: &l::Declaration) -> Result<l::Signature> {
    let header: l::Signature = serde_json::from_value(decl.signature.clone())
        .map_err(|_| "fresh host write malformed function signature")?;
    if header.is_unsafe != false
        || header.abi != "Rust"
        || header.is_variadic
        || decl
            .signature
            .as_object()
            .is_none_or(|fields| fields.len() != 5)
    {
        return Err("fresh host write requires a safe nonvariadic Rust signature".into());
    }
    Ok(header)
}

fn regions(declaration: &l::Declaration, count: usize) -> bool {
    declaration.generics.len() == 6
        && [
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|key| declaration.generics.get(*key).is_some_and(Vec::is_empty))
        && declaration.generics.get("regions").is_some_and(|regions| {
            regions.len() == count
                && regions.iter().enumerate().all(|(index, region)| {
                    *region
                        == json!({"index":index,"name":null,"variance":"Covariant",
                    "mutability":"Unknown","late_bound":true})
                })
        })
}

fn target(call: &l::CallStatement, count: usize, bound: u64) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    if call.call.safety != "Inherit"
        || reference.generics.len() != 4
        || !["types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| reference.generics.get(*key).is_some_and(Vec::is_empty))
        || reference.generics.get("regions").is_none_or(|regions| {
            regions.len() != count || regions.iter().any(|region| !body_region(region, bound))
        })
    {
        return Err("fresh host write call requires exact body region instantiation".into());
    }
    Ok(id)
}

fn unit(ty: &l::Type) -> Option<&l::Adt> {
    owned(ty).filter(|adt| {
        adt.builtin.as_deref() == Some("Tuple")
            && adt.generics.len() == 4
            && ["regions", "types", "const_generics", "trait_refs"]
                .iter()
                .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
    })
}

fn approved_signature<'a>(
    source: &'a l::Source,
    call: &l::CallStatement,
    approved: &ResolvedCapability,
    bound: u64,
) -> Result<(l::Signature, &'a l::Declaration)> {
    let wrong = || "fresh host write requires its authorized readonly record capability".to_owned();
    let [key, value] = approved.parameters.as_slice() else {
        return Err(wrong());
    };
    if !key.borrowed
        || key.contract != "text"
        || !value.borrowed
        || !value.contract.starts_with('{')
        || approved.result.borrowed
        || approved.result.contract != "unit"
        || approved.readonly_regions != 2
    {
        return Err(wrong());
    }
    let host = target(call, 2, bound)?;
    if host != approved.declaration {
        return Err(wrong());
    }
    let declaration = function(source, host)?;
    let header = signature(declaration)?;
    let [key_ref, record_ref] = header.inputs.as_slice() else {
        return Err(wrong());
    };
    let (Some((key_region, key_adt)), Some((record_region, record_adt)), Some(result)) = (
        shared(key_ref.get()),
        shared(record_ref.get()),
        unit(header.output.get()),
    ) else {
        return Err(wrong());
    };
    if !declaration.item_meta.is_extern
        || declaration.src != "Normal"
        || declaration.body != json!({"Extern":{"symbol":approved.symbol,"definition":"Unlinked"}})
        || !regions(declaration, 2)
        || *key_region != json!({"Var":{"Free":0}})
        || *record_region != json!({"Var":{"Free":1}})
        || key_adt.builtin.as_deref() != Some("Str")
        || !key.nominal_types.contains(&key_adt.id)
        || record_adt.builtin.is_some()
        || !value.nominal_types.contains(&record_adt.id)
        || !approved.result.nominal_types.contains(&result.id)
        || unit(call.dest.ty.get()) != Some(result)
    {
        return Err(wrong());
    }
    let mut types = BTreeMap::new();
    for nominal in source.translated.type_decls.iter().flatten() {
        if types.insert(nominal.def_id, nominal).is_some() {
            return Err(wrong());
        }
    }
    let schemas = Schemas {
        types,
        strings: owned_text::Intrinsics::identify(source)?,
        vectors: vectors::Intrinsics::identify(source)?,
    };
    let sig = &declaration.signature;
    let key_schema = schemas.witness(key_ref.get(), &sig["inputs"][0], 2, true)?;
    let record_schema = schemas.witness(record_ref.get(), &sig["inputs"][1], 2, true)?;
    let result_schema = schemas.witness(header.output.get(), &sig["output"], 2, false)?;
    if key_schema != *key || record_schema != *value || result_schema != approved.result {
        return Err(wrong());
    }
    Ok((header, declaration))
}

fn prepared_input<'a>(
    statement: &'a l::Statement,
    operand: &l::Place,
) -> Result<(&'a l::Place, &'a l::Borrow)> {
    let l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) = &statement.kind else {
        return Err("fresh host write requires its original loan assignment".into());
    };
    if local(dest).is_none()
        || local(dest) != local(operand)
        || !same_type(dest.ty.get(), operand.ty.get())
        || !matches!(borrow.kind, l::BorrowKind::Shared)
    {
        return Err("fresh host write requires the exact immutable loan assignment".into());
    }
    Ok((dest, borrow))
}

fn unit_metadata(borrow: &l::Borrow, expected: &l::Adt) -> Result<()> {
    crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(borrow.ptr_metadata["Const"]["Untagged"]["ty"].clone())
            .map_err(|_| "fresh host write requires canonical unit metadata")?;
    if unit(ty.get()) != Some(expected) {
        return Err("fresh host write requires canonical unit metadata".into());
    }
    Ok(())
}

fn check_key(
    scope: &Scope<'_>,
    prefix: &[l::Statement],
    moved_key: &l::Place,
    declared: &l::Adt,
    records: &RecordContext<'_>,
) -> Result<(l::Id, l::Id)> {
    let wrong = || "fresh host write requires a local promoted key and scoped reborrow".to_owned();
    let key = scope.check(moved_key)?;
    let Some((region, adt)) = shared(moved_key.ty.get()) else {
        return Err(wrong());
    };
    if adt != declared || !body_region(region, scope.bound) {
        return Err(wrong());
    }
    let position = prefix
        .iter()
        .position(|stmt| {
            matches!(&stmt.kind,l::StatementKind::Assign(dest, _)
        if local(dest)==Some(key))
        })
        .ok_or_else(wrong)?;
    let (_, reborrow) = prepared_input(&prefix[position], moved_key)?;
    let base = promoted_str::reborrow(reborrow)?;
    let id = scope.check(base)?;
    let Some((base_region, base_adt)) = shared(base.ty.get()) else {
        return Err(wrong());
    };
    if base_region == region || !body_region(base_region, scope.bound) || base_adt != adt {
        return Err(wrong());
    }
    let previous = position.checked_sub(1).ok_or_else(wrong)?;
    let (_, literal) = prepared_input(&prefix[previous], base)?;
    let _: &str = promoted_str::literal(literal, records)?;
    // The reborrow reads both the original address and its length metadata.
    scope.check_scope(&prefix[..previous], id, 3)?;
    scope.check_scope(&prefix[..previous], key, 2)?;
    Ok((key, id))
}

fn check_producer(
    scope: &Scope<'_>,
    call: &l::CallStatement,
    retired: &l::Statement,
    owner: l::Id,
    record: &l::Adt,
) -> Result<l::Id> {
    let wrong = || "fresh host write requires a by-value producer in a vacant local".to_owned();
    let [l::Operand::Move(input)] = call.call.args.as_slice() else {
        return Err(wrong());
    };
    let argument = scope.check(input)?;
    if scope.check(&call.dest)? != owner
        || owned(call.dest.ty.get()) != Some(record)
        || !scope.is_temporary(argument)
        || argument == owner
        || !matches!(retired.kind,l::StatementKind::StorageDead(id) if id==argument)
        || !close_arguments(&call.on_unwind.statements, scope.args)
    {
        return Err(wrong());
    }
    let region_count = usize::from(shared(input.ty.get()).is_some());
    let producer = target(call, region_count, scope.bound)?;
    let declaration = function(scope.source, producer)?;
    let header = signature(declaration)?;
    let [expected] = header.inputs.as_slice() else {
        return Err(wrong());
    };
    let typed = if let (Some((binder, nominal)), Some((region, instantiation))) =
        (shared(expected.get()), shared(input.ty.get()))
    {
        *binder == json!({"Var":{"Free":0}})
            && body_region(region, scope.bound)
            && nominal == instantiation
            && nominal.builtin.is_none()
            && nominal != record
    } else {
        matches!(expected.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width=="U32")
            && same_type(expected.get(), input.ty.get())
    };
    if declaration.item_meta.is_extern
        || declaration.body.get("Structured").is_none()
        || !regions(declaration, region_count)
        || !typed
        || owned(header.output.get()) != Some(record)
    {
        return Err(wrong());
    }
    Ok(producer)
}

fn checked_drop<'a>(
    scope: &Scope<'_>,
    statement: &'a l::Statement,
    owner: l::Id,
    record: &l::Adt,
    releases: &Releases,
) -> Result<(l::Id, &'a Value)> {
    let wrong = || "fresh host write requires the exact generated owner release".to_owned();
    let l::StatementKind::Drop {
        place,
        fn_ptr,
        kind,
        on_unwind,
    } = &statement.kind
    else {
        return Err(wrong());
    };
    if scope.check(place)? != owner
        || owned(place.ty.get()) != Some(record)
        || !releases.accepts(record, fn_ptr, kind, scope.bound)?
    {
        return Err(wrong());
    }
    let glue = fn_ptr["kind"]["Fun"]
        .as_u64()
        .and_then(|id| id.try_into().ok())
        .ok_or_else(wrong)?;
    Ok((glue, on_unwind))
}

pub(crate) fn check(
    source: &l::Source,
    caller: &l::Declaration,
    original_call: l::Id,
    approved: &ResolvedCapability,
    records: &RecordContext<'_>,
) -> Result<Witness> {
    use l::StatementKind::{Call, StorageDead};
    let wrong = || "fresh host write requires its original scoped owner and host call".to_owned();
    if source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.has_errors
    {
        return Err(wrong());
    }
    let caller_signature = signature(caller)?;
    let raw = caller.body.get("Structured").ok_or_else(wrong)?;
    let locals: l::Locals = serde_json::from_value(raw["locals"].clone()).map_err(|_| wrong())?;
    let bound = raw["bound_body_regions"].as_u64().ok_or_else(wrong)?;
    let mut scope = Scope {
        source,
        raw,
        args: locals.arg_count,
        bound,
        locals: BTreeMap::new(),
    };
    for var in &locals.locals {
        if scope.locals.insert(var.index, var.ty.get()).is_some() {
            return Err(wrong());
        }
    }

    if caller_signature.inputs.len() != scope.args
        || (0..=scope.args).any(|id| !scope.locals.contains_key(&id))
    {
        return Err("fresh host write caller argument inventory mismatch".into());
    }

    let mut candidates = Vec::new();
    find_block(&raw["body"], original_call, &mut candidates);
    let [(selected, position)] = candidates.as_slice() else {
        return Err(wrong());
    };
    let typed: l::Block = serde_json::from_value((*selected).clone()).map_err(|_| wrong())?;
    let original = selected["statements"].as_array().ok_or_else(wrong)?;
    let start = position.checked_sub(4).ok_or_else(wrong)?;
    let [
        l::Statement {
            kind: Call(producer),
        },
        retired,
        borrow_statement,
        reborrow_statement,
        l::Statement {
            kind: Call(host_call),
        },
        l::Statement {
            kind: StorageDead(forward_end),
        },
        l::Statement {
            kind: StorageDead(key_end),
        },
        normal_drop,
        after @ ..,
    ] = &typed.statements[start..]
    else {
        return Err(wrong());
    };
    let [l::Operand::Move(key), l::Operand::Move(record_arg)] = host_call.call.args.as_slice()
    else {
        return Err(wrong());
    };
    let (header, host) = approved_signature(source, host_call, approved, bound)?;
    let (_, expected_key) = shared(header.inputs[0].get()).ok_or_else(wrong)?;
    let (_, record) = shared(header.inputs[1].get()).ok_or_else(wrong)?;
    let expected_unit = unit(header.output.get()).ok_or_else(wrong)?;

    let (key, key_base) = check_key(
        &scope,
        &typed.statements[..start],
        key,
        expected_key,
        records,
    )?;
    let (_, reborrow) = prepared_input(reborrow_statement, record_arg)?;
    let l::PlaceKind::Projection(reserve, l::Projection::Deref) = &reborrow.place.kind else {
        return Err(wrong());
    };
    let (_, borrow) = prepared_input(borrow_statement, reserve)?;
    let owner = scope.check(&borrow.place)?;
    let loan = scope.check(reserve)?;
    let forwarded = scope.check(record_arg)?;
    let host_unit = scope.check(&host_call.dest)?;
    let (Some((loan_region, loan_type)), Some((forward_region, forward_type))) =
        (shared(reserve.ty.get()), shared(record_arg.ty.get()))
    else {
        return Err(wrong());
    };
    if loan_region == forward_region
        || !body_region(loan_region, bound)
        || !body_region(forward_region, bound)
        || loan_type != record
        || forward_type != record
        || owned(reborrow.place.ty.get()) != Some(record)
        || *forward_end != forwarded
        || *key_end != key
        || BTreeSet::from([owner, loan, forwarded, key, key_base, host_unit]).len() != 6
    {
        return Err(wrong());
    }
    unit_metadata(borrow, expected_unit)?;
    unit_metadata(reborrow, expected_unit)?;
    for (id, places) in [(owner, 4), (loan, 2), (forwarded, 2), (host_unit, 1)] {
        scope.check_scope(&typed.statements[..start], id, places)?;
    }
    let producer = check_producer(&scope, producer, retired, owner, record)?;
    let releases = Releases::identify_records(source, records, &BTreeSet::from([record.id]));
    let (drop_glue, normal_failure) = checked_drop(&scope, normal_drop, owner, record, &releases)?;
    let normal_failure: l::Block =
        serde_json::from_value(normal_failure.clone()).map_err(|_| wrong())?;
    let [unwind_drop, unwind_tail @ ..] = host_call.on_unwind.statements.as_slice() else {
        return Err(wrong());
    };
    let (_, nested) = checked_drop(&scope, unwind_drop, owner, record, &releases)?;
    if !close_arguments(unwind_tail, scope.args)
        || !close_arguments(&normal_failure.statements, scope.args)
        || nested["statements"].as_array().is_none_or(|statements| {
            statements.len() != scope.args + 1
                || !statements[..scope.args]
                    .iter()
                    .zip((1..=scope.args).rev())
                    .all(|(statement, id)| statement["kind"] == json!({"StorageDead":id}))
        })
    {
        return Err("fresh host write release requires the original ordered unwind".into());
    }
    let panic = l::generated_destruct::panic_in_cleanup(source)?
        .ok_or("fresh host write missing panic-in-cleanup provenance")?;
    let expected = json!({"UnwindTerminate":["InCleanup",{"id":panic,
        "generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}
    }]});
    if nested["statements"][scope.args]["kind"] != expected {
        return Err("fresh host write cleanup termination mismatch".into());
    }

    let closing: BTreeMap<_, _> = after
        .iter()
        .map_while(|stmt| match stmt.kind {
            StorageDead(id) => Some(id),
            _ => None,
        })
        .enumerate()
        .map(|(offset, id)| (id, position + 4 + offset))
        .collect();
    if [owner, loan, key_base, host_unit]
        .iter()
        .any(|id| !closing.contains_key(id))
    {
        return Err("fresh host write owner or loan survives its scoped normal drop".into());
    }

    Ok(Witness {
        host: host.def_id,
        nominal: record.id,
        owner,
        producer,
        producer_call: original_id(&original[start])?,
        loan,
        forwarded,
        borrow_statement: original_id(&original[start + 2])?,
        reborrow_statement: original_id(&original[start + 3])?,
        key,
        call: original_call,
        drop_glue,
        normal_drop: original_id(&original[position + 3])?,
        unwind_drop: original_id(
            &original[*position]["kind"]["Call"]["on_unwind"]["statements"][0],
        )?,
        owner_end: original_id(&original[closing[&owner]])?,
    })
}

#[cfg(test)]
mod tests;

pub(crate) mod sites;
