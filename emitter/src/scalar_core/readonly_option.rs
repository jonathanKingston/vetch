//! Source witnesses for immediately consumed shared Option loans. For an inline
//! Option<u32> field the caller must also prove its private owner and any
//! effect reachable on this edge cannot write to the field during the call.
#![allow(dead_code)] // Consumed by selected, opt-in storage admission.

mod patterns;
mod predicates;

use super::{
    Result, cleanup_free_call, l, local_place_occurrences, optional_records, readonly_host_leaf,
};
use crate::option_bindings::SOME_TAG;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) callee: l::Id,
    pub(crate) argument: usize,
    pub(crate) owner: l::Id,
    pub(crate) owner_type: l::Id,
    pub(crate) field: usize,
    pub(crate) reserved: l::Id,
    pub(crate) forwarded: l::Id,
    pub(crate) reservation_id: l::Id,
    pub(crate) reborrow_id: l::Id,
    pub(crate) call_id: l::Id,
    pub(crate) option_matches: Vec<l::Id>,
    pub(crate) payload_reads: Vec<l::Id>,
    pub(crate) place_mentions: Vec<l::Id>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Site {
    pub(crate) reservation: usize,
    pub(crate) reborrow: usize,
    pub(crate) call: usize,
    pub(crate) witness: Witness,
}

pub(crate) fn sites(
    source: &l::Source,
    caller: &l::Declaration,
    body: &l::StructuredBody,
    option: &l::TypeDeclaration,
) -> Result<Vec<Site>> {
    let originals = caller
        .body
        .pointer("/Structured/body/statements")
        .and_then(Value::as_array)
        .ok_or("readonly option requires retained statement positions")?;
    if originals.len() != body.body.statements.len() {
        return Err("readonly option statement inventory mismatch".into());
    }
    let position = |id| {
        let mut matches = originals
            .iter()
            .enumerate()
            .filter_map(|(index, raw)| (raw["id"].as_u64() == Some(id as u64)).then_some(index));
        let index = matches
            .next()
            .ok_or("missing readonly option statement identity")?;
        if matches.next().is_some() {
            return Err("duplicate readonly option statement identity");
        }
        Ok(index)
    };
    let mut sites = vec![];
    for (call, statement) in body.body.statements.iter().enumerate() {
        let l::StatementKind::Call(call_statement) = &statement.kind else {
            continue;
        };
        for (argument, operand) in call_statement.call.args.iter().enumerate() {
            let (l::Operand::Move(place) | l::Operand::Copy(place, _)) = operand else {
                continue;
            };
            if let Some((_, adt)) = shared(place.ty.get())
                && adt.id == option.def_id
                && l::option_schema::payload(option, adt)?
                    .is_some_and(|payload| u32_type(payload.get()))
            {
                let witness = check(source, caller, call, argument)?;
                sites.push(Site {
                    reservation: position(witness.reservation_id)?,
                    reborrow: position(witness.reborrow_id)?,
                    call: position(witness.call_id)?,
                    witness,
                });
            }
        }
    }
    Ok(sites)
}

#[derive(Default)]
pub(crate) struct Captures<'body> {
    statements: BTreeSet<*const l::Statement>,
    arguments: BTreeMap<(*const l::CallStatement, usize), &'body l::Place>,
    temporaries: BTreeSet<l::Id>,
    predicates: BTreeMap<*const l::CallStatement, bool>,
    scalar_markers: BTreeSet<l::Id>,
    payload_switches: BTreeSet<*const l::Switch>,
    payload_copies: BTreeMap<*const l::Operand, l::Id>,
}

impl<'body> Captures<'body> {
    pub(crate) fn bind(
        body: &'body l::StructuredBody,
        raw: &Value,
        plan: Option<&crate::llbc_storage_plan::FunctionPlan>,
        records: &super::RecordContext<'_>,
    ) -> Result<Self> {
        let mut captures = if let Some(plan) = plan {
            let mut captures = Self::bind_loans(&body.body, &plan.readonly_options)?;
            captures.bind_mentions(&body.body, raw, &plan.readonly_option_mentions)?;
            captures
        } else {
            Self::default()
        };
        captures.bind_predicates(body, raw, records)?;
        if plan.is_none() && !records.checked_options {
            captures.bind_patterns(body, raw, records)?;
        }
        Ok(captures)
    }

    fn bind_loans(block: &'body l::Block, planned: &[Site]) -> Result<Self> {
        let mut result = Self::default();
        let statement = |position| {
            block
                .statements
                .get(position)
                .ok_or("missing planned readonly Option statement")
        };
        for site in planned {
            let reserved = statement(site.reservation)?;
            let reborrow = statement(site.reborrow)?;
            let activation = statement(site.call)?;
            let (l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)), l::StatementKind::Call(call)) =
                (&reserved.kind, &activation.kind)
            else {
                return Err("planned readonly Option statement shape mismatch".into());
            };
            if !result.statements.insert(std::ptr::from_ref(reserved))
                || !result.statements.insert(std::ptr::from_ref(reborrow))
                || !result.temporaries.insert(site.witness.reserved)
                || !result.temporaries.insert(site.witness.forwarded)
                || result
                    .arguments
                    .insert(
                        (std::ptr::from_ref(call), site.witness.argument),
                        &borrow.place,
                    )
                    .is_some()
            {
                return Err("duplicate readonly Option capture".into());
            }
        }
        Ok(result)
    }

    fn bind_mentions(
        &mut self,
        body: &l::Block,
        raw: &Value,
        planned: &BTreeSet<l::Id>,
    ) -> Result<()> {
        if planned.is_empty() {
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        self.visit_mentions(body, &raw["Structured"]["body"], planned, &mut seen)?;
        if seen != *planned {
            return Err("missing witnessed readonly Option place mention".into());
        }
        Ok(())
    }

    fn visit_mentions(
        &mut self,
        block: &l::Block,
        raw: &Value,
        planned: &BTreeSet<l::Id>,
        seen: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        let original = raw["statements"]
            .as_array()
            .filter(|items| items.len() == block.statements.len())
            .ok_or("readonly Option marker requires retained statement inventory")?;
        for (statement, raw) in block.statements.iter().zip(original) {
            let id = statement_id(raw)?;
            if planned.contains(&id)
                && (!matches!(statement.kind, l::StatementKind::PlaceMention(_))
                    || !seen.insert(id)
                    || !self.statements.insert(std::ptr::from_ref(statement)))
            {
                return Err("readonly Option place mention identity mismatch".into());
            }
            match &statement.kind {
                l::StatementKind::Loop(body) => {
                    self.visit_mentions(body, &raw["kind"]["Loop"], planned, seen)?;
                }
                l::StatementKind::Switch(switch) => {
                    for (index, body) in switch.branches.iter().enumerate() {
                        let raw = &raw["kind"]["Switch"]["branches"][index];
                        self.visit_mentions(body, raw, planned, seen)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(crate) fn erases(&self, statement: &l::Statement) -> bool {
        self.statements.contains(&std::ptr::from_ref(statement))
    }

    pub(crate) fn needs_marker(&self, local: l::Id) -> bool {
        self.temporaries.contains(&local) || self.scalar_markers.contains(&local)
    }

    pub(crate) fn field(&self, call: &l::CallStatement, slot: usize) -> Option<&'body l::Place> {
        self.arguments
            .get(&(std::ptr::from_ref(call), slot))
            .copied()
    }
}

struct SourceBody<'a> {
    raw: &'a Value,
    typed: l::StructuredBody,
    regions: u64,
}

impl<'a> SourceBody<'a> {
    fn parse(decl: &'a l::Declaration) -> Result<Self> {
        let wrong = || "readonly option requires the original structured body".to_owned();
        let raw = decl.body.get("Structured").ok_or_else(wrong)?;
        let typed = serde_json::from_value(raw.clone()).map_err(|_| wrong())?;
        let regions = raw["bound_body_regions"].as_u64().ok_or_else(wrong)?;
        Ok(Self {
            raw,
            typed,
            regions,
        })
    }

    fn local_type(&self, id: l::Id) -> Option<&l::Type> {
        let mut declarations = self
            .typed
            .locals
            .locals
            .iter()
            .filter(|var| var.index == id);
        let ty = declarations.next()?.ty.get();
        declarations.next().is_none().then_some(ty)
    }

    fn statement_id(&self, position: usize) -> Result<l::Id> {
        statement_id(&self.raw["body"]["statements"][position])
    }
}

fn statement_id(raw: &Value) -> Result<l::Id> {
    raw["id"]
        .as_u64()
        .and_then(|id| id.try_into().ok())
        .ok_or_else(|| "readonly option requires original statement identities".into())
}

fn empty_args(adt: &l::Adt) -> bool {
    adt.generics.len() == 4
        && ["regions", "types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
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

fn body_region(value: &Value, count: u64) -> bool {
    value.as_object().is_some_and(|object| object.len() == 1)
        && value["Body"].as_u64().is_some_and(|index| index < count)
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn adt(place: &l::Place) -> Option<&l::Adt> {
    match place.ty.get() {
        l::Type::Adt(adt) => Some(adt),
        _ => None,
    }
}

fn u32_type(ty: &l::Type) -> bool {
    matches!(ty, l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width == "U32")
}

fn same_result(expected: &l::Type, actual: &l::Type) -> bool {
    match (expected, actual) {
        (l::Type::Scalar(l::Scalar::Bool), l::Type::Scalar(l::Scalar::Bool)) => true,
        (l::Type::Adt(left), l::Type::Adt(right)) => {
            super::unit_adt(left) && empty_args(left) && left == right
        }
        (left, right) => u32_type(left) && u32_type(right),
    }
}

fn unit_metadata(source: &l::Source, borrow: &l::Borrow) -> Result<()> {
    crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(borrow.ptr_metadata["Const"]["Untagged"]["ty"].clone())
            .map_err(|_| "readonly option requires canonical unit pointer metadata")?;
    if !matches!(ty.get(), l::Type::Adt(unit) if super::unit_adt(unit) && empty_args(unit)
        && source.translated.type_decls.iter().flatten().filter(|decl| decl.def_id == unit.id).count() == 1
        && source.translated.type_decls.iter().flatten().any(|decl| decl.def_id == unit.id
            && decl.src == json!({"Builtin":"Tuple"}) && decl.ptr_metadata == "None"))
    {
        return Err("readonly option requires canonical unit pointer metadata".into());
    }
    Ok(())
}

fn record_fields<'a>(source: &'a l::Source, nominal: &l::Adt) -> Result<&'a [Value]> {
    let wrong = || "readonly option origin requires a closed local product".to_owned();
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|ty| ty.def_id == nominal.id);
    let declaration = declarations.next().ok_or_else(wrong)?;
    if declarations.next().is_some()
        || nominal.builtin.is_some()
        || !empty_args(nominal)
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || declaration
            .generics
            .values()
            .any(|arguments| !arguments.is_empty())
        || declaration
            .kind
            .as_object()
            .is_none_or(|kind| kind.len() != 1)
    {
        return Err(wrong());
    }
    declaration.kind["Struct"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(wrong)
}

fn signature(decl: &l::Declaration) -> Result<l::Signature> {
    let header: l::Signature = serde_json::from_value(decl.signature.clone())
        .map_err(|_| "malformed readonly option signature")?;
    if !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || header.is_unsafe != false
        || header.abi != "Rust"
        || header.is_variadic
        || decl
            .signature
            .as_object()
            .is_none_or(|signature| signature.len() != 5)
    {
        return Err("readonly option requires a local safe Rust declaration".into());
    }
    Ok(header)
}

fn binders(declaration: &l::Declaration, count: usize) -> bool {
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

fn storage_uses(raw: &Value, id: l::Id) -> usize {
    match raw {
        Value::Object(fields) => {
            usize::from(
                fields.len() == 1
                    && ["StorageLive", "StorageDead"]
                        .iter()
                        .any(|key| fields.get(*key).and_then(Value::as_u64) == Some(id as u64)),
            ) + fields
                .values()
                .map(|value| storage_uses(value, id))
                .sum::<usize>()
        }
        Value::Array(values) => values.iter().map(|value| storage_uses(value, id)).sum(),
        _ => 0,
    }
}

struct Origin {
    owner: l::Id,
    nominal: l::Id,
    field: usize,
    reserve: l::Id,
    forward: l::Id,
}

fn prepared_field(
    source: &l::Source,
    body: &SourceBody<'_>,
    statements: &[l::Statement; 4],
    operand: &l::Operand,
    parameter: &l::Adt,
) -> Result<Origin> {
    use l::StatementKind::{Assign, StorageLive};
    let wrong =
        || "readonly option requires an immediate shared field loan and reborrow".to_owned();
    let [forward_live, reserve_live, reservation, forwarding] = statements;
    let (
        StorageLive(forward),
        StorageLive(reserve),
        Assign(reserve_dest, l::Rvalue::Ref(borrow)),
        Assign(forward_dest, l::Rvalue::Ref(reborrow)),
        l::Operand::Move(argument),
    ) = (
        &forward_live.kind,
        &reserve_live.kind,
        &reservation.kind,
        &forwarding.kind,
        operand,
    )
    else {
        return Err(wrong());
    };
    let l::PlaceKind::Projection(product, l::Projection::Field(None, field)) = &borrow.place.kind
    else {
        return Err(wrong());
    };
    let l::PlaceKind::Projection(root, l::Projection::Deref) = &product.kind else {
        return Err(wrong());
    };
    let (
        Some(owner),
        Some((root_region, nominal)),
        Some((reserve_region, reserve_adt)),
        Some((forward_region, forward_adt)),
    ) = (
        local(root),
        shared(root.ty.get()),
        shared(reserve_dest.ty.get()),
        shared(forward_dest.ty.get()),
    )
    else {
        return Err(wrong());
    };
    let l::PlaceKind::Projection(reborrow_root, l::Projection::Deref) = &reborrow.place.kind else {
        return Err(wrong());
    };
    let private = |id| id > body.typed.locals.arg_count;
    if !matches!(borrow.kind, l::BorrowKind::Shared)
        || !matches!(reborrow.kind, l::BorrowKind::Shared)
        || owner == 0
        || private(owner)
        || !private(*reserve)
        || !private(*forward)
        || reserve == forward
        || [root_region, reserve_region, forward_region]
            .into_iter()
            .any(|region| !body_region(region, body.regions))
        || root_region == reserve_region
        || reserve_region == forward_region
        || root_region == forward_region
        || adt(product) != Some(nominal)
        || adt(&borrow.place) != Some(parameter)
        || adt(&reborrow.place) != Some(parameter)
        || reserve_adt != parameter
        || forward_adt != parameter
        || body.local_type(owner).and_then(shared) != Some((root_region, nominal))
        || body.local_type(*reserve).and_then(shared) != Some((reserve_region, parameter))
        || body.local_type(*forward).and_then(shared) != Some((forward_region, parameter))
        || local(reserve_dest) != Some(*reserve)
        || local(forward_dest) != Some(*forward)
        || local(reborrow_root) != Some(*reserve)
        || shared(reborrow_root.ty.get()) != Some((reserve_region, parameter))
        || local(argument) != Some(*forward)
        || shared(argument.ty.get()) != Some((forward_region, parameter))
    {
        return Err(wrong());
    }
    unit_metadata(source, borrow)?;
    unit_metadata(source, reborrow)?;
    let field_type: l::Untagged<l::Type> = serde_json::from_value(
        record_fields(source, nominal)?
            .get(*field)
            .ok_or_else(wrong)?["ty"]
            .clone(),
    )
    .map_err(|_| wrong())?;
    if !matches!(field_type.get(),l::Type::Adt(expected) if expected == parameter) {
        return Err(
            "readonly option projected field disagrees with the original declaration".into(),
        );
    }
    for id in [*reserve, *forward] {
        if local_place_occurrences(body.raw, id) != 2 || storage_uses(body.raw, id) != 2 {
            return Err("readonly option caller loan or reborrow escapes".into());
        }
    }
    Ok(Origin {
        owner,
        nominal: nominal.id,
        field: *field,
        reserve: *reserve,
        forward: *forward,
    })
}

struct Observations<'a> {
    local: l::Id,
    option: &'a l::Adt,
    region: &'a Value,
    copy: Value,
    matches: Vec<l::Id>,
    reads: Vec<l::Id>,
    mentions: Vec<l::Id>,
}

impl Observations<'_> {
    fn option_deref(&self, place: &l::Place) -> bool {
        matches!(&place.kind,l::PlaceKind::Projection(root,l::Projection::Deref)
            if local(root)==Some(self.local) && shared(root.ty.get()) == Some((self.region,self.option)))
            && adt(place) == Some(self.option)
    }

    fn observe(
        &mut self,
        body: &SourceBody<'_>,
        statements: &[l::Statement],
        raw_block: &Value,
        some: bool,
    ) -> Result<()> {
        let escape = || "readonly option callee loan has an unsupported or escaping use".to_owned();
        for (position, statement) in statements.iter().enumerate() {
            let raw = &raw_block["statements"][position];
            let kind = &raw["kind"];
            let uses = local_place_occurrences(kind, self.local);
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if *id == self.local =>
                {
                    return Err(escape());
                }
                l::StatementKind::Loop(nested) => {
                    self.observe(body, &nested.statements, &kind["Loop"], false)?
                }
                l::StatementKind::Switch(switch) => {
                    let raw_switch = &kind["Switch"];
                    let mut some_arm = None;
                    let control_uses = local_place_occurrences(&raw_switch["data"], self.local);
                    if control_uses != 0 {
                        let l::Scrutinee::Discriminant(place) = &switch.data.scrutinee else {
                            return Err(escape());
                        };
                        if control_uses != 1 || !self.option_deref(place) {
                            return Err(escape());
                        }
                        let (_, arm) = optional_records::optional_arms(switch, self.option)?;
                        some_arm = Some(arm);
                        self.matches.push(statement_id(raw)?);
                    }
                    for (index, branch) in switch.branches.iter().enumerate() {
                        self.observe(
                            body,
                            &branch.statements,
                            &raw_switch["branches"][index],
                            some_arm == Some(index),
                        )?;
                    }
                }
                l::StatementKind::PlaceMention(_) if uses == 1 => {
                    let place: l::Place = serde_json::from_value(kind["PlaceMention"].clone())
                        .map_err(|_| escape())?;
                    if !self.option_deref(&place) {
                        return Err(escape());
                    }
                    self.mentions.push(statement_id(raw)?);
                }
                l::StatementKind::Assign(
                    dest,
                    l::Rvalue::Use(l::Operand::Copy(place, _), flag),
                ) if uses == 1 && some => {
                    let l::PlaceKind::Projection(option, l::Projection::Field(Some(SOME_TAG), 0)) =
                        &place.kind
                    else {
                        return Err(escape());
                    };
                    if !self.option_deref(option)
                        || !u32_type(place.ty.get())
                        || !u32_type(dest.ty.get())
                        || !local(dest).is_some_and(|id| {
                            id > body.typed.locals.arg_count
                                && body.local_type(id).is_some_and(u32_type)
                        })
                        || flag != "Yes"
                        || kind["Assign"][1]["Use"][0]["Copy"][1] != self.copy
                    {
                        return Err(
                            "readonly option requires the checked Some u32 payload copy".into()
                        );
                    }
                    self.reads.push(statement_id(raw)?);
                }
                _ if uses == 0 => {}
                _ => return Err(escape()),
            }
        }
        Ok(())
    }
}

pub(crate) fn check(
    source: &l::Source,
    caller: &l::Declaration,
    call_position: usize,
    argument: usize,
) -> Result<Witness> {
    let wrong_call = || "readonly option requires a selected private direct field call".to_owned();
    let caller_header = signature(caller)?;
    let caller_body = SourceBody::parse(caller)?;
    let statements = &caller_body.typed.body.statements;
    let Some(l::Statement {
        kind: l::StatementKind::Call(call),
    }) = statements.get(call_position)
    else {
        return Err(wrong_call());
    };
    let count = call.call.args.len();
    if !(1..=2).contains(&count) || argument >= count || call.call.safety != "Inherit" {
        return Err(wrong_call());
    }
    cleanup_free_call(call)?;
    let l::Function::Regular(fun) = &call.call.func;
    let l::FunctionKind::Fun(callee) = fun.kind;
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == callee);
    let declaration = declarations.next().ok_or_else(wrong_call)?;
    let head = signature(declaration)?;
    if declarations.next().is_some()
        || head.inputs.len() != count
        || !binders(declaration, count)
        || !same_result(head.output.get(), call.dest.ty.get())
        || !local(&call.dest)
            .and_then(|id| caller_body.local_type(id))
            .is_some_and(|ty| same_result(head.output.get(), ty))
        || fun.generics.len() != 4
        || !["types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| fun.generics.get(*key).is_some_and(Vec::is_empty))
        || fun.generics.get("regions").is_none_or(|regions| {
            regions.len() != count
                || regions
                    .iter()
                    .any(|region| !body_region(region, caller_body.regions))
        })
    {
        return Err(wrong_call());
    }
    let Some(option_id) = l::option_schema::identify(source)? else {
        return Err(wrong_call());
    };
    let mut option_decls = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == option_id);
    let option_decl = option_decls.next().ok_or_else(wrong_call)?;
    if option_decls.next().is_some() {
        return Err("readonly option requires a unique standard Option identity".into());
    }
    let first = call_position
        .checked_sub(4 * count)
        .ok_or_else(wrong_call)?;
    let (prepared, _) = statements[first..call_position].as_chunks::<4>();
    let mut origins = Vec::new();
    for (index, input) in head.inputs.iter().enumerate() {
        let (region, parameter) = shared(input.get()).ok_or_else(wrong_call)?;
        if *region != json!({"Var":{"Free":index}}) {
            return Err("readonly option callee argument binder mismatch".into());
        }
        if index == argument {
            if parameter.id != option_id
                || !l::option_schema::payload(option_decl, parameter)?
                    .is_some_and(|payload| u32_type(payload.get()))
            {
                return Err("readonly option requires canonical Option<u32>".into());
            }
        } else {
            record_fields(source, parameter)?;
        }
        origins.push(prepared_field(
            source,
            &caller_body,
            &prepared[index],
            &call.call.args[index],
            parameter,
        )?);
    }
    let found = &origins[argument];
    let Some((owner_region, owner_type)) = caller_header
        .inputs
        .get(found.owner - 1)
        .and_then(|owner| shared(owner.get()))
    else {
        return Err(wrong_call());
    };
    if owner_type.id != found.nominal
        || caller_body
            .local_type(found.owner)
            .and_then(shared)
            .is_none_or(|(_, body_type)| body_type != owner_type)
        || owner_region != &json!({"Var":{"Free":0}})
        || !binders(caller, 1)
        || origins
            .iter()
            .any(|origin| origin.owner != found.owner || origin.nominal != found.nominal)
        || origins
            .iter()
            .map(|origin| origin.field)
            .collect::<BTreeSet<_>>()
            .len()
            != count
    {
        return Err("readonly option caller companion arguments must use disjoint fields of the same shared owner".into());
    }
    let mut close: BTreeSet<_> = origins
        .iter()
        .flat_map(|o| [o.forward, o.reserve])
        .collect();
    let close_end = call_position + 1 + close.len();
    let closing_statements = statements
        .get(call_position + 1..close_end)
        .ok_or_else(wrong_call)?;
    // Charon can retire these moved and borrowed temporaries in different
    // orders. Each original marker must occur before the next observation.
    if close.len() != 2 * count || !closing_statements.iter().all(|statement|
        matches!(statement.kind,l::StatementKind::StorageDead(id) if close.remove(&id)))
    {
        return Err("readonly option caller loan lifetime extends beyond the call".into());
    }
    let callee_body = SourceBody::parse(declaration)?;
    if callee_body.typed.locals.arg_count != count
        || head.inputs.iter().enumerate().any(|(index, input)| {
            let expected = shared(input.get()).map(|(_, adt)| adt);
            !callee_body
                .local_type(index + 1)
                .and_then(shared)
                .is_some_and(|(region, adt)| {
                    body_region(region, callee_body.regions) && Some(adt) == expected
                })
        })
    {
        return Err("readonly option callee loan body type or region mismatch".into());
    }
    let formal = argument + 1;
    let (region, option) = callee_body
        .local_type(formal)
        .and_then(shared)
        .ok_or_else(wrong_call)?;
    let callee_statements = &callee_body.typed.body.statements;
    let dead_at = callee_statements
        .iter()
        .position(|s| matches!(s.kind,l::StatementKind::StorageDead(id) if id==formal))
        .ok_or("readonly option callee loan requires terminal retirement")?;
    if !matches!(&callee_statements[dead_at+1..],[remaining @ ..,l::Statement{kind:l::StatementKind::Return}]
        if remaining.iter().all(|s|matches!(s.kind,l::StatementKind::StorageDead(id) if id!=formal)))
    {
        return Err("readonly option callee loan requires terminal retirement".into());
    }
    let mut observations = Observations {
        local: formal,
        option,
        region,
        copy: readonly_host_leaf::copy_u32(source)?,
        matches: Vec::new(),
        reads: Vec::new(),
        mentions: Vec::new(),
    };
    // Visit only normal structured blocks. Statements containing excluded
    // operands, including unwind operands, still count as escapes by default.
    observations.observe(
        &callee_body,
        &callee_statements[..dead_at],
        &callee_body.raw["body"],
        false,
    )?;
    if observations.matches.is_empty() || observations.reads.is_empty() {
        return Err(
            "readonly option callee requires an exact discriminant and Some payload observation"
                .into(),
        );
    }
    Ok(Witness {
        callee,
        argument,
        owner: found.owner,
        owner_type: found.nominal,
        field: found.field,
        reserved: found.reserve,
        forwarded: found.forward,
        reservation_id: caller_body.statement_id(first + argument * 4 + 2)?,
        reborrow_id: caller_body.statement_id(first + argument * 4 + 3)?,
        call_id: caller_body.statement_id(call_position)?,
        option_matches: observations.matches,
        payload_reads: observations.reads,
        place_mentions: observations.mentions,
    })
}

#[cfg(test)]
mod tests;
