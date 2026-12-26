//! Source witness for readonly inherent methods forwarding scalar handle fields
//! and prepared value arguments to one approved primitive host call.
//! Caller-side loans, host effects and emission remain separate.
#![allow(dead_code)] // Consumed by opt-in storage admission.

use super::{CallSignature, RecordContext, Result, c, host_calls, l, promoted_str};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) mod lookup;
mod optional_result;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Leaf {
    pub(crate) receiver: l::Id,
    pub(crate) host: l::Id,
    pub(crate) arguments: Vec<Input>,
    /// Wrapper signature slot whose caller must supply a proven static string.
    /// The approved host still sees the ordinary readonly text argument.
    pub(crate) static_text_argument: Option<usize>,
    pub(crate) result: Output,
}

impl Leaf {
    pub(crate) fn checked_text_write(&self) -> bool {
        self.result == Output::CheckedResult
            && self.static_text_argument.is_none()
            && self.arguments
                == [
                    Input::ReceiverField(0),
                    Input::Argument(1),
                    Input::Argument(2),
                ]
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Input {
    ReceiverField(usize),
    /// Zero-based argument position in the method signature, including self.
    Argument(usize),
    ArgumentField {
        argument: usize,
        field: usize,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Output {
    Unit,
    ScalarU32,
    ScalarBool,
    OwnedString,
    /// Return the approved host Result directly, without unwrapping or converting it.
    CheckedResult,
    /// A closed one-field record built with the returned host u32.
    Record(l::Id),
    /// One closed nominal optional result computed by its approved local helper.
    OptionalRecord {
        record: l::Id,
        helper: l::Id,
    },
}

impl Leaf {
    pub(crate) fn is_text_or_bool_getter(&self) -> bool {
        matches!(self.result, Output::OwnedString | Output::ScalarBool)
    }

    pub(crate) fn helper(&self) -> Option<l::Id> {
        match self.result {
            Output::OptionalRecord { helper, .. } => Some(helper),
            _ => None,
        }
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Base {
    U32,
    Bool,
    Unit(l::Id),
    Str(l::Id),
    OwnedString(l::Id),
    CheckedResult,
    Record(l::Id),
    OptionalRecord(l::Id),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Region {
    Free(u64),
    Body(u64),
    Static,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Type {
    Value(Base),
    Shared(Base, Region),
}

fn shape(ty: &l::Type) -> Result<Type> {
    if let l::Type::Ref(region, inner, l::Mutability::Shared) = ty {
        let Type::Value(base @ (Base::Record(_) | Base::Str(_))) = shape(inner.get())? else {
            return Err("readonly leaf reference target is unsupported".into());
        };
        let parsed = if let Some(index) = region["Body"].as_u64() {
            (region == &json!({"Body":index})).then_some(Region::Body(index))
        } else if let Some(index) = region["Var"]["Free"].as_u64() {
            (region == &json!({"Var":{"Free":index}})).then_some(Region::Free(index))
        } else if region == "Static" && matches!(base, Base::Str(_)) {
            Some(Region::Static)
        } else {
            None
        };
        return Ok(Type::Shared(
            base,
            parsed.ok_or("readonly leaf requires exact region identity")?,
        ));
    }
    let base = match ty {
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width == "U32" => {
            Base::U32
        }
        l::Type::Scalar(l::Scalar::Bool) => Base::Bool,
        l::Type::Adt(adt)
            if adt.generics.len() == 4
                && ["regions", "types", "const_generics", "trait_refs"]
                    .iter()
                    .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty)) =>
        {
            match adt.builtin.as_deref() {
                Some("Tuple") => Base::Unit(adt.id),
                Some("Str") => Base::Str(adt.id),
                None => Base::Record(adt.id),
                _ => return Err("readonly leaf type is unsupported".into()),
            }
        }
        _ => return Err("readonly leaf type is unsupported".into()),
    };
    Ok(Type::Value(base))
}

const U32: Type = Type::Value(Base::U32);
const BOOL: Type = Type::Value(Base::Bool);

fn check_binders(decl: &l::Declaration, count: usize) -> Result<()> {
    if decl.generics.len() != 6
        || ![
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|key| decl.generics.get(*key).is_some_and(Vec::is_empty))
        || decl.generics.get("regions").is_none_or(|regions| {
            regions.len() != count
                || regions.iter().enumerate().any(|(index, region)| {
                    *region
                        != json!({"index":index,"name":null,"variance":"Covariant",
                    "mutability":"Unknown","late_bound":true})
                })
        })
    {
        return Err("readonly leaf requires exact late-bound shared regions".into());
    }
    Ok(())
}

fn signature(decl: &l::Declaration) -> Result<l::Signature> {
    let signature: l::Signature = serde_json::from_value(decl.signature.clone())
        .map_err(|_| "malformed readonly leaf signature")?;
    if signature.is_unsafe != false
        || signature.abi != "Rust"
        || signature.is_variadic
        || decl
            .signature
            .as_object()
            .is_none_or(|fields| fields.len() != 5)
    {
        return Err("readonly leaf requires a safe nonvariadic Rust signature".into());
    }
    Ok(signature)
}

fn closed_scalar_product(source: &l::Source, nominal: l::Id) -> Result<usize> {
    let wrong = || "readonly leaf requires a closed u32-field product".to_owned();
    let mut matches = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == nominal);
    let decl = matches.next().ok_or_else(wrong)?;
    let fields = decl.kind["Struct"].as_array().ok_or_else(wrong)?;
    let field_type = raw_u32();
    if matches.next().is_some()
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.src != "Normal"
        || decl.ptr_metadata != "None"
        || decl.kind.as_object().is_none_or(|kind| kind.len() != 1)
        || decl
            .generics
            .values()
            .any(|arguments| !arguments.is_empty())
        || fields.is_empty()
        || fields.iter().any(|field| field["ty"] != field_type)
    {
        return Err(wrong());
    }
    Ok(fields.len())
}

fn raw_u32() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

pub(crate) fn copy_u32(source: &l::Source) -> Result<Value> {
    primitive_copy(source, raw_u32(), "u32")
}

pub(crate) fn copy_u8(source: &l::Source) -> Result<Value> {
    primitive_copy(
        source,
        json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}}),
        "u8",
    )
}

pub(crate) fn copy_i32(source: &l::Source) -> Result<Value> {
    primitive_copy(
        source,
        json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}),
        "i32",
    )
}

pub(crate) fn copy_f64(source: &l::Source) -> Result<Value> {
    primitive_copy(
        source,
        json!({"Untagged":{"Scalar":{"Float":"F64"}}}),
        "f64",
    )
}

pub(crate) fn copy_usize(source: &l::Source) -> Result<Value> {
    primitive_copy(
        source,
        json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}),
        "usize",
    )
}

pub(crate) fn copy_char(source: &l::Source) -> Result<Value> {
    primitive_copy(source, json!({"Untagged":{"Scalar":"Char"}}), "char")
}

pub(crate) fn copy_bool(source: &l::Source) -> Result<Value> {
    primitive_copy(source, json!({"Untagged":{"Scalar":"Bool"}}), "bool")
}

/// The typed LLBC operand drops trait witnesses. Check the original
/// payload projection and all later f64 copies before lowering options.
pub(super) fn check_option_float_copies(source: &l::Source, body: &Value) -> Result<()> {
    let mut expected = None;
    let ty = json!({"Untagged":{"Scalar":{"Float":"F64"}}});
    check_copies(body, |place, witness| {
        if place["ty"]["Untagged"]["Scalar"]["Float"] == "F64" {
            if expected.is_none() {
                expected = Some(copy_f64(source)?);
            }
            if place["ty"] != ty || expected.as_ref() != Some(witness) {
                return Err("invalid f64 Copy witness".into());
            }
        }
        Ok(())
    })
}

pub(crate) fn check_copies(
    body: &Value,
    mut check: impl FnMut(&Value, &Value) -> Result<()>,
) -> Result<()> {
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        match node {
            Value::Array(items) => pending.extend(items),
            Value::Object(fields) => {
                if let Some(copy) = fields.get("Copy") {
                    let Some([place, witness]) = copy.as_array().map(Vec::as_slice) else {
                        return Err("invalid Copy operand".into());
                    };
                    check(place, witness)?;
                }
                pending.extend(fields.values());
            }
            _ => {}
        }
    }
    Ok(())
}

fn primitive_copy(source: &l::Source, ty: Value, name: &str) -> Result<Value> {
    let wrong = || format!("readonly leaf requires exact primitive {name} Copy provenance");
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|decl| {
            !decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && decl.item_meta.lang_item.as_deref() == Some("Copy")
                && matches!(decl.item_meta.name.as_slice(), [a,b,c]
                if a.ident()==Some("core") && b.ident()==Some("marker") && c.ident()==Some("Copy"))
                && decl.details.get("src").is_some_and(|v| v == "Normal")
                && decl.details.get("is_auto").is_some_and(|v| v == false)
                && decl.details.get("is_unsafe").is_some_and(|v| v == false)
        });
    let trait_id = traits.next().ok_or_else(wrong)?.def_id;
    let args =
        |types: Value| json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]});
    let self_args = json!({"id":trait_id,"generics":args(json!([ty]))});
    let implementations = source.translated.trait_impls.as_deref().ok_or_else(wrong)?;
    let mut matching = implementations
        .iter()
        .filter(|implementation| implementation["impl_trait"] == self_args);
    let implementation = matching.next().ok_or_else(wrong)?;
    let impl_id = implementation["def_id"].as_u64().ok_or_else(wrong)?;
    if traits.next().is_some()
        || matching.next().is_some()
        || implementations
            .iter()
            .filter(|d| d["def_id"] == impl_id)
            .count()
            != 1
        || implementation["item_meta"]["is_local"] != false
        || implementation["item_meta"]["is_extern"] != false
        || implementation["src"] != "Normal"
        || implementation["is_negative"] != false
        || implementation["is_unsafe"] != false
        || implementation["generics"]
            != json!({"regions":[],"types":[],"const_generics":[],
            "trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
        || implementation["methods"] != json!([])
    {
        return Err(wrong());
    }
    Ok(
        json!({"Untagged":{"kind":{"TraitImpl":{"id":impl_id,"generics":args(json!([]))}},
        "trait_decl_ref":self_args}}),
    )
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct OptionalOutput<'a> {
    ty: &'a l::Adt,
    record: l::Id,
}

struct Locals<'a> {
    types: BTreeMap<l::Id, Type>,
    arguments: usize,
    region_count: u64,
    receiver: l::Id,
    receiver_fields: usize,
    forward_handles: bool,
    optional_return: Option<OptionalOutput<'a>>,
    string_return: Option<&'a l::Adt>,
    result_return: Option<&'a l::Adt>,
}

impl Locals<'_> {
    fn type_of(&self, ty: &l::Type, id: l::Id) -> Result<Type> {
        if id == 0
            && let Some(out) = self.optional_return
        {
            if matches!(ty, l::Type::Adt(adt) if adt == out.ty) {
                return Ok(Type::Value(Base::OptionalRecord(out.record)));
            }
            return Err("readonly leaf optional return place type mismatch".into());
        }
        if id == 0
            && let Some(string) = self.string_return
        {
            if matches!(ty, l::Type::Adt(adt) if adt == string) {
                return Ok(Type::Value(Base::OwnedString(string.id)));
            }
            return Err("readonly leaf owned String return place type mismatch".into());
        }
        if id == 0
            && let Some(expected) = self.result_return
        {
            if matches!(ty, l::Type::Adt(adt) if adt == expected) {
                return Ok(Type::Value(Base::CheckedResult));
            }
            return Err("readonly leaf must forward its exact host Result type".into());
        }
        shape(ty)
    }

    fn check_place(&self, place: &l::Place, id: l::Id) -> Result<Type> {
        let ty = self.type_of(place.ty.get(), id)?;
        if local(place) != Some(id) || self.types.get(&id) != Some(&ty) {
            return Err("readonly leaf place identity/type mismatch".into());
        }
        Ok(ty)
    }

    fn type_for_argument(&self, id: l::Id) -> Option<Type> {
        self.types
            .get(&id)
            .copied()
            .filter(|_| (1..=self.arguments).contains(&id))
    }
}

fn prepared_input(
    locals: &Locals<'_>,
    copy: &Value,
    copy_bool: Option<&Value>,
    temporary: Type,
    value: &l::Rvalue,
    raw: &Value,
) -> Result<Input> {
    let wrong =
        || "readonly leaf requires a field, value argument, or exact string reborrow".to_owned();
    match value {
        l::Rvalue::Use(l::Operand::Copy(place, _), flag)
            if temporary == U32 && shape(place.ty.get())? == U32 =>
        {
            if flag != "Yes" || raw["Use"][0]["Copy"][1] != *copy {
                return Err("readonly leaf requires exact primitive u32 Copy operand".into());
            }
            if let Some(id) = local(place) {
                if locals.type_for_argument(id) == Some(U32) {
                    return Ok(Input::Argument(id - 1));
                }
                return Err(wrong());
            }
            let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) = &place.kind
            else {
                return Err(wrong());
            };
            let l::PlaceKind::Projection(root, l::Projection::Deref) = &base.kind else {
                return Err(wrong());
            };
            let argument = if locals.forward_handles {
                local(root).ok_or_else(wrong)?
            } else {
                1
            };
            let record = Base::Record(locals.receiver);
            if !matches!(locals.check_place(root, argument)?, Type::Shared(base, _) if base == record)
                || locals.type_for_argument(argument).is_none()
                || shape(base.ty.get())? != Type::Value(record)
                || *field >= locals.receiver_fields
            {
                return Err("readonly leaf receiver field identity/type mismatch".into());
            }
            Ok(if argument == 1 {
                Input::ReceiverField(*field)
            } else {
                Input::ArgumentField {
                    argument: argument - 1,
                    field: *field,
                }
            })
        }
        l::Rvalue::Use(l::Operand::Copy(place, _), flag)
            if temporary == BOOL && shape(place.ty.get())? == BOOL =>
        {
            if flag != "Yes" || copy_bool != Some(&raw["Use"][0]["Copy"][1]) {
                return Err("readonly leaf requires exact primitive bool Copy operand".into());
            }
            let id = local(place).ok_or_else(wrong)?;
            if locals.type_for_argument(id) != Some(BOOL) {
                return Err(wrong());
            }
            Ok(Input::Argument(id - 1))
        }
        l::Rvalue::Ref(borrow) => {
            let base = promoted_str::reborrow(borrow)?;
            let id = local(base).ok_or_else(wrong)?;
            let origin = locals.type_for_argument(id).ok_or_else(wrong)?;
            if locals.check_place(base, id)? != origin
                || !matches!((origin, temporary),
                    (Type::Shared(Base::Str(a), Region::Body(from)),
                    Type::Shared(Base::Str(b), Region::Body(to)))
                    if a == b && from != to)
                || raw["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]["ty"]
                    != raw["Ref"]["place"]["kind"]["Projection"][0]["ty"]
            {
                return Err(
                    "readonly leaf string reborrow changes argument identity or region".into(),
                );
            }
            Ok(Input::Argument(id - 1))
        }
        _ => Err(wrong()),
    }
}

fn argument_tail(statements: &[l::Statement], count: usize, unwind: bool) -> bool {
    statements.len() == count + 1
        && statements.iter().take(count).zip((1..=count).rev()).all(|(statement, id)|
            matches!(statement.kind, l::StatementKind::StorageDead(found) if found == id))
        && matches!((&statements[count].kind, unwind),
            (l::StatementKind::UnwindResume, true) | (l::StatementKind::Return, false))
}

fn check_text_pair(
    locals: &Locals<'_>,
    call: &l::CallStatement,
    inputs: &[Input],
    temporaries: &[l::Id],
) -> Result<()> {
    let (
        [
            Input::ReceiverField(_),
            Input::Argument(1),
            Input::Argument(2),
        ],
        [_, left, right],
    ) = (inputs, temporaries)
    else {
        return Err("readonly leaf must forward both text inputs in formal order".into());
    };
    // Keep the pinned source's distinct formal, reborrow and host regions.
    // The individual fat-pointer witness checks the source of both parts.
    let l::Function::Regular(target) = &call.call.func;
    let regions = [1, 2, 3, *left, *right]
        .into_iter()
        .map(|id| match locals.types.get(&id) {
            Some(Type::Shared(_, Region::Body(region))) => Some(*region),
            _ => None,
        })
        .chain(
            target.generics["regions"]
                .iter()
                .map(|region| region["Body"].as_u64()),
        )
        .collect::<Option<Vec<_>>>();
    if regions.is_none_or(|regions| {
        regions.len() != 7 || regions.windows(2).any(|pair| pair[0] >= pair[1])
    }) {
        return Err("readonly leaf text pair requires distinct ordered regions".into());
    }
    Ok(())
}

pub(crate) fn check(
    source: &l::Source,
    declaration: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Leaf> {
    let wrong_body = || "readonly leaf requires its original straight-line host body".to_owned();
    let raw = declaration.body.get("Structured").ok_or_else(wrong_body)?;
    let body: l::StructuredBody = serde_json::from_value(raw.clone()).map_err(|_| wrong_body())?;
    let head = signature(declaration)?;
    let Some(receiver_ty) = head.inputs.first() else {
        return Err("readonly leaf requires its shared record receiver".into());
    };
    let Type::Shared(Base::Record(receiver), Region::Free(0)) = shape(receiver_ty.get())? else {
        return Err("readonly leaf requires its shared record receiver".into());
    };
    let receiver_fields = closed_scalar_product(source, receiver)?;
    let text_pair = matches!(head.inputs.as_slice(), [_, left, right] if
        [left, right].into_iter().all(|argument|
            matches!(shape(argument.get()), Ok(Type::Shared(Base::Str(_), Region::Free(_))))));
    let boolean_input =
        matches!(head.inputs.as_slice(), [_, flag] if shape(flag.get()) == Ok(BOOL));
    let forward_handles = head.inputs.iter().skip(1).any(|argument| {
        matches!(argument.get(), l::Type::Ref(_, referent, l::Mutability::Shared)
            if matches!(referent.get(), l::Type::Adt(adt) if adt.builtin.is_none()))
    });
    if forward_handles && (receiver_fields != 1 || !(2..=3).contains(&head.inputs.len())) {
        return Err("readonly leaf requires two or three one-field shared handles".into());
    }
    let self_ty = &declaration.signature["inputs"][0]["Untagged"]["Ref"][1];
    if !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.src != json!({"InherentImpl":{"self_ty":self_ty}})
        || !matches!(declaration.item_meta.name.iter().rev().collect::<Vec<_>>().as_slice(),
            [method, l::PathPart::Other(implementation), ..] if method.ident().is_some()
                && implementation == &json!({"Impl":{"Ty":{"params":{"regions":[],"types":[],
                    "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},
                    "skip_binder":self_ty,"kind":"InherentImplBlock"}}}))
    {
        return Err("readonly leaf requires the original inherent receiver declaration".into());
    }
    let region_count = raw["bound_body_regions"].as_u64().ok_or_else(wrong_body)?;
    let optional_return = match head.output.get() {
        l::Type::Adt(ty) if records.is_optional(ty) => {
            let payload = records
                .optional_payload(ty)?
                .ok_or("missing standard Option payload")?;
            let Type::Value(Base::Record(record)) = shape(payload.get())? else {
                return Err("readonly leaf requires an optional owned one-field u32 record".into());
            };
            if closed_scalar_product(source, record)? != 1 {
                return Err("readonly leaf requires an optional owned one-field u32 record".into());
            }
            Some(OptionalOutput { ty, record })
        }
        _ => None,
    };
    let string_return = match head.output.get() {
        l::Type::Adt(adt) if records.owned_text.is_string(head.output.get()) => Some(adt),
        _ => None,
    };
    let result_return = match head.output.get() {
        l::Type::Adt(adt) if let Some([ok, _]) = records.result_payloads(adt)? => {
            // A unit action, a two-text write, or a fallible lookup. The
            // complete error and success types must also match the host below.
            let unit = matches!(ok.get(), l::Type::Adt(ty) if super::unit_adt(ty));
            let lookup = matches!(ok.get(), l::Type::Adt(ty)
                if records.optional_payload(ty)?.is_some_and(|inner| records.owned_text.is_string(inner.get())));
            if !(unit && (head.inputs.len() == 1 || text_pair)
                || lookup
                    && matches!(head.inputs.as_slice(), [_, key]
                    if matches!(shape(key.get()), Ok(Type::Shared(Base::Str(_), Region::Free(1))))))
            {
                return Err(
                    "readonly leaf requires a unit action or an optional String lookup".into(),
                );
            }
            Some(adt)
        }
        _ => None,
    };
    let boolean_return = shape(head.output.get()) == Ok(BOOL);
    let mut locals = Locals {
        types: BTreeMap::new(),
        arguments: body.locals.arg_count,
        region_count,
        receiver,
        receiver_fields,
        forward_handles,
        optional_return,
        string_return,
        result_return,
    };
    for local in &body.locals.locals {
        let ty = locals.type_of(local.ty.get(), local.index)?;
        if ty == BOOL && !(boolean_input || boolean_return && local.index == 0) {
            return Err("readonly leaf type is unsupported".into());
        }
        if matches!(ty, Type::Shared(_, region) if !matches!(region, Region::Body(id) if id < locals.region_count))
            || locals.types.insert(local.index, ty).is_some()
        {
            return Err("readonly leaf body local or region mismatch".into());
        }
    }
    let mut next_region = 0;
    let mut has_text = false;
    let mut handle_regions = BTreeSet::new();
    let mut static_text_argument = None;
    if head.inputs.len() != locals.arguments {
        return Err("readonly leaf argument inventory mismatch".into());
    }
    for (index, argument) in head.inputs.iter().enumerate() {
        let declared = shape(argument.get())?;
        let body_arg = locals.type_for_argument(index + 1);
        let matches = match (declared, body_arg) {
            (
                Type::Shared(Base::Record(record), Region::Free(region)),
                Some(Type::Shared(Base::Record(actual), Region::Body(body_region))),
            ) if forward_handles => {
                let ordered = region == next_region;
                next_region += 1;
                ordered
                    && record == receiver
                    && actual == receiver
                    && handle_regions.insert(body_region)
            }
            _ if forward_handles => false,
            (U32, Some(U32)) => true,
            (BOOL, Some(BOOL)) if boolean_input => true,
            (
                Type::Shared(base, Region::Free(region)),
                Some(Type::Shared(actual, Region::Body(body_region))),
            ) => {
                let ordered = region == next_region;
                next_region += 1;
                ordered
                    && base == actual
                    && (index == 0 || matches!(base, Base::Str(_)))
                    && (result_return.is_none() || handle_regions.insert(body_region))
            }
            (
                Type::Shared(Base::Str(expected), Region::Static),
                Some(Type::Shared(Base::Str(actual), Region::Body(_))),
            ) if index > 0 && expected == actual => {
                static_text_argument = Some(index);
                true
            }
            _ => false,
        };
        if !matches {
            return Err("readonly leaf source argument or region mismatch".into());
        }
        if matches!(declared, Type::Shared(Base::Str(_), _))
            && std::mem::replace(&mut has_text, true)
            && !text_pair
        {
            return Err("readonly leaf allows at most one shared string argument".into());
        }
    }
    check_binders(declaration, next_region as usize)?;
    let result = locals.type_of(head.output.get(), 0)?;
    if locals.types.get(&0) != Some(&result) {
        return Err("readonly leaf return place type mismatch".into());
    }
    if forward_handles && !matches!(result, Type::Value(Base::Unit(_))) {
        return Err("readonly leaf forwarding shared handles requires a unit result".into());
    }
    if (text_pair || boolean_input)
        && !matches!(result, Type::Value(Base::Unit(_)))
        && !(text_pair && result_return.is_some())
    {
        return Err("readonly leaf requires a unit action or a checked two-text write".into());
    }
    let direct_result = matches!(
        result,
        Type::Value(Base::U32 | Base::Bool | Base::OwnedString(_) | Base::CheckedResult)
    );
    match result {
        Type::Value(
            Base::Unit(_)
            | Base::U32
            | Base::Bool
            | Base::OwnedString(_)
            | Base::OptionalRecord(_)
            | Base::CheckedResult,
        ) => {}
        Type::Value(Base::Record(id)) if closed_scalar_product(source, id)? == 1 => {}
        _ => return Err("readonly leaf result type is unsupported".into()),
    }

    let raw_statements = raw["body"]["statements"]
        .as_array()
        .ok_or_else(wrong_body)?;
    let statements = &body.body.statements;
    let [
        l::Statement {
            kind: l::StatementKind::StorageLive(0),
        },
        remaining @ ..,
    ] = statements.as_slice()
    else {
        return Err(wrong_body());
    };
    let (host_out, body_tail) = if direct_result {
        if locals.arguments != 1 && result_return.is_none() {
            return Err("readonly leaf direct result requires only its receiver".into());
        }
        (&0, remaining)
    } else if let [
        l::Statement {
            kind: l::StatementKind::StorageLive(host_out),
        },
        tail @ ..,
    ] = remaining
    {
        if *host_out <= locals.arguments {
            return Err("readonly leaf host argument or result inventory mismatch".into());
        }
        (host_out, tail)
    } else {
        return Err(wrong_body());
    };
    let prep_start = statements.len() - body_tail.len();
    let call_offset = body_tail
        .iter()
        .position(|statement| matches!(statement.kind, l::StatementKind::Call(_)))
        .ok_or_else(wrong_body)?;
    let (preparation, call_tail) = body_tail.split_at(call_offset);
    let [
        l::Statement {
            kind: l::StatementKind::Call(call),
        },
        after_call @ ..,
    ] = call_tail
    else {
        return Err(wrong_body());
    };
    let host = host_calls::target(call, records)?
        .ok_or("readonly leaf requires an approved host declaration")?;
    host_calls::check_regions(call, region_count)?;
    if !argument_tail(&call.on_unwind.statements, locals.arguments, true) {
        return Err(
            "readonly leaf host unwind must retire only the original arguments in order".into(),
        );
    }
    let mut hosts = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == host);
    let foreign = hosts
        .next()
        .ok_or("readonly leaf requires its original host declaration")?;
    if hosts.next().is_some()
        || !foreign.item_meta.is_local
        || !foreign.item_meta.is_extern
        || foreign.src != "Normal"
        || foreign.body["Extern"]["definition"] != "Unlinked"
        || !foreign.body["Extern"]["symbol"].is_string()
    {
        return Err("readonly leaf requires its original unlinked host declaration".into());
    }
    let host_signature = signature(foreign)?;
    check_binders(foreign, records.host_regions[&host])?;
    let host_result = locals.type_of(host_signature.output.get(), *host_out)?;
    if locals.check_place(&call.dest, *host_out)? != host_result
        || preparation.len() != call.call.args.len() * 2
        || host_signature.inputs.len() != call.call.args.len()
        || (forward_handles && call.call.args.len() != locals.arguments)
        || (*host_out == 0 && call.call.args.len() != locals.arguments)
    {
        return Err("readonly leaf host argument or result inventory mismatch".into());
    }

    let copy = copy_u32(source)?;
    let copy_bool = boolean_input.then(|| copy_bool(source)).transpose()?;
    let mut arguments = Vec::new();
    let mut temporaries = Vec::new();
    let mut host_region = 0;
    let (preparations, _) = preparation.as_chunks::<2>();
    for (index, (pair, operand)) in preparations.iter().zip(&call.call.args).enumerate() {
        let [
            l::Statement {
                kind: l::StatementKind::StorageLive(id),
            },
            l::Statement {
                kind: l::StatementKind::Assign(dest, value),
            },
        ] = pair
        else {
            return Err(wrong_body());
        };
        let l::Operand::Move(moved) = operand else {
            return Err("readonly leaf host argument must consume its own preparation".into());
        };
        let prepared = locals.check_place(dest, *id)?;
        if locals.check_place(moved, *id)? != prepared
            || *id <= locals.arguments
            || *id == *host_out
            || temporaries.contains(id)
        {
            return Err("readonly leaf host argument must consume its own preparation".into());
        }
        match (shape(host_signature.inputs[index].get())?, prepared) {
            (U32, U32) => {}
            (BOOL, BOOL) if boolean_input => {}
            (
                Type::Shared(Base::Str(a), Region::Free(region)),
                Type::Shared(Base::Str(b), Region::Body(_)),
            ) if a == b && region == host_region => {
                host_region += 1;
                host_calls::check_text_operand(operand, region_count)?;
            }
            _ => {
                return Err(
                    "readonly leaf call type disagrees with approved host declaration".into(),
                );
            }
        }
        let raw_value = &raw_statements[prep_start + 1 + index * 2]["kind"]["Assign"][1];
        let input = prepared_input(
            &locals,
            &copy,
            copy_bool.as_ref(),
            prepared,
            value,
            raw_value,
        )?;
        if forward_handles {
            let expected = if index == 0 {
                Input::ReceiverField(0)
            } else {
                Input::ArgumentField {
                    argument: index,
                    field: 0,
                }
            };
            if input != expected {
                return Err("readonly leaf must forward one handle per formal in order".into());
            }
        }
        arguments.push(input);
        temporaries.push(*id);
    }
    if host_region as usize != records.host_regions[&host]
        || !arguments
            .iter()
            .any(|arg| matches!(arg, Input::ReceiverField(_)))
    {
        return Err(
            "readonly leaf requires its proved receiver field and host region inventory".into(),
        );
    }
    let (close, result_tail) = after_call
        .split_at_checked(temporaries.len())
        .ok_or_else(wrong_body)?;
    if !close.iter().zip(temporaries.iter().rev()).all(|(statement, id)|
        matches!(statement.kind, l::StatementKind::StorageDead(found) if found == *id)) {
        return Err("readonly leaf host argument scope escapes its call".into());
    }
    if text_pair {
        check_text_pair(&locals, call, &arguments, &temporaries)?;
    }
    if boolean_input
        && !matches!(
            arguments.as_slice(),
            [Input::ReceiverField(_), Input::Argument(1)]
        )
    {
        return Err("readonly leaf must forward its receiver field before the bool input".into());
    }
    let (tail, result_witness) = match (result, host_result, result_tail) {
        (Type::Value(Base::CheckedResult), Type::Value(Base::CheckedResult), tail)
            if *host_out == 0
                && matches!(
                    arguments.as_slice(),
                    [Input::ReceiverField(_)]
                        | [Input::ReceiverField(_), Input::Argument(1)]
                        | [
                            Input::ReceiverField(_),
                            Input::Argument(1),
                            Input::Argument(2)
                        ]
                ) =>
        {
            (tail, Output::CheckedResult)
        }
        (U32, U32, tail) if *host_out == 0 => (tail, Output::ScalarU32),
        (BOOL, BOOL, tail) if *host_out == 0 => (tail, Output::ScalarBool),
        (Type::Value(Base::OwnedString(owner)), Type::Value(Base::OwnedString(host)), tail)
            if *host_out == 0 && owner == host =>
        {
            (tail, Output::OwnedString)
        }
        (
            Type::Value(Base::Unit(_)),
            host_unit,
            [
                l::Statement {
                    kind: l::StatementKind::StorageDead(id),
                },
                l::Statement {
                    kind: l::StatementKind::Assign(dest, value),
                },
                tail @ ..,
            ],
        ) if *id == *host_out && host_unit == result => {
            check_result(&locals, dest, value, result, None)?;
            (tail, Output::Unit)
        }
        (
            Type::Value(Base::Record(record)),
            U32,
            [
                l::Statement {
                    kind: l::StatementKind::Assign(dest, value),
                },
                l::Statement {
                    kind: l::StatementKind::StorageDead(id),
                },
                tail @ ..,
            ],
        ) if *id == *host_out => {
            check_result(&locals, dest, value, result, Some(*host_out))?;
            (tail, Output::Record(record))
        }
        (
            Type::Value(Base::OptionalRecord(record)),
            U32,
            [
                l::Statement {
                    kind: l::StatementKind::Call(helper_call),
                },
                l::Statement {
                    kind: l::StatementKind::StorageDead(id),
                },
                tail @ ..,
            ],
        ) if *id == *host_out => {
            let helper =
                optional_result::check_call(source, &locals, helper_call, *host_out, &copy)?;
            (tail, Output::OptionalRecord { record, helper })
        }
        _ => return Err("readonly leaf result does not follow its host call".into()),
    };
    if !argument_tail(tail, locals.arguments, false) {
        return Err("readonly leaf result or argument scope escapes".into());
    }
    Ok(Leaf {
        receiver,
        host,
        arguments,
        static_text_argument,
        result: result_witness,
    })
}

fn check_result(
    locals: &Locals<'_>,
    dest: &l::Place,
    value: &l::Rvalue,
    result: Type,
    scalar: Option<l::Id>,
) -> Result<()> {
    let wrong = || "readonly leaf result must construct the declared owned host result".to_owned();
    let l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), fields) = value else {
        return Err(wrong());
    };
    let (nominal, builtin) = match result {
        Type::Value(Base::Unit(id)) => (id, Some("Tuple")),
        Type::Value(Base::Record(id)) => (id, None),
        _ => return Err(wrong()),
    };
    if locals.check_place(dest, 0)? != result
        || adt.id != nominal
        || adt.builtin.as_deref() != builtin
        || adt.generics.len() != 4
        || !["regions", "types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
    {
        return Err(wrong());
    }
    match (scalar, fields.as_slice()) {
        (None, []) => Ok(()),
        (Some(id), [l::Operand::Move(place)]) if locals.check_place(place, id)? == U32 => Ok(()),
        _ => Err(wrong()),
    }
}

pub(crate) fn lower(
    leaf: &Leaf,
    signature: &CallSignature,
    records: &RecordContext<'_>,
    calls: &BTreeMap<l::Id, CallSignature>,
) -> Result<c::Function> {
    let receiver = *records
        .ids
        .get(&leaf.receiver)
        .ok_or("missing readonly leaf receiver layout")?;
    let Some(&c::Type::RecordRef {
        record,
        access: c::RecordAccess::ReadOnly,
    }) = signature.parameters.first()
    else {
        return Err("readonly leaf requires a readonly Core storage handle".into());
    };
    if record != receiver {
        return Err("readonly leaf requires the declared receiver layout".into());
    }
    let host = records
        .host_signatures
        .get(&leaf.host)
        .ok_or("missing readonly leaf host binding")?;
    let parameters = signature
        .parameters
        .iter()
        .copied()
        .enumerate()
        .map(|(index, ty)| (c::ValueId(index), ty))
        .collect::<Vec<_>>();
    let mut instructions = vec![];
    let mut next = parameters.len();
    let mut emit = |operation| {
        let result = c::ValueId(next);
        next += 1;
        instructions.push(c::Instruction { result, operation });
        result
    };
    let arguments = leaf
        .arguments
        .iter()
        .map(|input| match *input {
            Input::ReceiverField(field) => Ok(emit(c::Operation::RecordRead {
                record: c::ValueId(0),
                field,
            })),
            Input::Argument(position) => parameters
                .get(position)
                .map(|&(value, _)| value)
                .ok_or_else(|| "readonly leaf argument is not in the signature".into()),
            Input::ArgumentField { argument, field } => {
                let Some(&(
                    record,
                    c::Type::RecordRef {
                        record: layout,
                        access: c::RecordAccess::ReadOnly,
                    },
                )) = parameters.get(argument)
                else {
                    return Err(
                        "readonly leaf argument requires a readonly Core storage handle".into(),
                    );
                };
                if layout != receiver {
                    return Err(
                        "readonly leaf argument requires the declared receiver layout".into(),
                    );
                }
                Ok(emit(c::Operation::RecordRead { record, field }))
            }
        })
        .collect::<Result<Vec<_>>>()?;
    let value = emit(c::Operation::HostCall {
        capability: host.capability,
        arguments,
    });
    let result = match leaf.result {
        Output::Unit if signature.result == c::Type::Unit => value,
        Output::CheckedResult
            if matches!(host.result, c::Type::Result(_)) && signature.result == host.result =>
        {
            value
        }
        Output::ScalarU32
            if host.result == c::Type::UInt(c::UInt::U32) && signature.result == host.result =>
        {
            value
        }
        Output::ScalarBool if host.result == c::Type::Bool && signature.result == host.result => {
            value
        }
        Output::OwnedString
            if host.result == c::Type::String && signature.result == host.result =>
        {
            value
        }
        Output::Record(id)
            if records.ids.get(&id).copied().map(c::Type::Record) == Some(signature.result) =>
        {
            let c::Type::Record(record) = signature.result else {
                return Err("readonly leaf requires the declared result layout".into());
            };
            emit(c::Operation::Record {
                record,
                fields: vec![value],
            })
        }
        Output::OptionalRecord { record, helper }
            if records
                .ids
                .get(&record)
                .copied()
                .map(c::Type::OptionalRecord)
                == Some(signature.result) =>
        {
            let constructor = calls
                .get(&helper)
                .ok_or("missing readonly leaf Option constructor")?;
            if host.result != c::Type::UInt(c::UInt::U32)
                || constructor.parameters != [host.result]
                || constructor.result != signature.result
            {
                return Err("readonly leaf Option constructor signature mismatch".into());
            }
            emit(c::Operation::Call {
                function: constructor.function,
                arguments: vec![value],
            })
        }
        _ => return Err("readonly leaf result does not match its signature".into()),
    };
    Ok(c::Function {
        parameters: signature.parameters.clone(),
        result: signature.result,
        blocks: vec![c::Block {
            parameters,
            instructions,
            terminator: c::Terminator::Return(result),
        }],
    })
}

#[cfg(test)]
mod tests;
