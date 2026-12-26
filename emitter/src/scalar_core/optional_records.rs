//! Checked LLBC Option typing and immediate record payload binding.
use super::{CallSignature, Lower, RecordContext, Result, c, l};
use crate::option_bindings::{NONE_TAG, SOME_TAG};
use std::collections::BTreeSet;
pub(crate) mod observer;

impl RecordContext<'_> {
    pub(super) fn option_arms(&self, switch: &l::Switch, adt: &l::Adt) -> Result<(usize, usize)> {
        if switch.data.fallback.is_some()
            && self.shared_profile.is_some()
            && !self.checked_options
            && matches!(
                self.general_option(adt)?,
                Some(
                    c::OptionPayload::UInt(c::UInt::U32)
                        | c::OptionPayload::Bool
                        | c::OptionPayload::I32
                )
            )
        {
            scalar_arms(switch, adt)
        } else {
            optional_arms(switch, adt)
        }
    }

    pub(crate) fn is_optional(&self, adt: &l::Adt) -> bool {
        self.option_declaration
            .is_some_and(|declaration| declaration.def_id == adt.id)
    }

    pub(crate) fn optional_payload(&self, adt: &l::Adt) -> Result<Option<l::Untagged<l::Type>>> {
        let Some(declaration) = self.option_declaration.filter(|decl| decl.def_id == adt.id) else {
            return Ok(None);
        };
        l::option_schema::payload(declaration, adt)
    }

    /// A non-record `Option<T>` lowers to Core's general Option. Record
    /// payloads keep their established optional-record carriers.
    pub(crate) fn general_option(&self, adt: &l::Adt) -> Result<Option<c::OptionPayload>> {
        let Some(payload) = self.optional_payload(adt)? else {
            return Ok(None);
        };
        if self.checked_options
            && let l::Type::Adt(inner) = payload.get()
            && let Some(leaf) = self.optional_payload(inner)?
            && self.owned_text.is_string(leaf.get())
        {
            return Ok(Some(c::OptionPayload::OptionalString));
        }
        if let l::Type::Adt(inner) = payload.get()
            && !super::unit_adt(inner)
            && !self.owned_text.is_string(payload.get())
            && self.enums.layout(inner)?.is_none()
        {
            return Ok(None);
        }
        let ty = self.ty(payload.get())?;
        if ty == c::Type::F64 && !self.checked_options {
            return Err("unsupported Option payload type".into());
        }
        c::OptionPayload::of(ty)
            .filter(|payload| *payload != c::OptionPayload::Str)
            .map(Some)
            .ok_or_else(|| "unsupported Option payload type".into())
    }

    /// `Option<T>` is Copy exactly when T is; owned text needs move analysis.
    pub(crate) fn copyable_option(&self, adt: &l::Adt) -> Result<bool> {
        Ok(matches!(
            self.general_option(adt)?,
            Some(
                c::OptionPayload::Unit
                    | c::OptionPayload::I32
                    | c::OptionPayload::F64
                    | c::OptionPayload::Bool
                    | c::OptionPayload::UInt(_)
                    | c::OptionPayload::Enum(_)
            )
        ))
    }

    pub(crate) fn optional_record(&self, adt: &l::Adt) -> Result<c::RecordId> {
        let payload = self
            .optional_payload(adt)?
            .ok_or("missing admitted Option record payload")?;
        let l::Type::Adt(record) = payload.get() else {
            return Err("optional payload must be a nominal record".into());
        };
        self.adt(record)
    }
}

#[derive(Clone, Copy)]
pub(super) struct LocalMove {
    pub(super) source: l::Id,
    pub(super) destination: l::Id,
    pub(super) ty: c::Type,
}

pub(super) const LIVE_DESTINATION: &str =
    "private Option record move requires a definitely vacant destination";

#[derive(Clone)]
pub(super) struct OwnershipMove {
    pub(super) sources: BTreeSet<l::Id>,
    pub(super) destination: Option<l::Id>,
}

pub(super) struct Match<'a> {
    pub option: &'a l::Place,
    pub option_local: l::Id,
    pub none: &'a l::Block,
    pub some: &'a [l::Statement],
    pub payload: Payload,
}

pub(super) struct Payload {
    pub local: Option<l::Id>,
    pub ty: c::Type,
}

impl Lower<'_> {
    // The inner Option<String> is owned. Only its exact move into the
    // outer Some may vacate the source for the conditional cleanup.
    pub(super) fn take_nested_text(
        &mut self,
        destination: &l::Place,
        value: &l::Rvalue,
        env: &mut super::Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        if !self.records.checked_options {
            return Ok(false);
        }
        let l::Rvalue::Aggregate(l::Aggregate::Adt(outer, Some(SOME_TAG), None), args) = value
        else {
            return Ok(false);
        };
        if self.records.general_option(outer)? != Some(c::OptionPayload::OptionalString) {
            return Ok(false);
        }
        let [l::Operand::Move(place)] = args.as_slice() else {
            return Err("nested text requires an owned Option move".into());
        };
        let l::PlaceKind::Local(source) = place.kind else {
            return Err("nested text requires a whole local".into());
        };
        let ty = self
            .records
            .optional_payload(outer)?
            .ok_or("missing inner Option")?;
        if !matches!((place.ty.get(), ty.get()), (l::Type::Adt(a), l::Type::Adt(b)) if a == b)
            || !matches!(destination.ty.get(), l::Type::Adt(a) if a == outer)
            || !matches!(destination.kind, l::PlaceKind::Local(0))
            || (!self.type_only && env.contains_key(&0))
        {
            return Err("nested text requires a fresh matching result".into());
        }
        let (id, kind) = self.read_place(place, env, out)?;
        if kind != c::Type::Option(c::OptionPayload::String) {
            return Err("nested text payload type mismatch".into());
        }
        if !self.type_only {
            env.remove(&source);
        }
        let value = self.push(c::Operation::OptionSome(id), out);
        self.write_place(
            destination,
            value,
            c::Type::Option(c::OptionPayload::OptionalString),
            env,
            out,
        )?;
        Ok(true)
    }
    pub(super) fn optional_call_move(
        &self,
        call: &l::CallStatement,
        signature: &CallSignature,
    ) -> Result<Option<OwnershipMove>> {
        let mut sources = BTreeSet::new();
        for (argument, &expected) in call.call.args.iter().zip(&signature.parameters) {
            if !matches!(expected, c::Type::OptionalRecord(_)) {
                continue;
            }
            let l::Operand::Move(place) = argument else {
                return Err("private Option record call requires a direct local Move".into());
            };
            if call.call.safety != "Inherit" {
                return Err("private Option record call requires inherited Rust safety".into());
            }
            if !sources.insert(self.optional_call_place(place, expected)?) {
                return Err("private Option record call moves the same source twice".into());
            }
        }
        if sources.is_empty() {
            return Ok(None);
        }
        let destination = if matches!(signature.result, c::Type::OptionalRecord(_)) {
            Some(self.optional_call_place(&call.dest, signature.result)?)
        } else {
            None
        };
        Ok(Some(OwnershipMove {
            sources,
            destination,
        }))
    }

    fn optional_call_place(&self, place: &l::Place, expected: c::Type) -> Result<l::Id> {
        let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&place.kind, place.ty.get()) else {
            return Err("private Option record call requires a direct owned local".into());
        };
        let payload = self.records.optional_payload(adt)?;
        if self.option_source_locals.get(id) != Some(&adt)
            || self.locals.get(id) != Some(&expected)
            || !matches!(payload.as_ref().map(l::Untagged::get),
                Some(l::Type::Adt(record)) if record.generics.len() == 4
                    && ["regions", "types", "const_generics", "trait_refs"].iter()
                        .all(|key| record.generics.get(*key).is_some_and(Vec::is_empty)))
        {
            return Err("private Option record call requires the same nominal type".into());
        }
        Ok(*id)
    }

    pub(super) fn optional_local_move(
        &self,
        destination: &l::Place,
        value: &l::Rvalue,
    ) -> Result<Option<LocalMove>> {
        let l::Rvalue::Use(operand, mode) = value else {
            return Ok(None);
        };
        let optional_record = |ty: &l::Type| -> Result<Option<c::Type>> {
            let l::Type::Adt(adt) = ty else {
                return Ok(None);
            };
            if !self.records.is_optional(adt) {
                return Ok(None);
            }
            let ty = self.records.ty(ty)?;
            Ok((matches!(ty, c::Type::OptionalRecord(_))
                || self.records.owned_reader && ty == c::Type::Option(c::OptionPayload::String))
            .then_some(ty))
        };
        let target_type = optional_record(destination.ty.get())?;
        let source_type = match operand {
            l::Operand::Move(place) | l::Operand::Copy(place, _) | l::Operand::Read(place) => {
                optional_record(place.ty.get())?
            }
            l::Operand::Const(value) => optional_record(value.get().ty.get())?,
        };
        if target_type.is_none() && source_type.is_none() {
            return Ok(None);
        }
        let l::Operand::Move(source) = operand else {
            return Err("private Option record assignment requires a direct local Move".into());
        };
        let (l::PlaceKind::Local(src), l::PlaceKind::Local(dst)) =
            (&source.kind, &destination.kind)
        else {
            return Err("private Option record assignment requires a direct local Move".into());
        };
        let Some(ty) = source_type else {
            return Err("private Option record move requires the same nominal type".into());
        };
        if Some(ty) != target_type
            || !matches!((source.ty.get(), destination.ty.get()),
                (l::Type::Adt(source), l::Type::Adt(destination)) if source == destination)
            || self.locals.get(src) != Some(&ty)
            || self.locals.get(dst) != Some(&ty)
        {
            return Err("private Option record move requires the same nominal type".into());
        }
        if mode != "Yes" || src == dst {
            return Err("private Option record move requires distinct checked locals".into());
        }
        Ok(Some(LocalMove {
            source: *src,
            destination: *dst,
            ty,
        }))
    }

    // Some(_) may return a Result with a literal payload. There is
    // no source projection to observe. The ordinary constructor validator
    // still checks tag, nominal type, literal and destination.
    fn literal_result(&self, statements: &[l::Statement], receiver: l::Id) -> bool {
        use l::StatementKind as S;
        let [assign, dead, end] = statements else {
            return false;
        };
        let S::Assign(place, l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(_), None), args)) =
            &assign.kind
        else {
            return false;
        };
        matches!(place.kind, l::PlaceKind::Local(0))
            && self.records.is_result(adt)
            && matches!(args.as_slice(), [l::Operand::Const(_)])
            && matches!(dead.kind,S::StorageDead(i) if i==receiver)
            && matches!(end.kind, S::Return)
    }

    pub(super) fn optional_match<'a>(&self, switch: &'a l::Switch) -> Result<Match<'a>> {
        let l::Scrutinee::Discriminant(option) = &switch.data.scrutinee else {
            return Err("optional record requires a discriminant switch".into());
        };
        let l::Type::Adt(adt) = option.ty.get() else {
            return Err("scalar Core refuses discriminant switch".into());
        };
        if !self.records.is_optional(adt) {
            return Err("scalar Core refuses discriminant switch".into());
        }
        let captured = self.optional_snapshot_local(option);
        let (option_local, option_type) = match (&option.kind, captured) {
            (l::PlaceKind::Local(id), None) if !self.optional_parameters.contains(id) => {
                (*id, self.locate(option)?.2)
            }
            (_, Some(id)) => (id, c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))),
            _ => return Err("optional record matching requires a direct local".into()),
        };
        let payload_type = match option_type {
            c::Type::OptionalRecord(record) => c::Type::Record(record),
            c::Type::OptionalWireRecord(record) => c::Type::WireRecord(record),
            c::Type::Option(payload) => payload.ty(),
            _ => return Err("optional record match type mismatch".into()),
        };
        let (none, some) = if captured.is_some() {
            optional_arms(switch, adt)?
        } else {
            self.records.option_arms(switch, adt)?
        };
        if self.option_captures.payload_switch(switch) {
            return Ok(Match {
                option,
                option_local,
                none: &switch.branches[none],
                some: &switch.branches[some].statements,
                payload: Payload {
                    local: Some(option_local),
                    ty: payload_type,
                },
            });
        }
        if let Some(payload) = self.option_drops.patterns.payload(option_local) {
            return Ok(Match {
                option,
                option_local,
                none: &switch.branches[none],
                some: &switch.branches[some].statements,
                payload: Payload {
                    local: Some(payload),
                    ty: payload_type,
                },
            });
        }
        // Some(_) may return a literal bool without projecting a Copy scalar.
        // Only the checked Option path also accepts a boolean payload.
        // Still lower every statement and the entire None path. Never
        // apply this rule to a live wire, record, or owned drop.
        let wildcard = self.records.shared_profile.is_some()
            && captured.is_none()
            && (matches!(
                option_type,
                c::Type::Option(c::OptionPayload::I32 | c::OptionPayload::UInt(c::UInt::U32))
            ) || self.records.checked_options
                && matches!(
                    option_type,
                    c::Type::Option(c::OptionPayload::Bool | c::OptionPayload::F64)
                ))
            && ([false, true].into_iter().any(|truth| {
                observer::boolean_return(&switch.branches[some].statements, truth)
                    .is_some_and(|ends| ends == [option_local])
            }) || self.records.checked_options
                && matches!(
                    option_type,
                    c::Type::Option(c::OptionPayload::UInt(c::UInt::U32) | c::OptionPayload::Bool)
                )
                && self.literal_result(&switch.branches[some].statements, option_local));
        if wildcard
            || (self.option_drops.ignores_optional_payload(switch)
                && (matches!(option_type, c::Type::OptionalRecord(_))
                    || self.records.checked_options
                        && option_type == c::Type::Option(c::OptionPayload::String)))
        {
            return Ok(Match {
                option,
                option_local,
                none: &switch.branches[none],
                some: &switch.branches[some].statements,
                payload: Payload {
                    local: None,
                    ty: payload_type,
                },
            });
        }
        let copy_u32 = option_type == c::Type::Option(c::OptionPayload::UInt(c::UInt::U32));
        let binding = payload_binding(
            &switch.branches[some],
            option_local,
            adt,
            copy_u32,
            |source| {
                if captured.is_some() {
                    self.optional_snapshot_local(source) == captured
                } else {
                    matches!(source.kind, l::PlaceKind::Local(id) if id == option_local)
                }
            },
        )?;
        if self.records.ty(binding.payload.ty.get())? != payload_type
            || self.locate(binding.target)?.2 != payload_type
        {
            return Err(binding_refusal(copy_u32).into());
        }
        Ok(Match {
            option,
            option_local,
            none: &switch.branches[none],
            some: binding.rest,
            payload: Payload {
                local: Some(binding.destination),
                ty: payload_type,
            },
        })
    }
}

fn binding_refusal(copy_u32: bool) -> &'static str {
    if copy_u32 {
        "Some arm requires an immediate copy of its u32 payload"
    } else {
        "Some arm requires an immediate move of its nominal record payload"
    }
}

pub(crate) struct SomeBinding<'a> {
    pub destination: l::Id,
    pub target: &'a l::Place,
    pub payload: &'a l::Place,
    pub rest: &'a [l::Statement],
}

pub(crate) fn some_binding<'a>(
    block: &'a l::Block,
    option_local: l::Id,
    adt: &l::Adt,
) -> Result<SomeBinding<'a>> {
    payload_binding(
        block,
        option_local,
        adt,
        false,
        |source| matches!(source.kind, l::PlaceKind::Local(id) if id == option_local),
    )
}

fn payload_binding<'a>(
    block: &'a l::Block,
    option_local: l::Id,
    adt: &l::Adt,
    copy_u32: bool,
    matches_subject: impl FnOnce(&l::Place) -> bool,
) -> Result<SomeBinding<'a>> {
    let refusal = binding_refusal(copy_u32);
    let [storage, binding, rest @ ..] = block.statements.as_slice() else {
        return Err(refusal.into());
    };
    let l::StatementKind::StorageLive(destination) = storage.kind else {
        return Err(refusal.into());
    };
    let l::StatementKind::Assign(target, l::Rvalue::Use(operand, mode)) = &binding.kind else {
        return Err(refusal.into());
    };
    let payload = match (copy_u32, operand) {
        (false, l::Operand::Move(place)) | (true, l::Operand::Copy(place, _)) => place,
        (false, l::Operand::Copy(place, _)) if matches!(place.ty.get(), l::Type::Scalar(_)) => {
            place
        }
        _ => return Err(refusal.into()),
    };
    let l::PlaceKind::Projection(source, l::Projection::Field(Some(SOME_TAG), 0)) = &payload.kind
    else {
        return Err(refusal.into());
    };
    if destination == 0
        || destination == option_local
        || mode != "Yes"
        || !matches!(target.kind, l::PlaceKind::Local(id) if id == destination)
        || !matches_subject(source)
        || !matches!(source.ty.get(), l::Type::Adt(source) if source == adt)
    {
        return Err(refusal.into());
    }
    Ok(SomeBinding {
        destination,
        target,
        payload,
        rest,
    })
}

pub(crate) fn optional_arms(switch: &l::Switch, adt: &l::Adt) -> Result<(usize, usize)> {
    if switch.data.fallback.is_some() {
        return Err("optional record switch requires two explicit tags".into());
    }
    scalar_arms(switch, adt)
}

/// Charon lowers `if let Some(..)` as one nominal tag and a fallback.
/// Both edges must be distinct and cover exactly the two standard variants.
pub(super) fn scalar_arms(switch: &l::Switch, adt: &l::Adt) -> Result<(usize, usize)> {
    if switch.branches.len() != 2
        || switch.data.branches.len() + usize::from(switch.data.fallback.is_some()) != 2
    {
        return Err("optional record switch requires two explicit tags".into());
    }
    let mut arms = [None, None];
    for (constant, arm) in &switch.data.branches {
        let constant = constant.get();
        if !matches!(constant.ty.get(),
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(width))) if width == "Isize")
        {
            return Err("optional record discriminant requires Isize".into());
        }
        let l::ConstantKind::Discriminant(tagged, variant) = &constant.kind else {
            return Err("optional record switch requires a nominal discriminant".into());
        };
        if tagged != adt || *arm >= 2 || *variant >= 2 || arms[*variant].replace(*arm).is_some() {
            return Err("optional record discriminant identity or arm mismatch".into());
        }
    }
    let fallback = switch.data.fallback.filter(|&index| index < 2);
    let (Some(none), Some(some)) = (arms[NONE_TAG].or(fallback), arms[SOME_TAG].or(fallback))
    else {
        return Err("optional record switch is missing an arm".into());
    };
    if none == some {
        return Err("optional record switch requires distinct arms".into());
    }
    Ok((none, some))
}
