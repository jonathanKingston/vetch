//! Lower the exact witnessed external collection loop as ordered Core effects.
use super::Result;
use crate::{
    external_core::{self, DrainLayout, Effects, call, edge, host, instruction, word},
    scalar_core::{RecordContext, vectors::external_remove::Witness},
};
use core_ir as c;

mod apply;
mod consumed;
pub(super) mod consumed_source;
mod fixed;
pub(super) mod nested_store;
pub(super) use crate::scalar_core::owned_text::projected_mut::edits::replacement;
pub(super) mod scalar_writes;
#[cfg(test)]
mod text_store_tests;
pub(super) mod word_fields;
use crate::{
    llbc as l,
    scalar_core::{
        CallSignature,
        vectors::{
            bounded_map::{indexed_removal as removal, set_all as conditional},
            external_remove,
        },
    },
};
use std::collections::BTreeMap;

pub(super) enum WritableRoot {
    Words(word_fields::Plan),
    Nested(nested_store::Plan),
    Text(replacement::Store),
    Writes(crate::scalar_core::dispatch_prefix::writes::Writes),
    Update(Box<standalone::Update>),
    ConditionalBool(Box<conditional::Witness>),
    RemoveIf(Box<removal::Clear>),
    Drain(Box<Witness>),
    Ordered(external_remove::fixed::Plan),
}

impl WritableRoot {
    pub(super) fn check<'s>(
        source: &'s l::Source,
        d: &'s l::Declaration,
        records: &RecordContext<'s>,
        signature: &l::Signature,
        bindings: Option<&[u8]>,
    ) -> Result<Self> {
        // The signature only selects the checker. The source witness must
        // authenticate the full traversal, assignments and cleanup before a
        // public root can receive the existing private ordered-effect body.
        if crate::scalar_core::ty(signature.output.get()) == Ok(c::Type::Bool) {
            if !d.item_meta.attr_info.public {
                return Err(
                    "conditional vector update requires a public mutable record root".into(),
                );
            }
            empty_policy(bindings)?;
            return match signature.inputs.as_slice() {
                [_, code, id, text]
                    if crate::scalar_core::ty(code.get()) == Ok(U32)
                        && crate::scalar_core::ty(id.get()) == Ok(U32)
                        && standalone::borrowed_text(records, text.get()) =>
                {
                    standalone::Update::dispatch(source, d, records)
                        .map(Box::new)
                        .map(Self::Update)
                }
                [_, id, text]
                    if crate::scalar_core::ty(id.get()) == Ok(U32)
                        && standalone::borrowed_text(records, text.get()) =>
                {
                    standalone::Update::edit(source, d, records)
                        .map(Box::new)
                        .map(Self::Update)
                }
                [_, id] if crate::scalar_core::ty(id.get()) == Ok(U32) => {
                    standalone::Update::indexed(source, d)
                        .map(Box::new)
                        .map(Self::Update)
                }
                [_, arg] if crate::scalar_core::ty(arg.get()) == Ok(c::Type::Bool) => {
                    conditional::check(source, d.def_id)
                        .map(Box::new)
                        .map(Self::ConditionalBool)
                }
                [_] => removal::clear(source, d.def_id)
                    .map(Box::new)
                    .map(Self::RemoveIf),
                _ => Err("unsupported conditional vector update signature".into()),
            };
        }
        if external_remove::fixed::candidate(d) {
            external_remove::fixed::check(source, d, records).map(Self::Ordered)
        } else {
            external_remove::check(source, d, records)
                .map(Box::new)
                .map(Self::Drain)
        }
    }
    pub(super) fn receiver<'a>(&self, signature: &'a l::Signature) -> Result<&'a l::Type> {
        let input = match (self, signature.inputs.as_slice()) {
            (Self::Words(plan), [input, ..]) if plan.owned => {
                return match input.get() {
                    t @ l::Type::Adt(adt) if adt.id == plan.record => Ok(t),
                    _ => Err("owned update lost its receiver".into()),
                };
            }
            (Self::Words(_), [input, ..]) => input,
            (Self::Nested(_) | Self::Text(_), [input, _]) => input,
            (Self::Writes(_), [input, _, _]) => input,
            (Self::Update(_), [input, ..]) => input,
            (Self::ConditionalBool(_), [input, arg])
                if crate::scalar_core::ty(arg.get()) == Ok(c::Type::Bool) =>
            {
                input
            }
            (Self::Drain(_) | Self::Ordered(_) | Self::RemoveIf(_), [input]) => input,
            _ => return Err("external ABI root signature lost its exact arguments".into()),
        };
        let l::Type::Ref(_, inner, l::Mutability::Mut) = input.get() else {
            return Err("external ABI root signature lost its mutable record".into());
        };
        if !matches!(inner.get(), l::Type::Adt(adt) if adt.id == self.record()) {
            return Err("external ABI root signature changed nominal identity".into());
        }
        Ok(inner.get())
    }
    fn record(&self) -> l::Id {
        match self {
            Self::Update(w) => w.model(),
            Self::Words(w) => w.record,
            Self::Nested(w) => w.record,
            Self::Text(w) => w.record,
            Self::Writes(w) => w.receiver,
            Self::ConditionalBool(w) => w.model,
            Self::RemoveIf(w) => w.model,
            Self::Drain(w) => w.record,
            Self::Ordered(p) => p.record,
        }
    }
    pub(super) fn callees(&self) -> impl Iterator<Item = l::Id> + '_ {
        let plan = match self {
            Self::Words(_)
            | Self::Nested(_)
            | Self::Text(_)
            | Self::Writes(_)
            | Self::Drain(_)
            | Self::ConditionalBool(_)
            | Self::RemoveIf(_)
            | Self::Update(_) => None,
            Self::Ordered(p) => Some(p),
        };
        plan.into_iter().flat_map(|p| p.callees())
    }
    pub(super) fn hosts(&self) -> Vec<l::Id> {
        match self {
            Self::Words(_)
            | Self::Nested(_)
            | Self::Text(_)
            | Self::Writes(_)
            | Self::ConditionalBool(_)
            | Self::RemoveIf(_)
            | Self::Update(_) => {
                vec![]
            }
            Self::Drain(w) => vec![w.host],
            Self::Ordered(p) => p.steps.iter().map(|step| step.host).collect(),
        }
    }
}
mod change_click;
mod dispatch;
mod edits;
mod event_source;
use crate::external_core::indexed_removal;
#[cfg(test)]
pub(super) use event_source::replay_test::emit as emit_replay;
mod model_append;
use crate::external_core::model_edit;
mod owned_args;
mod reconcile;
mod render;
pub(crate) use render::aeneas::append as append_aeneas_renderer;
mod revised_renderer;
pub(super) use revised_renderer::Renderer;
mod projection;
mod render_header;
mod render_rows;
#[cfg(test)]
mod revised_todo_callbacks;
pub(super) mod route;
mod row_update;
mod set_all;
pub(super) mod shared_input;
mod snapshot;
mod standalone;
pub(super) use projection::Projection;
pub(crate) use standalone::Actions;

pub(super) fn empty_policy(bindings: Option<&[u8]>) -> Result<()> {
    // Standalone operations have no imported authority. In particular
    // callback policies cannot turn these roots into host entry points.
    // Parse the original bytes to reject duplicate policy keys too.
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Standalone {
        imports: serde_json::Map<String, serde_json::Value>,
        host_signatures: serde_json::Map<String, serde_json::Value>,
    }
    if !bindings
        .and_then(|raw| serde_json::from_slice::<Standalone>(raw).ok())
        .is_some_and(|table| table.imports.is_empty() && table.host_signatures.is_empty())
    {
        return Err(
            "conditional vector update requires an empty host table without policies".into(),
        );
    }
    Ok(())
}
mod submit;
mod view;
mod writer;

pub(super) use crate::external_core::U32;
pub(super) use event_source::arms::registered::Registered;
pub(super) use event_source::check as check_event;
pub(crate) use event_source::{
    ChangeSetAllSite, LiveClickSite, append_change, append_double_click, append_finish_keyboard,
    append_submit, check_change_set_all_site, check_click_site,
};
pub(crate) use event_source::{LinkedHashChange, LiveHashChangeSite, check_hash_change_site};

const RW: c::RecordAccess = c::RecordAccess::ReadWrite;
const RO: c::RecordAccess = c::RecordAccess::ReadOnly;

fn text(id: usize, value: &str) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Str(value.into())))
}

fn params(start: usize, types: &[c::Type]) -> Vec<(c::ValueId, c::Type)> {
    types
        .iter()
        .enumerate()
        .map(|(i, &ty)| (c::ValueId(start + i), ty))
        .collect()
}

fn lower_text_replacement(
    plan: &replacement::Store,
    root: c::RecordId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let receiver = external_core::drain_root_type(root);
    let parameters = vec![receiver, c::Type::Str];
    let cap = effects.add(
        "replace",
        c::ExternalEffect::WriteDataField {
            record: root,
            field: plan.field,
        },
        &[receiver, c::Type::String],
        c::Type::Unit,
    );
    c::Function {
        parameters: parameters.clone(),
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: params(0, &parameters),
            instructions: vec![
                instruction(2, c::Operation::StringFromStr(c::ValueId(1))),
                host(3, cap, &[0, 2]),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    }
}

/// Aeneas fixes the receiver, return kind and complete projection path.
/// The Rust declaration must independently supply exactly that read,
/// followed by an authenticated compiler-generated drop on both edges.
pub(crate) fn witness_owned_projection(
    source: &l::Source,
    d: &l::Declaration,
    ctx: &RecordContext<'_>,
    root: c::RecordId,
    path: Option<Vec<usize>>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let mut plan = consumed_source::check(source, d, ctx)?;
    if ctx.ids.get(&plan.input) != Some(&root) || plan.path != path {
        return Err("functional projection disagrees with the original owned place".into());
    }
    plan.path = path;
    consumed::lower(&plan, ctx, effects)
}

// The pure Aeneas term is necessary but insufficient. Match the exact
// borrowed place and ordering against the original assignment witness,
// then use the shared Core effect constructors for that schedule.
pub(crate) fn witness_record_update(
    source: &l::Source,
    d: &l::Declaration,
    root: c::RecordId,
    records: &[c::RecordLayout],
    update: crate::aeneas_core::record_updates::Update,
    text_context: Option<&RecordContext<'_>>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    use crate::aeneas_core::record_updates::Update;
    match update {
        Update::Transfer(reset) => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_transfer(reset) {
                return Err("transfer disagrees with the Rust load, store or reset".into());
            }
            Ok(plan.lower(root, effects))
        }
        Update::BoolReload(field) => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_bool_reload(field) {
                return Err("state pair disagrees with the Boolean store or reload".into());
            }
            Ok(plan.lower(root, effects))
        }
        Update::CheckedReload(field, delta) => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_checked_reload(field, delta) {
                return Err("state pair disagrees with the checked store or reload".into());
            }
            Ok(plan.lower(root, effects))
        }
        Update::CheckedWrites(a, b) => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_checked_writes(a, b) {
                return Err(
                    "state pair disagrees with the Rust checked writes or final load".into(),
                );
            }
            Ok(plan.lower(root, effects))
        }
        Update::Consume => {
            let mut ctx = super::source_records(source, c::PointerWidth::Bits64, &[], false)?;
            let plan = consumed_source::check(source, d, &ctx)?;
            if plan.path.is_some() || root.0 != 0 || records.len() != 1 {
                return Err("expected a terminal owned record drop".into());
            }
            ctx.ids.insert(plan.input, root);
            ctx.layouts = records.to_vec();
            consumed::lower(&plan, &ctx, effects)
        }
        Update::TextReplacement => {
            let context =
                text_context.ok_or("a text store requires its original string operations")?;
            let plan = replacement::check(source, d, context)?;
            if plan.field != 0 {
                return Err("text replacement disagrees with the Rust field".into());
            }
            Ok(lower_text_replacement(&plan, root, effects))
        }
        Update::Flat(change) => {
            let plan = word_fields::check(source, d)?;
            if !plan.matches_flat(&change) {
                return Err(
                    "flat update disagrees with the original borrow, reads or writes".into(),
                );
            }
            Ok(plan.lower(root, effects))
        }
        Update::SignedReplacement => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_signed_replacement() {
                return Err("signed replacement disagrees with the Rust store".into());
            }
            Ok(plan.lower(root, effects))
        }
        Update::Nested(path) => {
            let plan = nested_store::check(source, d)?;
            if plan.path != path {
                return Err("nested record update disagrees with the Rust place".into());
            }
            nested_store::lower(&plan, root, records, effects)
        }
        Update::CopyThenSet { from, to } => {
            let plan = word_fields::check(source, d)?;
            if !plan.is_copy_then_set(from, to) {
                return Err("sibling update disagrees with the Rust write order".into());
            }
            Ok(plan.lower(root, effects))
        }
    }
}

fn root_record(witness: &WritableRoot, records: &RecordContext<'_>) -> Result<c::RecordId> {
    records
        .ids
        .get(&witness.record())
        .copied()
        .ok_or_else(|| "external ABI root nominal is missing from the shared layout table".into())
}

pub(super) fn signature(
    witness: &WritableRoot,
    function: c::FunctionId,
    records: &RecordContext<'_>,
) -> Result<CallSignature> {
    let record = root_record(witness, records)?;
    let root = external_core::drain_root_type(record);
    let (parameters, result) = match witness {
        WritableRoot::Words(plan) => (plan.parameters(record), plan.result),
        WritableRoot::Nested(_) => (vec![root, U32], c::Type::Unit),
        WritableRoot::Text(_) => (vec![root, c::Type::Str], c::Type::Unit),
        WritableRoot::Writes(_) => (vec![root, U32, U32], c::Type::Unit),
        WritableRoot::Update(w) => (w.parameters(root), c::Type::Bool),
        WritableRoot::RemoveIf(_) => (vec![root], c::Type::Bool),
        WritableRoot::ConditionalBool(_) => (vec![root, c::Type::Bool], c::Type::Bool),
        WritableRoot::Drain(_) | WritableRoot::Ordered(_) => (vec![root], c::Type::Unit),
    };
    Ok(CallSignature {
        function,
        parameters,
        result,
    })
}

pub(super) fn lower(
    witness: &WritableRoot,
    id: c::FunctionId,
    records: &RecordContext<'_>,
    calls: &BTreeMap<l::Id, CallSignature>,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> Result<c::Function> {
    let root = root_record(witness, records)?;
    let mut effects = Effects {
        function: id,
        capabilities: caps,
        abi,
    };
    let witness = match witness {
        WritableRoot::Words(plan) => {
            effects.abi.roots.push(id);
            return Ok(plan.lower(root, &mut effects));
        }
        WritableRoot::Text(plan) => {
            effects.abi.roots.push(id);
            return Ok(lower_text_replacement(plan, root, &mut effects));
        }
        WritableRoot::Nested(plan) => {
            effects.abi.roots.push(id);
            return nested_store::lower(plan, root, &records.layouts, &mut effects);
        }
        WritableRoot::Writes(plan) => {
            effects.abi.roots.push(id);
            return Ok(scalar_writes::lower(plan, root, &mut effects));
        }
        WritableRoot::Update(_) => {
            return Err("collection update requires private dependencies".into());
        }
        WritableRoot::ConditionalBool(witness) => {
            effects.abi.roots.push(id);
            return set_all::lower(witness, &records.ids, &mut effects);
        }
        WritableRoot::RemoveIf(witness) => {
            effects.abi.roots.push(id);
            return indexed_removal::lower_clear(witness, &records.ids, &mut effects);
        }
        WritableRoot::Ordered(plan) => return fixed::lower(plan, id, records, calls, caps, abi),
        WritableRoot::Drain(witness) => witness,
    };
    let &element = records
        .ids
        .get(&witness.element)
        .ok_or("external ABI Vec element nominal is missing from the shared layout table")?;
    let host = records
        .host_signatures
        .get(&witness.host)
        .ok_or("external ABI requires the original authorized checked host")?;
    Ok(external_core::lower_drain_root(
        DrainLayout {
            root,
            vector_field: witness.field,
            element,
            host_field: witness.scalar_field,
        },
        host.capability,
        id,
        caps,
        abi,
    ))
}
