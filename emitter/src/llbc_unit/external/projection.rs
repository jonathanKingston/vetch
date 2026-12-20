//! Readonly projections have a live input and return owned values or a
//! checked scalar. No dense array or stable getter assumption.
use super::{Effects, RO, RecordContext, Result, l};
use crate::{
    external_core::snapshot,
    scalar_core::{
        CallSignature,
        vectors::bounded_map::{live_snapshot, live_view},
    },
};
use core_ir as c;

pub(in crate::llbc_unit) enum Projection<'a> {
    Consumed(super::consumed_source::Consumed),
    Map(Box<live_snapshot::LiveSnapshot<'a>>),
    Select(Box<live_view::LiveView<'a>>),
}

impl<'a> Projection<'a> {
    pub(in crate::llbc_unit) fn check(
        source: &'a l::Source,
        d: &'a l::Declaration,
        bindings: Option<&[u8]>,
    ) -> Result<Self> {
        super::empty_policy(bindings)?;
        if !d.item_meta.attr_info.public || d.item_meta.opacity != "Transparent" {
            return Err("public projection requires a transparent public declaration".into());
        }
        if let Ok(w) = live_snapshot::certify(source, d) {
            return Ok(Self::Map(Box::new(w)));
        }
        live_view::certify(source, d)
            .map(Box::new)
            .map(Self::Select)
    }

    pub(in crate::llbc_unit) fn signature(
        &self,
        function: c::FunctionId,
        records: &RecordContext<'_>,
    ) -> Result<CallSignature> {
        let (input, output) = match self {
            Self::Consumed(plan) => {
                let (input, result) = super::consumed::signature(plan, records)?;
                return Ok(CallSignature {
                    function,
                    parameters: vec![input],
                    result,
                });
            }
            Self::Map(w) => (w.roles().model, w.roles().snapshot),
            Self::Select(w) => (w.roles().model, w.roles().output_type),
        };
        let record = *records
            .ids
            .get(&input)
            .ok_or("missing shared input layout")?;
        let output = *records
            .ids
            .get(&output)
            .ok_or("missing owned output layout")?;
        Ok(CallSignature {
            function,
            parameters: vec![c::Type::External(c::ExternalType::Record {
                record,
                access: RO,
            })],
            result: c::Type::Record(output),
        })
    }

    pub(in crate::llbc_unit) fn lower(
        &self,
        records: &RecordContext<'_>,
        effects: &mut Effects<'_>,
    ) -> Result<c::Function> {
        effects.abi.roots.push(effects.function);
        match self {
            Self::Consumed(plan) => super::consumed::lower(plan, records, effects),
            Self::Map(w) => Ok(snapshot::owned(
                snapshot::Layout::from_source(w, &records.ids)?,
                w.roles().version_value,
                effects,
            )),
            Self::Select(w) => w.lower_owned(records, effects),
        }
    }
}
