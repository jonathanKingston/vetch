//! Match the original declarations in certificate order. Public export
//! names and public slot order are independent of the source witnesses.
use super::{Shape, l, public_root, root_actions};
use crate::aeneas_core::{
    LiveReceiver,
    live_index::mixed::{Mixed, Slot},
    offset,
};

const OFFSET: &str = "Aeneas checked offset disagrees with its Rust declaration";
const READ: &str = "Aeneas vector read disagrees with its Rust declaration";

pub(super) fn check_offsets<V>(
    source: &l::Source,
    roots: &[String],
    mixed: &Mixed<V>,
) -> Result<(), String> {
    let names = super::super::payloads::result_roots(roots)?;
    if names.len() != mixed.slots.len() {
        return Err(OFFSET.into());
    }
    for (slot, name) in mixed.slots.iter().zip(names) {
        if let Slot::Scalar(i) = slot {
            offset::authenticate(
                source,
                public_root(source, &name)?,
                mixed.scalars.get(*i).ok_or(OFFSET)?,
            )?;
        }
    }

    Ok(())
}

pub(super) fn check_reads(
    source: &l::Source,
    roots: &[String],
    vectors: &[crate::aeneas_core::LiveVector],
) -> Result<(), String> {
    if vectors.iter().any(|v| {
        matches!(v.receiver, LiveReceiver::Row { .. })
            || matches!(v.action, super::Action::Nested { .. })
    }) {
        return super::check_rows(source, roots, vectors);
    }
    let names = super::super::payloads::result_roots(roots)?;
    let original = root_actions(source, &names, l::option_schema::identify(source)?)?;
    if original.len() != vectors.len() {
        return Err(READ.into());
    }
    for ((element, action, shape), v) in original.into_iter().zip(vectors) {
        let same = match (&v.receiver, shape) {
            (LiveReceiver::Direct, Shape::Direct) => true,
            (LiveReceiver::Field(field), Shape::Field(name)) => field == &name,
            (LiveReceiver::Optional(value), Shape::Optional(absent)) => value == &absent,
            _ => false,
        };
        if !same || v.element != element || v.action != action {
            return Err(READ.into());
        }
    }
    Ok(())
}
