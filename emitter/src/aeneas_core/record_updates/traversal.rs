//! The source checker identifies the owner and row from actual Vec
//! accesses. Check their full public guard layout, including untouched fields.
use super::*;
use crate::{
    aeneas_drain::layout::{Field, Owned, Shape},
    scalar_core::dispatch_prefix::nominals,
};
pub(super) fn product<'a>(
    source: &'a l::Source,
    ns: &str,
    shape: &Shape,
    rust_id: l::Id,
    error: &str,
) -> Result<(&'a [Value], String)> {
    let Shape::Record {
        nominal: name,
        fields,
    } = shape
    else {
        return Err(error.into());
    };
    let decl = local_nominal(source, rust_id, ns, name, error)?;
    let rust = nominals::plain_fields(source, rust_id)?;
    if !decl.item_meta.attr_info.public
        || fields.len() != rust.len()
        || fields.iter().zip(rust).any(|(field, original)| {
            field.name.is_empty()
                || original["name"] != field.name
                || original["is_positional"] != false
        })
    {
        return Err(error.into());
    }
    Ok((rust, name.clone()))
}

pub(super) fn rows<'a>(layout: &'a Shape, error: &str) -> Result<(&'a Shape, &'a [Field])> {
    let Shape::Record { fields, .. } = layout else {
        return Err(error.into());
    };
    let [
        Field {
            kind: Shape::Vector { element },
            ..
        },
    ] = fields.as_slice()
    else {
        return Err(error.into());
    };
    let Shape::Record { fields: row, .. } = element.as_ref() else {
        return Err(error.into());
    };
    Ok((element, row))
}

pub(super) fn layouts(
    source: &l::Source,
    ns: &str,
    layout: &Shape,
    model: l::Id,
    task: l::Id,
    strings: bool,
    error: &str,
) -> Result<(Owned, c::RecordId, c::RecordId)> {
    let (element, row) = rows(layout, error)?;
    // The source witness checks the actual Vec type, its element identity
    // and both original borrows. Also check every untouched guard field.
    let (_, model_name) = product(source, ns, layout, model, error)?;
    let (rust, row_name) = product(source, ns, element, task, error)?;
    let text = strings
        .then(|| crate::scalar_core::owned_text::Intrinsics::identify(source))
        .transpose()?;
    for (field, original) in row.iter().zip(rust) {
        if matches!(field.kind, Shape::String) {
            let ty: l::Untagged<l::Type> =
                serde_json::from_value(original["ty"].clone()).map_err(|_| error)?;
            if !text.as_ref().is_some_and(|m| m.is_string(ty.get())) {
                return Err(error.into());
            }
            continue;
        }
        let ty = match field.kind {
            Shape::Bool => json!({"Untagged":{"Scalar":"Bool"}}),
            Shape::U32 => json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}),
            _ => return Err(error.into()),
        };
        if original["ty"] != ty {
            return Err(error.into());
        }
    }
    let owned = Owned::new(layout)?;
    let tables = owned.tables();
    let id = |name: &str| tables.record_ids.get(name).copied().ok_or(error);
    let model_id = id(&model_name)?;
    let row_id = id(&row_name)?;
    Ok((owned, model_id, row_id))
}
