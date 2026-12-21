//! A returned product alone does not establish a borrowed write. Extract
//! the changed positions and require the separate Charon schedule to agree.
use super::*;

#[derive(Debug, PartialEq, Clone, Copy)]
pub(crate) enum Change {
    // The pure result is the argument. Only the live LLBC schedule
    // identifies the field, setter and subsequent read of that field.
    OwnedReload,
    WrappingAdd { field: usize, delta: u32 },
    Set(usize),
    Toggle(usize),
    Copy { from: usize, to: usize },
    Swap(usize, usize),
}

pub(super) fn schedule(decl: &Declaration, records: &[Record]) -> Result<(c::RecordId, Update)> {
    let Some((Scalar::Record { record }, rest)) = decl.parameters.split_first() else {
        return Err(BODY.into());
    };
    let root = c::RecordId(*record);
    let fields = &records.get(*record).ok_or(BODY)?.fields;
    if rest.is_empty() && decl.result.core() == c::Type::Record(root) && decl.body[0] == "bind" {
        // Bind the live operation to precisely the source field and
        // literal. All other product fields must retain their positions.
        let add = &decl.body[2][1];
        let field = add[1][2]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(BODY)?;
        let delta = add[2][1]
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(BODY)?;
        if fields.get(field).is_none_or(|f| f.ty.core() != WORD) {
            return Err(BODY.into());
        }
        let mut values: Vec<_> = (0..fields.len())
            .map(|i| json!(["field", record, i, ["param", 0]]))
            .collect();
        values[field] = json!(["local", 0]);
        if decl.body
            != json!([
                "bind",
                "u32",
                [
                    "ret",
                    [
                        "wrapping_add",
                        ["field", record, field, ["param", 0]],
                        ["literal", delta]
                    ]
                ],
                ["ret", ["record", record, values]]
            ])
        {
            return Err(BODY.into());
        }
        return Ok((root, Update::Flat(Change::WrappingAdd { field, delta })));
    }
    let ("ret", [out]) = parts(&decl.body)? else {
        return Err(BODY.into());
    };
    if matches!(rest, [v] if v.core() == WORD)
        && decl.result.core() == WORD
        && *out == json!(["param", 1])
    {
        return Ok((root, Update::Flat(Change::OwnedReload)));
    }
    let ("record", [id, args]) = parts(out)? else {
        return Err(BODY.into());
    };
    let values = args.as_array().ok_or(BODY)?;
    if decl.result.core() != c::Type::Record(root) || *id != *record || fields.len() != values.len()
    {
        return Err(BODY.into());
    }
    // Unchanged siblings in a functional reconstruction are not getter calls.
    let field = |index: usize, param: usize| json!(["field", record, index, ["param", param]]);
    let mut changed = values
        .iter()
        .enumerate()
        .filter(|(i, v)| **v != field(*i, 0));
    let (i, x) = changed.next().ok_or(BODY)?;
    let ty = fields[i].ty.core();
    let change = match (rest, changed.next()) {
        ([], None) if ty == c::Type::Bool && *x == json!(["not", field(i, 0)]) => Change::Toggle(i),
        ([], Some((j, y)))
            if ty == WORD
                && fields[j].ty.core() == WORD
                && *x == field(j, 0)
                && *y == field(i, 0) =>
        {
            Change::Swap(i, j)
        }
        ([arg], None) if ty == WORD && arg.core() == WORD && *x == json!(["param", 1]) => {
            Change::Set(i)
        }
        ([arg], None) if ty == WORD && arg.core() == c::Type::Record(root) => {
            let from = (0..fields.len())
                .find(|&j| fields[j].ty.core() == WORD && *x == field(j, 1))
                .ok_or(BODY)?;
            Change::Copy { from, to: i }
        }
        // Keep the original two-store rule for a scalar replacement
        // paired with a copy of the old word into a sibling.
        ([arg], Some(_)) if arg.core() == WORD && fields.iter().all(|f| f.ty.core() == WORD) => {
            return super::schedule(decl, records);
        }
        _ => return Err(BODY.into()),
    };
    if changed.next().is_some() {
        return Err(BODY.into());
    }
    Ok((root, Update::Flat(change)))
}

pub(super) fn offset(source: &l::Source, d: &l::Declaration, body: &c::Function) -> Result<()> {
    use crate::scalar_core::dispatch_prefix::nominals;
    let bad = "expected an independent checked u32 offset beside a mutable record";
    if !d.item_meta.attr_info.public
        || d.src != "Normal"
        || !nominals::closed_local(d)
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
    {
        return Err(bad.into());
    }
    super::super::offset::authenticate(source, d, body).map_err(|_| bad.into())
}
