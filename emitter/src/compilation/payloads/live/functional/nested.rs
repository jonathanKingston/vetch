//! Aeneas may number the parent before the child. Charon's product
//! reader registers the child first. Compare nominal layouts through
//! their source names, never through the coincidence of ordinal IDs.
use super::*;
const BAD: &str = "expected matching nested word projections in source order";

pub(super) fn layouts(
    ctx: &Context<'_>,
    ns: &str,
    names: &[String],
    records: &[c::RecordLayout],
) -> Result<()> {
    if names.len() != records.len()
        || ctx.records.len() != records.len()
        || ctx.nominal.len() != names.len()
    {
        return Err(BAD.into());
    }
    let mut map = BTreeMap::new();
    for (&id, &old) in &ctx.nominal {
        let decl = ctx
            .source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(BAD)?;
        let name = local_name(ctx.source, &decl.item_meta)?;
        let qualified = format!("{ns}.{name}");
        let index = names.iter().position(|s| s == &qualified).ok_or(BAD)?;
        if map.insert(old, c::RecordId(index)).is_some() {
            return Err(BAD.into());
        }
    }
    if map.values().collect::<BTreeSet<_>>().len() != records.len() {
        return Err(BAD.into());
    }
    for (i, layout) in ctx.records.iter().enumerate() {
        let id = map.get(&c::RecordId(i)).ok_or(BAD)?;
        let mut actual = layout.clone();
        for field in &mut actual.fields {
            if let Type::Record(child) = field.ty {
                field.ty = Type::Record(*map.get(&child).ok_or(BAD)?);
            }
        }
        if actual != records[id.0] {
            return Err(BAD.into());
        }
    }
    Ok(())
}

fn pair(f: &c::Function, records: &[c::RecordLayout]) -> Option<(c::RecordId, c::RecordId)> {
    let [Type::Record(root)] = *f.parameters.as_slice() else {
        return None;
    };
    let fields = &records.get(root.0)?.fields;
    let Type::Record(child) = fields.first()?.ty else {
        return None;
    };
    fields
        .iter()
        .all(|x| x.ty == Type::Record(child))
        .then_some((root, child))
}

#[derive(PartialEq, Eq)]
struct PathSum {
    left: (usize, usize),
    right: (usize, usize),
    operation: c::Arithmetic,
}

fn role(f: &c::Function) -> Result<PathSum> {
    let [block] = f.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let [(arg, ty)] = *block.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let [a, x, b, y, sum] = block.instructions.as_slice() else {
        return Err(BAD.into());
    };
    let projection = |step: &c::Instruction, receiver: c::ValueId| -> Result<usize> {
        match step.operation {
            Op::RecordField { record, field } if record == receiver => Ok(field),
            _ => Err(BAD.into()),
        }
    };
    let left = (projection(a, arg)?, projection(x, a.result)?);
    let right = (projection(b, arg)?, projection(y, b.result)?);
    let Op::Binary {
        ty: c::UInt::U32,
        op: operation @ (c::Arithmetic::Add | c::Arithmetic::Sub),
        overflow: c::Overflow::Checked,
        left: first,
        right: second,
    } = sum.operation
    else {
        return Err(BAD.into());
    };
    if f.parameters != [ty]
        || f.result != WORD
        || left.0 == right.0
        || first != x.result
        || second != y.result
        || !matches!(block.terminator,c::Terminator::Return(id) if id==sum.result)
    {
        return Err(BAD.into());
    }
    Ok(PathSum {
        left,
        right,
        operation,
    })
}

pub(super) fn matches_role(
    body: &c::Function,
    records: &[c::RecordLayout],
    original: &c::Function,
    source: &[c::RecordLayout],
) -> Result<bool> {
    match (pair(body, records), pair(original, source)) {
        (None, None) => Ok(false),
        (Some(_), Some(_)) if role(body)? == role(original)? => Ok(true),
        _ => Err(BAD.into()),
    }
}

pub(super) fn specialize(
    body: &mut c::Function,
    records: &[c::RecordLayout],
    plan: &mut Plan,
) -> Result<bool> {
    let Some((root, child)) = pair(body, records) else {
        return Ok(false);
    };
    role(body)?;
    let block = &mut body.blocks[0];
    body.parameters[0] = Type::WireRecord(root);
    block.parameters[0].1 = Type::WireRecord(root);
    for (step, parent) in block
        .instructions
        .iter_mut()
        .zip([root, child, root, child])
    {
        let Op::RecordField { record, field } = step.operation else {
            return Err(BAD.into());
        };
        step.operation = plan.operation(
            Observation::Field {
                parent,
                variant: None,
                index: field,
            },
            vec![record],
        );
    }
    Ok(true)
}
