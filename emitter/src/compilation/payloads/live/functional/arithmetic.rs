//! A source-bound checked u32 expression reads one or two fields in order.
//! Retain receiver identity and each observation, even if two parameters
//! happen to be the same JavaScript object.
use super::*;

const BAD: &str = "expected matching checked u32 operands and live record reads";
const ROW: Type = Type::Record(c::RecordId(0));

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Argument(usize),
    Field(usize, usize),
    Literal(u32),
}
#[derive(Debug, PartialEq, Eq)]
struct Role {
    op: c::Arithmetic,
    left: Operand,
    right: Operand,
}

// By-value reconstruction and an untouched receiver can have exactly the
// same pure trees as an exchange and a store followed by a reload. Neither
// permits mutation. Match the complete source block, not just its return.
#[derive(Debug, PartialEq, Eq)]
enum ResultPlan {
    Arithmetic(Role),
    Transfer,
    Fresh(usize, usize),
    Argument,
    Choice(usize, usize),
}

// Keep the two branch projections distinct. Only the selected arm can
// observe a property, even when a getter throws or changes the receiver.
fn choice(body: &c::Function) -> Result<ResultPlan> {
    let [head, first, second] = body.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let [(receiver, ROW), (selector, Type::Bool)] = *head.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let c::Terminator::Branch { condition, yes, no } = &head.terminator else {
        return Err(BAD.into());
    };
    if body.parameters != [ROW, Type::Bool]
        || body.result != WORD
        || *condition != selector
        || !head.instructions.is_empty()
        || yes.target.0 != 1
        || no.target.0 != 2
    {
        return Err(BAD.into());
    }
    let arm = |block: &c::Block, edge: &c::Edge| -> Result<usize> {
        // LLBC carries the original bool and sometimes one copy. Both
        // must be the same unused selector. No computed edge arguments.
        let args = &edge.arguments;
        if !(2..=3).contains(&args.len())
            || args[0] != receiver
            || args[1..].iter().any(|&v| v != selector)
            || block.parameters.len() != args.len()
            || block.parameters[0].1 != ROW
            || block.parameters[1..].iter().any(|p| p.1 != Type::Bool)
        {
            return Err(BAD.into());
        }
        let [read] = block.instructions.as_slice() else {
            return Err(BAD.into());
        };
        let Op::RecordField { record, field } = read.operation else {
            return Err(BAD.into());
        };
        if record != block.parameters[0].0
            || !matches!(block.terminator,c::Terminator::Return(v) if v==read.result)
        {
            return Err(BAD.into());
        }
        Ok(field)
    };
    Ok(ResultPlan::Choice(arm(first, yes)?, arm(second, no)?))
}

fn plan_for(body: &c::Function) -> Result<ResultPlan> {
    if body.parameters == [ROW, Type::Bool] {
        return choice(body);
    }
    let [block] = body.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let c::Terminator::Return(result) = block.terminator else {
        return Err(BAD.into());
    };
    if body.parameters == [ROW, WORD] && body.result == WORD && block.instructions.is_empty() {
        let [(_, ROW), (input, WORD)] = *block.parameters.as_slice() else {
            return Err(BAD.into());
        };
        return (result == input)
            .then_some(ResultPlan::Argument)
            .ok_or_else(|| BAD.into());
    }
    if body.result != ROW {
        return role(body).map(ResultPlan::Arithmetic);
    }
    let [(receiver, ROW)] = *block.parameters.as_slice() else {
        return Err(BAD.into());
    };
    if body.parameters == [ROW] && block.instructions.is_empty() && receiver == result {
        return Ok(ResultPlan::Transfer);
    }
    let [a, b, out] = block.instructions.as_slice() else {
        return Err(BAD.into());
    };
    let (
        Op::RecordField {
            record: first,
            field: i,
        },
        Op::RecordField {
            record: second,
            field: j,
        },
        Op::Record { record, fields },
    ) = (&a.operation, &b.operation, &out.operation)
    else {
        return Err(BAD.into());
    };
    if body.parameters != [ROW]
        || *first != receiver
        || *second != receiver
        || i == j
        || *record != c::RecordId(0)
        || fields.as_slice() != [a.result, b.result]
        || out.result != result
    {
        return Err(BAD.into());
    }
    Ok(ResultPlan::Fresh(*i, *j))
}

fn role(body: &c::Function) -> Result<Role> {
    let [block] = body.blocks.as_slice() else {
        return Err(BAD.into());
    };
    if !matches!(
        body.parameters.as_slice(),
        [ROW] | [ROW, ROW] | [ROW, WORD] | [WORD]
    ) || body.result != WORD
        || block
            .parameters
            .iter()
            .map(|(_, ty)| ty)
            .ne(&body.parameters)
    {
        return Err(BAD.into());
    }
    let mut words = BTreeMap::new();
    for (i, &(id, ty)) in block.parameters.iter().enumerate() {
        if ty == WORD {
            words.insert(id, Operand::Argument(i));
        }
    }
    let mut reads = vec![];
    let Some((step, before)) = block.instructions.split_last() else {
        return Err(BAD.into());
    };
    for item in before {
        let input = match item.operation {
            Op::RecordField { record, field } => {
                let i = block
                    .parameters
                    .iter()
                    .position(|p| *p == (record, ROW))
                    .ok_or(BAD)?;
                let input = Operand::Field(i, field);
                reads.push(input);
                input
            }
            Op::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value,
            }) => Operand::Literal(u32::try_from(value).map_err(|_| BAD)?),
            _ => return Err(BAD.into()),
        };
        if words.insert(item.result, input).is_some() {
            return Err(BAD.into());
        }
    }
    let Op::Binary {
        ty: c::UInt::U32,
        op: op @ (c::Arithmetic::Add | c::Arithmetic::Sub),
        overflow: c::Overflow::Checked,
        left,
        right,
    } = step.operation
    else {
        return Err(BAD.into());
    };
    if !matches!(block.terminator,c::Terminator::Return(v) if v==step.result) {
        return Err(BAD.into());
    }
    let left = *words.get(&left).ok_or(BAD)?;
    let right = *words.get(&right).ok_or(BAD)?;
    // Do not treat a shared local or a dead read as two property accesses.
    let valid = match (body.parameters.as_slice(), left, right) {
        ([ROW], Operand::Field(0, a), Operand::Field(0, b)) => a != b,
        ([ROW, ROW], Operand::Field(0, _), Operand::Field(1, _)) => true,
        ([ROW, WORD], Operand::Field(0, _), Operand::Argument(1)) => true,
        ([WORD], Operand::Argument(0), Operand::Literal(_)) => true,
        _ => false,
    };
    if !valid
        || reads.iter().copied().ne([left, right]
            .into_iter()
            .filter(|v| matches!(v, Operand::Field(..))))
        || before.len() != reads.len() + usize::from(matches!(right, Operand::Literal(_)))
    {
        return Err(BAD.into());
    }
    Ok(Role { op, left, right })
}

pub(super) fn compile(input: &[u8], spec: crate::compilation::Manifest) -> Result<LiveUnit> {
    let n = spec.roots.len();
    let mut selected = BTreeSet::new();
    if !matches!(spec.boundary, crate::compilation::BoundarySpec::Scalars)
        || n == 0
        || n > 128
        || spec.exports.len() != n
        || !spec
            .exports
            .iter()
            .all(|e| e.function < n && selected.insert(e.function))
    {
        return Err(BAD.into());
    }
    let (program, source, names) = crate::aeneas_core::products::arithmetic(
        input,
        &spec.roots,
        spec.source_artifacts.as_ref(),
    )?;
    bound(program, source, names, spec)
}

impl LiveUnit {
    // Only the companion admitted by the optional-record exporter. The
    // caller authenticated the unsplit document. Recheck the two formal
    // positions and bind the reads to that same source and nominal row.
    pub(in crate::compilation) fn field_sums(
        program: crate::compilation::Program,
        source: l::Source,
        nominal: String,
        spec: crate::compilation::Manifest,
    ) -> Result<Self> {
        if !(1..=128).contains(&spec.roots.len())
            || !crate::compilation::ordered_direct(&spec)
            || !matches!(spec.boundary, crate::compilation::BoundarySpec::Scalars)
            || program.records.len() != 1
            || !program.enums.is_empty()
        {
            return Err(BAD.into());
        }
        for f in &program.functions {
            if f.parameters != [ROW, ROW] || role(f)?.op != c::Arithmetic::Add {
                return Err(BAD.into());
            }
        }
        bound(program, source, vec![nominal], spec)
    }
}

pub(super) fn bound(
    program: crate::compilation::Program,
    source: l::Source,
    names: Vec<String>,
    mut spec: crate::compilation::Manifest,
) -> Result<LiveUnit> {
    let n = spec.roots.len();
    let namespace = spec.roots[0].split_once('.').ok_or(BAD)?.0.to_owned();
    spec.roots = result_roots(&spec.roots)?;
    let mut ctx = prepare(&source, &spec, true)?;
    if ctx.queue.len() != n
        || program.functions.len() != n
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_extern)
    {
        return Err(BAD.into());
    }
    for (i, f) in program.functions.iter().enumerate() {
        let Work::Source(id) = ctx.queue[i] else {
            return Err(BAD.into());
        };
        let d = ctx.function(id)?;
        let flow = flow::lower(&mut ctx, d, None)?;
        if nested::matches_role(f, &program.records, &flow, &ctx.records)? {
            if !d.signature["inputs"][0]["Untagged"]["Adt"].is_object() {
                return Err(BAD.into());
            }
            continue;
        }
        let plan = plan_for(f)?;
        if f.parameters != flow.parameters
            || f.result != flow.result
            || plan != plan_for(&flow)?
            || (plan == ResultPlan::Transfer && !direct_move(d))
            || (!matches!(plan, ResultPlan::Arithmetic(_))
                && !d.signature["inputs"][0]["Untagged"]["Adt"].is_object())
        {
            return Err(BAD.into());
        }
    }
    if ctx.queue.len() != n
        || !ctx.sums.is_empty()
        || !ctx.tuples.is_empty()
        || !ctx.enums.layouts.is_empty()
    {
        return Err(BAD.into());
    }
    nested::layouts(&ctx, &namespace, &names, &program.records).map_err(|_| BAD)?;
    finish(program, spec, Family::Arithmetic)
}

pub(super) fn transfer(body: &c::Function) -> bool {
    matches!(plan_for(body), Ok(ResultPlan::Transfer))
}

pub(super) fn specialize(body: &mut c::Function, plan: &mut Plan) -> Result<()> {
    if plan_for(body)? == ResultPlan::Transfer {
        return Err(BAD.into());
    }
    let parent = c::RecordId(0);
    let wire = Type::WireRecord(parent);
    for parameter in &mut body.parameters {
        if *parameter == ROW {
            *parameter = wire;
        }
    }
    for block in &mut body.blocks {
        for (_, ty) in &mut block.parameters {
            if *ty == ROW {
                *ty = wire;
            }
        }
        for step in &mut block.instructions {
            if let Op::RecordField { record, field } = step.operation {
                step.operation = plan.operation(
                    Observation::Field {
                        parent,
                        variant: None,
                        index: field,
                    },
                    vec![record],
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_binary_operands_require_two_distinct_ordered_reads() {
        let read = |field, result| c::Instruction {
            result: Id(result),
            operation: Op::RecordField {
                record: Id(0),
                field,
            },
        };
        let mut body = c::Function {
            parameters: vec![ROW],
            result: WORD,
            blocks: vec![c::Block {
                parameters: vec![(Id(0), ROW)],
                instructions: vec![
                    read(0, 1),
                    read(1, 2),
                    c::Instruction {
                        result: Id(3),
                        operation: Op::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Sub,
                            overflow: c::Overflow::Checked,
                            left: Id(1),
                            right: Id(2),
                        },
                    },
                ],
                terminator: c::Terminator::Return(Id(3)),
            }],
        };
        let expected = Role {
            op: c::Arithmetic::Sub,
            left: Operand::Field(0, 0),
            right: Operand::Field(0, 1),
        };
        assert_eq!(role(&body).unwrap(), expected);
        // The subtraction is unchanged but its getters would run in reverse.
        body.blocks[0].instructions.swap(0, 1);
        assert!(role(&body).is_err());
        body.blocks[0].instructions.swap(0, 1);
        // A dead read remains observable. A repeated field is not a second
        // independent source field either.
        body.blocks[0].instructions.insert(1, read(0, 4));
        assert!(role(&body).is_err());
        body.blocks[0].instructions.remove(1);
        body.blocks[0].instructions[1] = read(0, 2);
        assert!(role(&body).is_err());
        body.blocks[0].instructions[1] = read(1, 2);
        assert_eq!(role(&body).unwrap(), expected);
        body.blocks[0].terminator = c::Terminator::Return(Id(1));
        assert!(role(&body).is_err());
    }
}
