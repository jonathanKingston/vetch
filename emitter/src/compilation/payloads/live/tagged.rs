//! Live observations for unary or binary matches, optionally behind one forwarding
//! call. Recover the same selected computation from both validated Core
//! graphs. Only the Aeneas computation is specialized for publication.
//! The Rust graph additionally witnesses the order and number of reads.
use super::*;

mod mapping;
mod pairs;
use crate::aeneas_core::{self, word_outputs::ObservationMode};
use c::{Block, Edge, Function, Instruction, Terminator as End};

const BAD: &str = "expected one guarded match on the original payload argument";
const OUTER: c::RecordId = c::RecordId(0);
const INPUT: Type = Type::WireRecord(OUTER);

#[derive(Debug, PartialEq, Eq)]
enum Arm {
    Literal(u32),
    Field(usize),
    Add(usize, usize),
    Map(mapping::Mapping),
}

// Every declaration here has one argument. For a helper, the public body
// must be just the checked call, with its result returned unmodified.
fn forward(f: &Function) -> Result<()> {
    let [b] = f.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let [(arg, _)] = b.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let [
        Instruction {
            result,
            operation:
                Op::Call {
                    function: c::FunctionId(1),
                    arguments,
                },
        },
    ] = b.instructions.as_slice()
    else {
        return Err(BAD.into());
    };
    if arguments.as_slice() != [*arg] || !matches!(b.terminator,End::Return(x) if x==*result) {
        return Err(BAD.into());
    }
    Ok(())
}

fn arm(b: &Block, row: Id, source: bool) -> Result<Arm> {
    let End::Return(out) = b.terminator else {
        return Err(BAD.into());
    };
    if let [
        Instruction {
            result,
            operation:
                Op::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value,
                }),
        },
    ] = b.instructions.as_slice()
        && *result == out
    {
        return Ok(Arm::Literal(u32::try_from(*value).map_err(|_| BAD)?));
    }
    let read = |x: &Instruction| match x.operation {
        Op::RecordField { record, field } if record == row => Ok((x.result, field)),
        _ => Err(BAD.to_owned()),
    };
    let Some((last, reads)) = b.instructions.split_last() else {
        return Err(BAD.into());
    };
    if last.result != out {
        return Err(BAD.into());
    }
    if reads.is_empty() {
        return Ok(Arm::Field(read(last)?.1));
    }
    let Op::Binary {
        ty: c::UInt::U32,
        op: c::Arithmetic::Add,
        overflow: c::Overflow::Checked,
        left,
        right,
    } = last.operation
    else {
        return Err(BAD.into());
    };
    match reads {
        [a] if left == a.result && right == left => {
            let (_, i) = read(a)?;
            Ok(Arm::Add(i, i))
        }
        [a, b] if a.result == left && b.result == right => {
            let (_, i) = read(a)?;
            let (_, j) = read(b)?;
            // Duplicate functional uses denote one bound match variable.
            // Two distinct Rust reads would have a different observable order.
            if source && i == j {
                return Err("repeated source field observation".into());
            }
            Ok(Arm::Add(i, j))
        }
        _ => Err(BAD.into()),
    }
}

fn roles(f: &Function, count: usize, source: bool, mapping: bool) -> Result<Vec<Arm>> {
    let check = |b: &Block, row| {
        if mapping {
            mapping::arm(f, b, row, count, source)
        } else {
            arm(b, row, source)
        }
    };
    let mut dispatch = f.blocks.first().ok_or(BAD)?;
    let block = |e: &Edge| f.blocks.get(e.target.0).ok_or(BAD);
    let mut arms = vec![];
    for i in 0..count {
        let [(arg, _)] = dispatch.parameters.as_slice() else {
            return Err(BAD.into());
        };
        let [
            Instruction {
                result,
                operation: Op::RecordField { record, field },
            },
        ] = dispatch.instructions.as_slice()
        else {
            return Err(BAD.into());
        };
        let End::MatchOptionalRecord { option, some, none } = &dispatch.terminator else {
            return Err(BAD.into());
        };
        if arg != record
            || *field != i
            || option != result
            || some.arguments != [*arg]
            || none.arguments != [*arg]
        {
            return Err(BAD.into());
        }
        let selected = block(some)?;
        let [(row, _), (original, _)] = selected.parameters.as_slice() else {
            return Err(BAD.into());
        };
        if source {
            arms.push(check(selected, *row)?);
        } else {
            // The functional lowering moves the Some payload behind the
            // original parameter. Validate the entire permutation.
            let End::Jump(edge) = &selected.terminator else {
                return Err(BAD.into());
            };
            if !selected.instructions.is_empty() || edge.arguments != [*original, *row] {
                return Err(BAD.into());
            }
            let target = block(edge)?;
            let [_, (value, _)] = target.parameters.as_slice() else {
                return Err(BAD.into());
            };
            arms.push(check(target, *value)?);
        }
        dispatch = block(none)?;
    }
    if !dispatch.instructions.is_empty()
        || !matches!(dispatch.terminator, End::Trap(c::Trap::Explicit))
    {
        return Err(BAD.into());
    }
    Ok(arms)
}

// Match on a single captured tag. Only the selected arm observes its
// fields, with one read per bound variable and checked arithmetic last.
fn kernel(plan: &mut Plan, arms: &[Arm], result: Type) -> Function {
    let mut blocks = vec![];
    let mut next = 0;
    let mut fresh = || {
        next += 1;
        Id(next - 1)
    };
    let word = |n: u32| {
        Op::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: n.into(),
        })
    };
    for (i, arm) in arms.iter().enumerate() {
        let (receiver, tag, literal, condition) = (fresh(), fresh(), fresh(), fresh());
        let mut parameters = vec![(receiver, INPUT)];
        let mut instructions = vec![];
        if i == 0 {
            instructions.push(Instruction {
                result: tag,
                operation: plan.operation(Observation::Tag(OUTER), vec![receiver]),
            });
        } else {
            parameters.push((tag, WORD));
        }
        instructions.push(Instruction {
            result: literal,
            operation: word(i as u32),
        });
        instructions.push(Instruction {
            result: condition,
            operation: Op::Compare {
                ty: WORD,
                op: c::Comparison::Equal,
                left: tag,
                right: literal,
            },
        });
        blocks.push(Block {
            parameters,
            instructions,
            terminator: End::Branch {
                condition,
                yes: Edge {
                    target: c::BlockId(2 * i + 1),
                    arguments: vec![receiver],
                },
                no: Edge {
                    target: c::BlockId(2 * i + 2),
                    arguments: vec![receiver, tag],
                },
            },
        });
        let arg = fresh();
        let mut instructions = vec![];
        let mut get = |index| {
            let result = fresh();
            let field = Observation::Field {
                parent: OUTER,
                variant: Some(i),
                index,
            };
            instructions.push(Instruction {
                result,
                operation: plan.operation(field, vec![arg]),
            });
            result
        };
        let result = match *arm {
            Arm::Literal(n) => {
                let result = fresh();
                instructions.push(Instruction {
                    result,
                    operation: word(n),
                });
                result
            }
            Arm::Field(field) => get(field),
            Arm::Map(ref m) => {
                let values = m.capture(get);
                m.construct(arms.len(), values, |operation| {
                    let result = fresh();
                    instructions.push(Instruction { result, operation });
                    result
                })
            }
            Arm::Add(i, j) => {
                let left = get(i);
                let right = if i == j { left } else { get(j) };
                let result = fresh();
                instructions.push(Instruction {
                    result,
                    operation: Op::Binary {
                        ty: c::UInt::U32,
                        op: c::Arithmetic::Add,
                        overflow: c::Overflow::Checked,
                        left,
                        right,
                    },
                });
                result
            }
        };
        blocks.push(Block {
            parameters: vec![(arg, INPUT)],
            instructions,
            terminator: End::Return(result),
        });
    }
    blocks.push(Block {
        parameters: vec![(fresh(), INPUT), (fresh(), WORD)],
        instructions: vec![],
        terminator: End::Trap(c::Trap::Explicit),
    });
    Function {
        parameters: vec![INPUT],
        result,
        blocks,
    }
}

pub fn compile_tagged_reads(input: &[u8], spec: &[u8]) -> Result<LiveUnit> {
    compile_match(input, spec, ObservationMode::Read)
}

pub fn compile_tagged_maps(input: &[u8], spec: &[u8]) -> Result<LiveUnit> {
    compile_match(input, spec, ObservationMode::Map)
}

pub fn compile_tagged_pairs(input: &[u8], spec: &[u8]) -> Result<LiveUnit> {
    compile_match(input, spec, ObservationMode::Pair)
}

fn compile_match(input: &[u8], spec: &[u8], mode: ObservationMode) -> Result<LiveUnit> {
    let mapping = mode == ObservationMode::Map;
    let pairs = mode == ObservationMode::Pair;
    let mut spec = checked_manifest(spec)?;
    let ([root], [export]) = (spec.roots.as_slice(), spec.exports.as_slice()) else {
        return Err(BAD.into());
    };
    if !matches!(spec.boundary, crate::compilation::BoundarySpec::Scalars) || export.function != 0 {
        return Err(BAD.into());
    }
    let (source, nominal, names, mut program) =
        aeneas_core::word_outputs::read(input, mode, &spec.roots, spec.source_artifacts.as_ref())?;
    let ns = root.split_once('.').ok_or(BAD)?.0.to_owned();
    spec.roots = result_roots(&spec.roots)?;
    let mut ctx = prepare(&source, &spec, false)?;
    let mut witness = vec![];
    for name in &names {
        let Some(Work::Source(id)) = ctx.queue.get(witness.len()).copied() else {
            return Err(BAD.into());
        };
        if aeneas_core::qualified_rust_declaration(&ns, &source, id).as_ref() != Some(name) {
            return Err(BAD.into());
        }
        let d = ctx.function(id)?;
        let (params, output) = ctx.signature(d)?;
        let result = if mapping {
            let [Ty::Owned(Type::Record(id))] = params.as_slice() else {
                return Err(BAD.into());
            };
            Ty::Owned(Type::Record(*id))
        } else {
            Ty::Owned(WORD)
        };
        if pairs {
            if output != result
                || !matches!(params.as_slice(), [Ty::Owned(Type::Record(a)), Ty::Owned(Type::Record(b))] if a == b)
            {
                return Err(BAD.into());
            }
        } else if output != result
            || !matches!(
                params.as_slice(),
                [Ty::Owned(Type::Record(_)) | Ty::Shared(Type::Record(_))]
            )
            || (witness.is_empty() && matches!(params[0], Ty::Shared(_)))
        {
            return Err(BAD.into());
        }
        witness.push(flow::lower(&mut ctx, d, None)?);
    }
    if ctx.queue.len() != names.len()
        || program.functions.len() != names.len()
        || !program.enums.is_empty()
    {
        return Err(BAD.into());
    }
    let [Type::Record(outer), ..] = *witness[0].parameters.as_slice() else {
        return Err(BAD.into());
    };
    let count = outer.0;
    let profile = c::PointerWidth::Bits64;
    let original = c::CompilationUnit::validate_with_layouts(
        witness,
        vec![c::Export {
            name: export.name.clone(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        profile,
        ctx.records.clone(),
        vec![],
    )
    .map_err(|e| e.to_string())?;
    if pairs && !ctx.tuples.is_empty() {
        // The local (x, y) tuple does not participate in the public layout.
        // Drop its schema only after validating the entire source graph.
        if ctx.tuples.as_slice() != [c::RecordId(count + 1)]
            || ctx.records.len() != count + 2
            || ctx.records[count + 1]
                .fields
                .iter()
                .map(|f| f.ty)
                .ne([Type::Record(outer); 2])
        {
            return Err(BAD.into());
        }
        ctx.tuples.pop();
        ctx.records.pop();
    }
    word_outputs::labels(ctx, &ns, nominal, outer, &mut program.records)?;
    let pure = crate::compilation::close_program(program, profile, spec, vec![], None)?;
    if names.len() == 2 {
        forward(original.functions()[0].ir())?;
        forward(pure.functions()[0].ir())?;
    }
    if (mapping || pairs)
        && pure
            .records()
            .iter()
            .skip(1)
            .any(|r| r.fields.iter().any(|field| field.ty != WORD))
    {
        return Err(BAD.into());
    }
    let observer = names.len() - 1;
    let functional = pure.functions()[observer].ir();
    let source = original.functions()[observer].ir();
    let mut functions = pure
        .functions()
        .iter()
        .map(|f| f.ir().clone())
        .collect::<Vec<_>>();
    let mut plan = Plan::default();
    plan.roots.insert(0, c::FunctionId(functions.len()));
    let observed = if pairs {
        pairs::kernel(&mut plan, functional, source, count)?
    } else {
        let arms = roles(functional, count, false, mapping)?;
        if roles(source, count, true, mapping)? != arms {
            return Err("functional arms disagree with source payload observations".into());
        }
        kernel(&mut plan, &arms, functions[0].result)
    };
    functions.push(observed);
    let sums = BTreeMap::from([(OUTER, Sum::Tagged)]);
    let capabilities = plan
        .effects
        .iter()
        .enumerate()
        .map(|(i, op)| {
            op.contract(i, pure.records(), &sums)
                .map_err(|e| e.to_string())
        })
        .collect::<Result<Vec<_>>>()?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        pure.exports().to_vec(),
        pure.boundary(),
        profile,
        pure.records().to_vec(),
        vec![],
        capabilities,
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit { core, sums };
    unit.check_boundary(false)?;
    Ok(LiveUnit { unit, plan })
}
