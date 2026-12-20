//! Closed scalar matches on live Rust Options. Pure Aeneas supplies the
//! result. The original LLBC match independently authorizes the projection.
use super::*;
use crate::{compilation::Program, llbc};
use c::{Operation as Op, Terminator as End, Type};
use serde_json::json;

const INVALID: &str = "expected a checked word Option input and scalar fallback";
const MISMATCH: &str = "Aeneas Option input disagrees with the checked Rust match";
const FLAG: Type = Type::Option(c::OptionPayload::Bool);
const U32: Type = Type::UInt(c::UInt::U32);
const WORD: Type = Type::Option(c::OptionPayload::UInt(c::UInt::U32));

#[derive(PartialEq, Debug)]
pub(crate) enum Plan {
    Fallback(c::Value),
    FirstPresent(bool),
    Add(c::Value),
    AddPayload,
}

fn literal(node: &Value, ty: Type) -> Result<c::Value> {
    match (parts(node)?, ty) {
        (("boolean", [n]), Type::Bool) => Ok(c::Value::Bool(n.as_bool().ok_or(INVALID)?)),
        (("literal", [n]), U32) => Ok(c::Value::UInt {
            ty: c::UInt::U32,
            value: n
                .as_u64()
                .filter(|n| u32::try_from(*n).is_ok())
                .ok_or(INVALID)?,
        }),
        (("signed_literal", [n]), Type::I32) => Ok(c::Value::I32(
            n.as_i64()
                .and_then(|n| i32::try_from(n).ok())
                .ok_or(INVALID)?,
        )),
        _ => Err(INVALID.into()),
    }
}

fn missing_arm(body: &Value, parameter: usize) -> Result<&Value> {
    let ("match_option", [subject, no, yes]) = parts(body)? else {
        return Err(INVALID.into());
    };
    if *subject != json!(["param", parameter]) || *yes != json!(["ret", ["local", 0]]) {
        return Err(INVALID.into());
    }
    Ok(no)
}

fn fallback(body: &Value, ty: Type) -> Result<c::Value> {
    let ("ret", [value]) = parts(body)? else {
        return Err(INVALID.into());
    };
    literal(value, ty)
}

fn plan(f: &Declaration) -> Result<Plan> {
    let ty = f.result.core();
    match f.parameters.as_slice() {
        [param] if matches!(param.core(), Type::Option(payload) if payload.ty() == ty) => {
            Ok(Plan::Fallback(fallback(missing_arm(&f.body, 0)?, ty)?))
        }
        [left, right] if left.core() == FLAG && right.core() == FLAG && ty == Type::Bool => {
            let second = missing_arm(&f.body, 0)?;
            let c::Value::Bool(value) = fallback(missing_arm(second, 1)?, ty)? else {
                return Err(INVALID.into());
            };
            Ok(Plan::FirstPresent(value))
        }
        [param] if param.core() == WORD && ty == WORD => {
            if f.body
                != json!([
                    "match_option",
                    ["param", 0],
                    ["ret", ["none", "u32"]],
                    [
                        "bind",
                        "u32",
                        ["add", ["local", 0], ["local", 0]],
                        ["ret", ["some", ["local", 1]]]
                    ]
                ])
            {
                return Err(INVALID.into());
            }
            Ok(Plan::AddPayload)
        }
        [param] if param.core() == U32 && ty == U32 => {
            let ("add", [subject, increment]) = parts(&f.body)? else {
                return Err(INVALID.into());
            };
            if *subject != json!(["param", 0]) {
                return Err(INVALID.into());
            }
            Ok(Plan::Add(literal(increment, ty)?))
        }
        _ => Err(INVALID.into()),
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(llbc::Source, Program, Vec<Plan>)> {
    let inner = input
        .strip_prefix(br#"{"live_aeneas_option_input":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let d: Document<Declaration<Value, Value>> =
        serde_json::from_slice(inner).map_err(|_| INVALID)?;
    if d.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || !d.hosts.is_empty()
        || !d.records.is_empty()
        || !d.enums.is_empty()
        || d.functions.iter().map(|f| &f.name).ne(roots)
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(d.source_target.as_ref(), artifacts)?;
    let functions = d
        .functions
        .into_iter()
        .map(|f| {
            Ok(Declaration {
                name: f.name,
                body: f.body,
                result: checked_words::ty(&f.result)?,
                parameters: f
                    .parameters
                    .iter()
                    .map(|ty| {
                        if *ty == json!({"option":"bool"}) {
                            Ok(Scalar::Option {
                                option: OptionPayload::Bool,
                            })
                        } else {
                            checked_words::ty(ty)
                        }
                    })
                    .collect::<Result<_>>()?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let plans = functions.iter().map(plan).collect::<Result<Vec<_>>>()?;
    if !plans.iter().any(|p| {
        matches!(
            p,
            Plan::Fallback(_) | Plan::FirstPresent(_) | Plan::AddPayload
        )
    }) {
        return Err(INVALID.into());
    }
    let program = lower_scalar_document(
        Document {
            version: d.version,
            functions,
            records: d.records,
            enums: d.enums,
            hosts: d.hosts,
            source_target: d.source_target,
        },
        roots,
        Features::CheckedWords,
    )?;
    Ok((source, program, plans))
}

// The original match must actually bind the Some arm payload. A tag-only
// branch has a different getter schedule even if a pure example agrees.
fn witness(ir: &c::Function) -> Option<Plan> {
    let entry = ir.blocks.first()?;
    if entry.parameters.len() == 2 {
        return first_present(ir, entry);
    }
    let &[(input, ty)] = entry.parameters.as_slice() else {
        return None;
    };
    let ins = &entry.instructions;
    if ty == U32 && ir.result == U32 && ir.blocks.len() == 1 {
        let [arg, amount, sum, ret] = ins.as_slice() else {
            return None;
        };
        let Op::Literal(n) = &amount.operation else {
            return None;
        };
        if matches!(arg.operation, Op::Copy(x) if x == input)
            && matches!(sum.operation, Op::Binary { ty:c::UInt::U32, op:c::Arithmetic::Add,
                overflow:c::Overflow::Checked, left, right } if left == arg.result && right == amount.result)
            && matches!(ret.operation, Op::Copy(x) if x == sum.result)
            && matches!(entry.terminator, End::Return(x) if x == ret.result)
        {
            return Some(Plan::Add(n.clone()));
        }
        return None;
    }
    if ty == WORD && ir.result == WORD {
        return payload_add(ir, entry, input);
    }
    let Type::Option(payload) = ty else {
        return None;
    };
    if ir.blocks.len() != 3 || ir.result != payload.ty() {
        return None;
    }
    let missing = payload_or_next(ir, entry, input)?;
    fallback_value(ir.blocks.get(missing.target.0)?).map(Plan::Fallback)
}

// Match only a checked self-add on the value captured by the Some edge.
// Re-reading the receiver for either operand would observe a live getter twice.
fn payload_add(ir: &c::Function, entry: &c::Block, input: c::ValueId) -> Option<Plan> {
    let End::MatchOptionalRecord { option, some, none } = &entry.terminator else {
        return None;
    };
    if ir.blocks.len() != 3
        || !entry.instructions.is_empty()
        || *option != input
        || some.target == none.target
        || some.target.0 == 0
        || none.target.0 == 0
    {
        return None;
    }
    let absent = ir.blocks.get(none.target.0)?;
    let [empty] = absent.instructions.as_slice() else {
        return None;
    };
    if !matches!(
        empty.operation,
        Op::OptionNone(c::OptionPayload::UInt(c::UInt::U32))
    ) || !matches!(absent.terminator, End::Return(id) if id == empty.result)
    {
        return None;
    }
    let present = ir.blocks.get(some.target.0)?;
    let &(payload, U32) = present.parameters.first()? else {
        return None;
    };
    let [a, b, sum, moved, value] = present.instructions.as_slice() else {
        return None;
    };
    (matches!(a.operation, Op::Copy(x) if x == payload)
        && matches!(b.operation, Op::Copy(x) if x == payload)
        && matches!(sum.operation, Op::Binary { ty: c::UInt::U32, op: c::Arithmetic::Add,
            overflow: c::Overflow::Checked, left, right } if left == a.result && right == b.result)
        && matches!(moved.operation, Op::Copy(x) if x == sum.result)
        && matches!(value.operation, Op::OptionSome(x) if x == moved.result)
        && matches!(present.terminator, End::Return(x) if x == value.result))
    .then_some(Plan::AddPayload)
}

// A present arm must return exactly the newly bound payload. Only on
// absence may execution continue to another read or the literal.
fn payload_or_next<'a>(
    ir: &c::Function,
    block: &'a c::Block,
    subject: c::ValueId,
) -> Option<&'a c::Edge> {
    let End::MatchOptionalRecord { option, some, none } = &block.terminator else {
        return None;
    };
    if *option != subject
        || !block.instructions.is_empty()
        || some.target == none.target
        || some.target.0 == 0
        || none.target.0 == 0
    {
        return None;
    }
    let present = ir.blocks.get(some.target.0)?;
    let [projected] = present.instructions.as_slice() else {
        return None;
    };
    let &(value, _) = present.parameters.first()?;
    (matches!(projected.operation, Op::Copy(x) if x == value)
        && matches!(present.terminator, End::Return(x) if x == projected.result))
    .then_some(none)
}

fn fallback_value(absent: &c::Block) -> Option<c::Value> {
    let [constant, fallback] = absent.instructions.as_slice() else {
        return None;
    };
    let Op::Literal(n) = &constant.operation else {
        return None;
    };
    (matches!(fallback.operation, Op::Copy(x) if x == constant.result)
        && matches!(absent.terminator, End::Return(x) if x == fallback.result))
    .then(|| n.clone())
}

// Block parameters have new IDs. Follow the edge to the second input
// explicitly so a second test of the first argument cannot pass.
fn first_present(ir: &c::Function, entry: &c::Block) -> Option<Plan> {
    let &[(left, FLAG), (right, FLAG)] = entry.parameters.as_slice() else {
        return None;
    };
    if ir.result != Type::Bool || ir.blocks.len() != 5 {
        return None;
    }
    let next = payload_or_next(ir, entry, left)?;
    if next.arguments != [left, right] {
        return None;
    }
    let second = ir.blocks.get(next.target.0)?;
    let &[(_, FLAG), (subject, FLAG)] = second.parameters.as_slice() else {
        return None;
    };
    let missing = payload_or_next(ir, second, subject)?;
    let c::Value::Bool(flag) = fallback_value(ir.blocks.get(missing.target.0)?)? else {
        return None;
    };
    Some(Plan::FirstPresent(flag))
}

// The option matcher receives typed operands. Check each erased Copy
// witness against its original primitive instance before lowering LLBC.
pub(crate) fn authenticate(source: &llbc::Source, d: &llbc::Declaration) -> Result<()> {
    use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf as leaf};
    const BAD: &str = "invalid Option input Copy witness";
    if !std::ptr::eq(nominals::function(source, d.def_id)?, d)
        || d.signature["abi"] != "Rust"
        || d.signature["is_unsafe"] != false
        || d.signature["is_variadic"] != false
    {
        return Err("expected a closed public Option input root".into());
    }
    let mut copies = [None, None, None];
    leaf::check_copies(&d.body, |place, role| {
        let scalar = &place["ty"]["Untagged"]["Scalar"];
        let (index, resolve): (usize, fn(&llbc::Source) -> Result<Value>) =
            if *scalar == json!({"Integer":{"Unsigned":"U32"}}) {
                (0, leaf::copy_u32)
            } else if *scalar == json!({"Integer":{"Signed":"I32"}}) {
                (1, leaf::copy_i32)
            } else if scalar == "Bool" {
                (2, leaf::copy_bool)
            } else {
                return Err(BAD.into());
            };
        if place["ty"] != json!({"Untagged":{"Scalar":scalar}}) {
            return Err(BAD.into());
        }
        if copies[index].is_none() {
            copies[index] = Some(resolve(source)?);
        }
        if copies[index].as_ref() != Some(role) {
            return Err(BAD.into());
        }
        Ok(())
    })
}

pub(crate) fn check(plans: &[Plan], original: Program) -> Result<()> {
    if original.functions.len() != plans.len()
        || !original.records.is_empty()
        || !original.enums.is_empty()
    {
        return Err(MISMATCH.into());
    }
    for (wanted, function) in plans.iter().zip(original.functions) {
        let checked = function
            .validate(c::PointerWidth::Bits64)
            .map_err(|e| e.to_string())?;
        if witness(checked.ir()).as_ref() != Some(wanted) {
            return Err(MISMATCH.into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::{Block, BlockId, Edge, Function, Instruction, ValueId as Id};

    #[test]
    fn ordered_flags_require_the_correct_subject_and_payload_at_each_match() {
        let pair = |first, second, absent, local| Declaration {
            name: "choose".into(),
            parameters: vec![
                Scalar::Option {
                    option: OptionPayload::Bool
                };
                2
            ],
            result: Scalar::Named(Primitive::Bool),
            body: json!([
                "match_option",
                ["param", first],
                [
                    "match_option",
                    ["param", second],
                    ["ret", ["boolean", absent]],
                    ["ret", ["local", local]]
                ],
                ["ret", ["local", 0]]
            ]),
        };
        for flag in [false, true] {
            assert_eq!(
                plan(&pair(0, 1, flag, 0)).unwrap(),
                Plan::FirstPresent(flag)
            );
        }
        for f in [
            pair(1, 0, true, 0),
            pair(0, 0, true, 0),
            pair(0, 1, false, 1),
        ] {
            assert!(plan(&f).is_err());
        }
    }

    #[test]
    fn option_arithmetic_requires_the_checked_sum_of_the_original_capture() {
        let make = |i, operation| Instruction {
            result: Id(i),
            operation,
        };
        let edge = |i| Edge {
            target: BlockId(i),
            arguments: vec![],
        };
        let mut ir = Function {
            parameters: vec![WORD],
            result: WORD,
            blocks: vec![
                Block {
                    parameters: vec![(Id(0), WORD)],
                    instructions: vec![],
                    terminator: End::MatchOptionalRecord {
                        option: Id(0),
                        none: edge(1),
                        some: edge(2),
                    },
                },
                Block {
                    parameters: vec![],
                    instructions: vec![make(
                        1,
                        Op::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                    )],
                    terminator: End::Return(Id(1)),
                },
                Block {
                    parameters: vec![(Id(2), U32)],
                    instructions: vec![
                        make(3, Op::Copy(Id(2))),
                        make(4, Op::Copy(Id(2))),
                        make(
                            5,
                            Op::Binary {
                                ty: c::UInt::U32,
                                op: c::Arithmetic::Add,
                                overflow: c::Overflow::Checked,
                                left: Id(3),
                                right: Id(4),
                            },
                        ),
                        make(6, Op::Copy(Id(5))),
                        make(7, Op::OptionSome(Id(6))),
                    ],
                    terminator: End::Return(Id(7)),
                },
            ],
        };
        let read =
            |f: &Function| witness(f.clone().validate(c::PointerWidth::Bits64).unwrap().ir());
        assert_eq!(read(&ir), Some(Plan::AddPayload));
        let mut wrapping = ir.clone();
        let Op::Binary { overflow, .. } = &mut wrapping.blocks[2].instructions[2].operation else {
            unreachable!()
        };
        *overflow = c::Overflow::Wrapping;
        assert_eq!(read(&wrapping), None);
        // The sum still executes, but the Some payload bypasses its result.
        ir.blocks[2].instructions[4].operation = Op::OptionSome(Id(2));
        assert_eq!(read(&ir), None);
    }

    #[test]
    fn live_match_requires_the_actual_payload_and_the_returned_fallback() {
        let option = Type::Option(c::OptionPayload::I32);
        let mut f = Function {
            parameters: vec![option],
            result: Type::I32,
            blocks: vec![
                Block {
                    parameters: vec![(Id(0), option)],
                    instructions: vec![],
                    terminator: End::MatchOptionalRecord {
                        option: Id(0),
                        none: Edge {
                            target: BlockId(1),
                            arguments: vec![],
                        },
                        some: Edge {
                            target: BlockId(2),
                            arguments: vec![],
                        },
                    },
                },
                Block {
                    parameters: vec![],
                    instructions: vec![
                        Instruction {
                            result: Id(1),
                            operation: Op::Literal(c::Value::I32(-4)),
                        },
                        Instruction {
                            result: Id(2),
                            operation: Op::Copy(Id(1)),
                        },
                    ],
                    terminator: End::Return(Id(2)),
                },
                Block {
                    parameters: vec![(Id(3), Type::I32)],
                    instructions: vec![Instruction {
                        result: Id(4),
                        operation: Op::Copy(Id(3)),
                    }],
                    terminator: End::Return(Id(4)),
                },
            ],
        };
        let validate = |f: &Function| f.clone().validate(c::PointerWidth::Bits64).unwrap();
        assert_eq!(
            witness(validate(&f).ir()),
            Some(Plan::Fallback(c::Value::I32(-4)))
        );
        // The same typed match, with a different branch computation.
        f.blocks[2].instructions[0].operation = Op::Literal(c::Value::I32(-4));
        assert_eq!(witness(validate(&f).ir()), None);
        // A tag-only switch must never be used to justify a getter read.
        f.blocks[0].instructions.push(Instruction {
            result: Id(5),
            operation: Op::ScalarOptionIsSome(Id(0)),
        });
        f.blocks[0].terminator = End::Branch {
            condition: Id(5),
            yes: Edge {
                target: BlockId(2),
                arguments: vec![],
            },
            no: Edge {
                target: BlockId(1),
                arguments: vec![],
            },
        };
        f.blocks[2].parameters.clear();
        assert_eq!(witness(validate(&f).ir()), None);
    }
}
