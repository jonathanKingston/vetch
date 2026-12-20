//! One scalar Option match producing Rust Result data. The Aeneas branch
//! values determine Core instructions. Only the original Rust binding can
//! tell whether a discarded payload was actually read at the live boundary.
use super::*;
use c::{
    Block, BlockId, Edge, Function, Instruction, Operation as Op, ResultArm, ResultType,
    Terminator, Type, ValueId as Id,
};
use serde_json::json;

const INVALID: &str = "expected a scalar Option match returning a Rust Result";
const MISMATCH: &str = "Aeneas Option match disagrees with the checked Rust projections";

#[derive(Deserialize, Copy, Clone, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub(super) enum Leaf {
    U32,
    Bool,
    I32,
}
impl Leaf {
    pub(super) fn payload(self) -> c::OptionPayload {
        match self {
            Self::U32 => c::OptionPayload::UInt(c::UInt::U32),
            Self::Bool => c::OptionPayload::Bool,
            Self::I32 => c::OptionPayload::I32,
        }
    }
}
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Parameter {
    Optional { option: Leaf },
    Scalar(Leaf),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Output {
    result: [Leaf; 2],
}

#[derive(PartialEq, Eq, Debug)]
pub(super) enum Operand {
    Input(usize),
    Payload,
    Literal(c::Value),
}
#[derive(PartialEq, Eq, Debug)]
pub(super) struct Arm {
    pub(super) tag: ResultArm,
    pub(super) value: Operand,
}

impl Operand {
    pub(super) fn read(
        atom: &Value,
        expected: Leaf,
        bound: Option<Leaf>,
        parameters: &[Type],
    ) -> Result<Self> {
        Ok(match parts(atom)? {
            ("param", [v]) => {
                let i = v
                    .as_u64()
                    .and_then(|n| usize::try_from(n).ok())
                    .ok_or(INVALID)?;
                if parameters.get(i) != Some(&expected.payload().ty()) {
                    return Err(INVALID.into());
                }
                Operand::Input(i)
            }
            ("local", [i]) if bound == Some(expected) && i.as_u64() == Some(0) => Operand::Payload,
            ("literal", [n]) if expected == Leaf::U32 => Operand::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value: n
                    .as_u64()
                    .filter(|&n| u32::try_from(n).is_ok())
                    .ok_or(INVALID)?,
            }),
            ("signed_literal", [n]) if expected == Leaf::I32 => Operand::Literal(c::Value::I32(
                n.as_i64()
                    .and_then(|x| i32::try_from(x).ok())
                    .ok_or(INVALID)?,
            )),
            ("boolean", [b]) if expected == Leaf::Bool => {
                Operand::Literal(c::Value::Bool(b.as_bool().ok_or(INVALID)?))
            }
            _ => return Err(INVALID.into()),
        })
    }
}
impl Arm {
    pub(super) fn read(
        tree: &Value,
        types: [Leaf; 2],
        bound: Option<Leaf>,
        parameters: &[Type],
    ) -> Result<Self> {
        let ("ret", [expr]) = parts(tree)? else {
            return Err(INVALID.into());
        };
        let (op, [other, atom]) = parts(expr)? else {
            return Err(INVALID.into());
        };
        let (tag, expected, opposite) = match op {
            "result_ok" => (ResultArm::Ok, types[0], types[1]),
            "result_err" => (ResultArm::Err, types[1], types[0]),
            _ => return Err(INVALID.into()),
        };
        if Leaf::deserialize(other).ok() != Some(opposite) {
            return Err(INVALID.into());
        }
        let value = Operand::read(atom, expected, bound, parameters)?;
        Ok(Self { tag, value })
    }

    // Compare semantic roles after following the actual edge arguments.
    // Neither equal payload types nor similar block numbering suffice.
    fn check(&self, ir: &Function, edge: &Edge, bind: bool) -> Result<()> {
        let block = ir.blocks.get(edge.target.0).ok_or(MISMATCH)?;
        let [argument, wrap] = block.instructions.as_slice() else {
            return Err(MISMATCH.into());
        };
        let Op::Result {
            layout,
            arm,
            payload,
        } = wrap.operation
        else {
            return Err(MISMATCH.into());
        };
        if Type::Result(layout) != ir.result
            || arm != self.tag
            || payload != argument.result
            || !matches!(block.terminator,Terminator::Return(id) if id==wrap.result)
        {
            return Err(MISMATCH.into());
        }
        let witness = match &argument.operation {
            Op::Literal(v) => Operand::Literal(v.clone()),
            Op::Copy(value) => {
                let i = block
                    .parameters
                    .iter()
                    .position(|(id, _)| id == value)
                    .ok_or(MISMATCH)?;
                if bind && i == 0 {
                    Operand::Payload
                } else {
                    let root = edge.arguments.get(i - usize::from(bind)).ok_or(MISMATCH)?;
                    let slot = ir.blocks[0]
                        .parameters
                        .iter()
                        .position(|(id, _)| id == root)
                        .ok_or(MISMATCH)?;
                    Operand::Input(slot)
                }
            }
            _ => return Err(MISMATCH.into()),
        };
        if witness != self.value {
            return Err(MISMATCH.into());
        }
        Ok(())
    }
}

pub(crate) struct Plan {
    parameters: Vec<Type>,
    layout: ResultType,
    none: Arm,
    some: Arm,
}
impl Plan {
    fn read(decl: Declaration<Output, Parameter>) -> Result<Self> {
        let [Parameter::Optional { option }, tail @ ..] = decl.parameters.as_slice() else {
            return Err(INVALID.into());
        };
        // Signed values are admitted only by the separate Result input mode.
        if *option == Leaf::I32 || decl.result.result.contains(&Leaf::I32) {
            return Err(INVALID.into());
        }
        let mut parameters = vec![Type::Option(option.payload())];
        for p in tail {
            let Parameter::Scalar(s) = p else {
                return Err(INVALID.into());
            };
            if *s == Leaf::I32 {
                return Err(INVALID.into());
            }
            parameters.push(s.payload().ty());
        }
        let ("match_option", [subject, no, yes]) = parts(&decl.body)? else {
            return Err(INVALID.into());
        };
        if *subject != json!(["param", 0]) {
            return Err(INVALID.into());
        }
        let types = decl.result.result;
        let [ok, err] = types.map(|ty| c::ResultPayload::Value(ty.payload()));
        Ok(Self {
            layout: ResultType::new(ok, err),
            none: Arm::read(no, types, None, &parameters)?,
            some: Arm::read(yes, types, Some(*option), &parameters)?,
            parameters,
        })
    }

    fn binding(&self, ir: &Function) -> Result<bool> {
        let [entry, _, _] = ir.blocks.as_slice() else {
            return Err(MISMATCH.into());
        };
        if self.parameters != ir.parameters || Type::Result(self.layout) != ir.result {
            return Err(MISMATCH.into());
        }
        let (id, _) = *entry.parameters.first().ok_or(MISMATCH)?;
        let (yes, no, bind) = match (entry.instructions.as_slice(), &entry.terminator) {
            ([], Terminator::MatchOptionalRecord { option, some, none }) if *option == id => {
                (some, none, true)
            }
            (
                [
                    Instruction {
                        result,
                        operation: Op::ScalarOptionIsSome(input),
                    },
                ],
                Terminator::Branch { condition, yes, no },
            ) if *input == id && condition == result => (yes, no, false),
            _ => return Err(MISMATCH.into()),
        };
        if yes.target == no.target || yes.target.0 == 0 || no.target.0 == 0 {
            return Err(MISMATCH.into());
        }
        self.none.check(ir, no, false)?;
        self.some.check(ir, yes, bind)?;
        Ok(bind)
    }

    pub(crate) fn build(self, witness: &c::result_packing::OptionEntry) -> Result<Function> {
        let bind = self.binding(witness.core().functions()[0].ir())?;
        let Type::Option(payload) = self.parameters[0] else {
            return Err(INVALID.into());
        };
        let mut next = 0;
        let mut fresh = || {
            next += 1;
            Id(next - 1)
        };
        let root: Vec<_> = self.parameters.iter().map(|&t| (fresh(), t)).collect();
        let mut branch = |arm: Arm, bound: bool, target: usize| -> Result<(Block, Edge)> {
            let mut parameters = vec![];
            if bound {
                parameters.push((fresh(), payload.ty()));
            }
            // Only plain scalar arguments cross the match. The Option
            // wrapper never escapes the entry or feeds a second read.
            parameters.extend(self.parameters[1..].iter().map(|&ty| (fresh(), ty)));
            let arg = fresh();
            let result = fresh();
            let operation = match arm.value {
                Operand::Literal(v) => Op::Literal(v),
                Operand::Payload if bound => Op::Copy(parameters[0].0),
                Operand::Input(i) if i > 0 => {
                    Op::Copy(parameters.get(i - 1 + usize::from(bound)).ok_or(INVALID)?.0)
                }
                _ => return Err(INVALID.into()),
            };
            let instructions = vec![
                Instruction {
                    result: arg,
                    operation,
                },
                Instruction {
                    result,
                    operation: Op::Result {
                        layout: self.layout,
                        arm: arm.tag,
                        payload: arg,
                    },
                },
            ];
            Ok((
                Block {
                    parameters,
                    instructions,
                    terminator: Terminator::Return(result),
                },
                Edge {
                    target: BlockId(target),
                    arguments: root[1..].iter().map(|p| p.0).collect(),
                },
            ))
        };
        let (absent, no) = branch(self.none, false, 1)?;
        let (present, yes) = branch(self.some, bind, 2)?;
        let option = root[0].0;
        let mut instructions = vec![];
        let terminator = if bind {
            Terminator::MatchOptionalRecord {
                option,
                some: yes,
                none: no,
            }
        } else {
            let condition = fresh();
            instructions.push(Instruction {
                result: condition,
                operation: Op::ScalarOptionIsSome(option),
            });
            Terminator::Branch { condition, yes, no }
        };
        let entry = Block {
            parameters: root,
            instructions,
            terminator,
        };
        Ok(Function {
            parameters: self.parameters,
            result: Type::Result(self.layout),
            blocks: vec![entry, absent, present],
        })
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Vec<Plan>)> {
    let bytes = input
        .strip_prefix(br#"{"live_aeneas_option_result":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc: Document<Declaration<Output, Parameter>> =
        serde_json::from_slice(bytes).map_err(|e| format!("Aeneas Option result JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !doc.records.is_empty()
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let plans = doc
        .functions
        .into_iter()
        .map(Plan::read)
        .collect::<Result<_>>()?;
    Ok((source, plans))
}
