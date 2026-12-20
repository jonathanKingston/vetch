//! Result receiver matches with one typed payload per branch.
//! The Rust witness authorizes the actual projection schedule. The functional
//! document supplies the output type, branch result tags and operands.
pub(crate) mod mixed;
use super::option_results::{Arm, Leaf, Operand};
use super::*;
use c::{
    Block, BlockId, Edge, Instruction, Operation as Op, ResultArm, ResultType, Terminator, Type,
    ValueId as Id,
};
use serde_json::json;

const INVALID: &str = "expected a direct scalar Rust Result match";
const MISMATCH: &str = "Aeneas Result match disagrees with the original Rust branches";
#[derive(Deserialize, Copy, Clone)]
#[serde(untagged, deny_unknown_fields)]
enum Shape<T = Leaf> {
    Result { result: [T; 2] },
    Scalar(Leaf),
}
impl<T: Copy + Into<Payload>> Shape<T> {
    fn ty(self) -> Type {
        match self {
            Self::Result { result } => {
                let [a, b] = result.map(|t| c::ResultPayload::Value(t.into().payload()));
                Type::Result(ResultType::new(a, b))
            }
            Self::Scalar(ty) => ty.payload().ty(),
        }
    }
}

#[derive(Deserialize, Copy, Clone)]
#[serde(untagged, deny_unknown_fields)]
enum Payload {
    Primitive(Leaf),
    Empty(UnitTag),
    Row { record: usize },
}
// Unit is admitted only as an ignored success payload, never as an
// ordinary scalar operand or as a publicly admitted error.
#[derive(Deserialize, Copy, Clone)]
#[serde(rename_all = "lowercase")]
enum UnitTag {
    Unit,
}

impl From<Leaf> for Payload {
    fn from(t: Leaf) -> Self {
        Self::Primitive(t)
    }
}
impl Payload {
    fn payload(self) -> c::OptionPayload {
        match self {
            Self::Primitive(ty) => ty.payload(),
            Self::Empty(_) => c::OptionPayload::Unit,
            Self::Row { record } => c::OptionPayload::Record(c::RecordId(record)),
        }
    }
}

pub(crate) struct Layouts {
    pub(crate) namespace: String,
    pub(crate) names: Vec<String>,
    pub(crate) records: Vec<c::RecordLayout>,
}

impl Layouts {
    fn read(roots: &[String], rows: Vec<Record<Leaf>>) -> Result<Self> {
        let namespace = roots[0].split_once('.').ok_or(INVALID)?.0.to_string();
        if rows.len() > 256 {
            return Err(INVALID.into());
        }
        let mut names = Vec::new();
        let mut records = Vec::new();
        for row in rows {
            if row.fields.is_empty() || row.fields.len() > 64 || names.contains(&row.name) {
                return Err(INVALID.into());
            }
            names.push(row.name);
            records.push(c::RecordLayout {
                fields: row
                    .fields
                    .into_iter()
                    .map(|f| c::RecordField {
                        name: f.name,
                        ty: f.ty.payload().ty(),
                    })
                    .collect(),
            });
        }
        Ok(Self {
            namespace,
            names,
            records,
        })
    }
}

enum Branch {
    Scalar(ScalarBranch),
    AddPayload(usize),
    // One adjacent binding and field projection. A late getter can return
    // a different row, so the guard's record cannot be cached.
    Field(usize),
}
impl Branch {
    fn read(
        body: &Value,
        output: Shape,
        bound: Payload,
        params: &[Type],
        layouts: &Layouts,
    ) -> Result<Self> {
        let record = match bound {
            Payload::Empty(_) => {
                return ScalarBranch::read(body, output, None, params).map(Self::Scalar);
            }
            Payload::Primitive(t) => {
                if let ("add", [x, y]) = parts(body)? {
                    if t != Leaf::U32
                        || !matches!(output, Shape::Scalar(Leaf::U32))
                        || *x != json!(["local", 0])
                    {
                        return Err(INVALID.into());
                    }
                    let Operand::Input(i) =
                        Operand::read(y, Leaf::U32, None, params).map_err(|_| INVALID)?
                    else {
                        return Err(INVALID.into());
                    };
                    return Ok(Self::AddPayload(i));
                }
                return ScalarBranch::read(body, output, Some(t), params).map(Self::Scalar);
            }
            Payload::Row { record } => record,
        };
        let ("ret", [expr]) = parts(body)? else {
            return Err(INVALID.into());
        };
        let ("field", [owner, index, base]) = parts(expr)? else {
            return Err(INVALID.into());
        };
        let field = index
            .as_u64()
            .and_then(|id| usize::try_from(id).ok())
            .ok_or(INVALID)?;
        let actual = layouts
            .records
            .get(record)
            .and_then(|r| r.fields.get(field))
            .ok_or(INVALID)?;
        if *owner != json!(record) || *base != json!(["local", 0]) || output.ty() != actual.ty {
            return Err(INVALID.into());
        }
        Ok(Self::Field(field))
    }

    fn authorize(&self, block: &Block, output: Type) -> Result<()> {
        match self {
            Self::Scalar(branch) => branch.authorize(block, output),
            Self::AddPayload(i) => {
                let [read, add] = block.instructions.as_slice() else {
                    return Err(MISMATCH.into());
                };
                let (_, ty) = block.parameters.first().ok_or(MISMATCH)?;
                let (arg, arg_ty) = block.parameters.get(i + 1).ok_or(MISMATCH)?;
                if output != Type::UInt(c::UInt::U32)
                    || *ty != output
                    || *arg_ty != output
                    || !matches!(read.operation, Op::Copy(x) if x == block.parameters[0].0)
                    || !matches!(add.operation,Op::Binary{op:c::Arithmetic::Add, ty:c::UInt::U32, overflow:c::Overflow::Checked,left,right} if left==read.result && right==*arg)
                    || !matches!(block.terminator,Terminator::Return(v) if v==add.result)
                {
                    return Err(MISMATCH.into());
                }
                Ok(())
            }
            Self::Field(index) => {
                let [capture, access] = block.instructions.as_slice() else {
                    return Err(MISMATCH.into());
                };
                let Op::RecordField { record, field } = access.operation else {
                    return Err(MISMATCH.into());
                };
                if !matches!(capture.operation,Op::Copy(id) if id==block.parameters[0].0)
                    || record != capture.result
                    || field != *index
                    || !matches!(block.terminator,Terminator::Return(v) if v==access.result)
                {
                    return Err(MISMATCH.into());
                }
                Ok(())
            }
        }
    }
    fn block(
        self,
        bound: Type,
        params: &[Type],
        result: Type,
        fresh: &mut impl FnMut() -> Id,
    ) -> Result<Block> {
        let parameters: Vec<_> = std::iter::once(bound)
            .chain(params.iter().copied())
            .map(|ty| (fresh(), ty))
            .collect();
        match self {
            Self::Scalar(branch) => branch.block(parameters, result, fresh),
            Self::AddPayload(i) => {
                let left = fresh();
                let right = parameters.get(i + 1).ok_or(INVALID)?.0;
                let sum = fresh();
                let instructions = vec![
                    Instruction {
                        result: left,
                        operation: Op::Copy(parameters[0].0),
                    },
                    Instruction {
                        result: sum,
                        operation: Op::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left,
                            right,
                        },
                    },
                ];
                Ok(Block {
                    parameters,
                    instructions,
                    terminator: Terminator::Return(sum),
                })
            }
            Self::Field(field) => {
                let record = fresh();
                let value = fresh();
                let instructions = vec![
                    Instruction {
                        result: record,
                        operation: Op::Copy(parameters[0].0),
                    },
                    Instruction {
                        result: value,
                        operation: Op::RecordField { record, field },
                    },
                ];
                Ok(Block {
                    parameters,
                    instructions,
                    terminator: Terminator::Return(value),
                })
            }
        }
    }
}

struct ScalarBranch {
    value: Operand,
    output: Option<ResultArm>,
}
impl ScalarBranch {
    fn read(body: &Value, output: Shape, bound: Option<Leaf>, params: &[Type]) -> Result<Self> {
        match output {
            Shape::Result { result } => {
                let arm = Arm::read(body, result, bound, params).map_err(|_| INVALID)?;
                Ok(Self {
                    value: arm.value,
                    output: Some(arm.tag),
                })
            }
            Shape::Scalar(ty) => {
                let ("ret", [atom]) = parts(body)? else {
                    return Err(INVALID.into());
                };
                let value = Operand::read(atom, ty, bound, params).map_err(|_| INVALID)?;
                Ok(Self {
                    value,
                    output: None,
                })
            }
        }
    }

    // Entry::with_records already checks the MatchResult edge argument
    // order. Within an arm, slot 0 is its payload, slot 1 is the receiver
    // and the remaining slots are the ordinary function arguments.
    fn authorize(&self, block: &Block, output: Type) -> Result<()> {
        let Terminator::Return(ret) = block.terminator else {
            return Err(MISMATCH.into());
        };
        let (value, prefix) = if let Some(tag) = self.output {
            let (last, prefix) = block.instructions.split_last().ok_or(MISMATCH)?;
            let Op::Result {
                layout,
                arm,
                payload,
            } = last.operation
            else {
                return Err(MISMATCH.into());
            };
            if last.result != ret || Type::Result(layout) != output || arm != tag {
                return Err(MISMATCH.into());
            }
            (payload, prefix)
        } else {
            (ret, block.instructions.as_slice())
        };
        // A scalar parameter can feed the constructor directly. A payload
        // must pass through the explicit copy marking its live read.
        let operand = match prefix {
            [] => match block.parameters.iter().position(|(v, _)| *v == value) {
                Some(i) if i >= 2 => Operand::Input(i - 1),
                _ => return Err(MISMATCH.into()),
            },
            [instr] if instr.result == value => match &instr.operation {
                Op::Literal(v) => Operand::Literal(v.clone()),
                Op::Copy(id) if block.parameters[0].0 == *id => Operand::Payload,
                _ => return Err(MISMATCH.into()),
            },
            _ => return Err(MISMATCH.into()),
        };
        if operand != self.value {
            return Err(MISMATCH.into());
        }
        Ok(())
    }

    fn block(
        self,
        parameters: Vec<(Id, Type)>,
        result: Type,
        fresh: &mut impl FnMut() -> Id,
    ) -> Result<Block> {
        let mut instructions = Vec::new();
        let mut emit = |operation| {
            let result = fresh();
            instructions.push(Instruction { result, operation });
            result
        };
        let payload = match self.value {
            Operand::Input(i) if i > 0 => parameters.get(i + 1).ok_or(INVALID)?.0,
            Operand::Input(_) => return Err(INVALID.into()),
            Operand::Literal(v) => emit(Op::Literal(v)),
            Operand::Payload => emit(Op::Copy(parameters[0].0)),
        };
        let ret = if let Some(arm) = self.output {
            let Type::Result(layout) = result else {
                return Err(INVALID.into());
            };
            emit(Op::Result {
                layout,
                arm,
                payload,
            })
        } else {
            payload
        };
        Ok(Block {
            parameters,
            instructions,
            terminator: Terminator::Return(ret),
        })
    }
}

pub(crate) struct Plan {
    parameters: Vec<Type>,
    result: Type,
    ok: Branch,
    err: Branch,
}

impl Plan {
    fn read(d: Declaration<Shape, Shape<Payload>>, layouts: &Layouts) -> Result<Self> {
        let [Shape::Result { result: [yes, no] }, tail @ ..] = d.parameters.as_slice() else {
            return Err(INVALID.into());
        };
        if matches!(no, Payload::Empty(_))
            || (matches!(yes, Payload::Empty(_))
                && !matches!(no, Payload::Primitive(Leaf::Bool | Leaf::U32)))
        {
            return Err(INVALID.into());
        }
        if !tail.iter().all(|t| matches!(t, Shape::Scalar(_))) {
            return Err(INVALID.into());
        }
        if matches!(d.result, Shape::Result {result} if result.contains(&Leaf::I32)) {
            return Err(INVALID.into());
        }
        let parameters = d.parameters.iter().map(|s| s.ty()).collect::<Vec<_>>();
        let ("match_result", [subject, ok, err]) = parts(&d.body)? else {
            return Err(INVALID.into());
        };
        if *subject != json!(["param", 0]) {
            return Err(INVALID.into());
        }
        Ok(Self {
            ok: Branch::read(ok, d.result, *yes, &parameters, layouts)?,
            err: Branch::read(err, d.result, *no, &parameters, layouts)?,
            parameters,
            result: d.result.ty(),
        })
    }
    pub(crate) fn build(self, witness: &c::result_inputs::Entry) -> Result<c::Function> {
        let ir = witness.owned().ir();
        let [_, yes, no] = ir.blocks.as_slice() else {
            return Err(MISMATCH.into());
        };
        if ir.parameters != self.parameters || ir.result != self.result {
            return Err(MISMATCH.into());
        }
        self.ok.authorize(yes, self.result)?;
        self.err.authorize(no, self.result)?;
        let Type::Result(layout) = self.parameters[0] else {
            return Err(INVALID.into());
        };
        let mut next = 0usize;
        let mut fresh = || {
            let id = Id(next);
            next += 1;
            id
        };
        let parameters: Vec<_> = self.parameters.iter().map(|&ty| (fresh(), ty)).collect();
        let edge = |n| Edge {
            target: BlockId(n),
            arguments: parameters.iter().map(|(i, _)| *i).collect(),
        };
        let terminator = Terminator::MatchResult {
            result: parameters[0].0,
            ok: edge(1),
            err: edge(2),
        };
        let head = Block {
            parameters,
            instructions: vec![],
            terminator,
        };
        let yes = self.ok.block(
            layout.payload(ResultArm::Ok),
            &self.parameters,
            self.result,
            &mut fresh,
        )?;
        let no = self.err.block(
            layout.payload(ResultArm::Err),
            &self.parameters,
            self.result,
            &mut fresh,
        )?;
        Ok(c::Function {
            parameters: self.parameters,
            result: self.result,
            blocks: vec![head, yes, no],
        })
    }
}

pub(crate) struct Selected {
    pub source: crate::llbc::Source,
    pub layouts: Layouts,
    pub receivers: Vec<Plan>,
    pub offsets: BTreeMap<usize, c::Function>,
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Selected> {
    let bytes = input
        .strip_prefix(br#"{"live_aeneas_result_input":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc: Document<Declaration<Shape, Shape<Payload>>, Record<Leaf>> =
        serde_json::from_slice(bytes).map_err(|e| format!("Aeneas Result input JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let layouts = Layouts::read(roots, doc.records)?;
    let mut receivers = Vec::new();
    let mut offsets = BTreeMap::new();
    for (i, d) in doc.functions.into_iter().enumerate() {
        // Classify by signature. A failed match must never be retried as a
        // scalar body, even when its return type is u32.
        if matches!(d.parameters.as_slice(), [Shape::Scalar(Leaf::U32)])
            && matches!(d.result, Shape::Scalar(Leaf::U32))
        {
            offsets.insert(i, offset::lower(d.name, d.body).map_err(|_| INVALID)?);
        } else {
            receivers.push(Plan::read(d, &layouts)?);
        }
    }
    if receivers.is_empty() {
        return Err(INVALID.into());
    }
    Ok(Selected {
        source,
        layouts,
        receivers,
        offsets,
    })
}
