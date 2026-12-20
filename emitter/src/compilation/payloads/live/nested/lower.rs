//! Specialize the functional match tree to a checked, borrowed receiver.
//! Preserve the current tag while testing its alternatives. Passing a
//! nested place to a helper performs a fresh read of that place.
use super::*;
use c::{Block, BlockId, Edge, Function, Instruction, RecordId, Terminator as End};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    layout: RecordId,
    // At most one nested level. Store the exact slot and child field.
    child: Option<(usize, usize)>,
}
#[derive(Debug, Clone, Copy)]
enum Binding {
    Place(Place),
    Slot(Place, usize),
    Row(Place, usize),
    Scalar(Id, Type),
    Empty(RecordId),
    None,
    Some(RecordId),
}

struct Builder<'a> {
    plan: &'a mut Plan,
    records: &'a [c::RecordLayout],
    parent: RecordId,
    blocks: Vec<Block>,
    next: usize,
    visited: BTreeSet<usize>,
    pending: std::collections::VecDeque<Frame>,
}
impl Builder<'_> {
    fn fresh(&mut self) -> Id {
        let id = Id(self.next);
        self.next += 1;
        id
    }
    fn push(&mut self, block: BlockId, operation: Op) -> Id {
        let result = self.fresh();
        self.blocks[block.0]
            .instructions
            .push(Instruction { result, operation });
        result
    }
    fn observe(&mut self, block: BlockId, receiver: Id, op: Observation) -> Id {
        let call = self.plan.operation(op, vec![receiver]);
        self.push(block, call)
    }
    fn receiver(&mut self, block: BlockId, root: Id, p: Place) -> Id {
        match p.child {
            None => root,
            Some((variant, index)) => self.observe(
                block,
                root,
                Observation::Field {
                    parent: self.parent,
                    variant: Some(variant),
                    index,
                },
            ),
        }
    }
}

fn scalar(binding: Binding) -> Result<Id> {
    match binding {
        Binding::Scalar(value, _) => Ok(value),
        _ => Err(BAD.into()),
    }
}

impl Builder<'_> {
    fn bind_record(
        &self,
        layout: RecordId,
        fields: &[Id],
        env: &BTreeMap<Id, Binding>,
        active: Option<(Place, usize)>,
    ) -> Result<Binding> {
        // Aeneas can rebuild the unique inhabitant of a selected nullary
        // variant. It denotes that receiver only inside the matching arm.
        let Some((place, slot)) = active else {
            return Err(BAD.into());
        };
        let row = RecordId(place.layout.0 + 1 + slot);
        if !self.records[row.0].fields.is_empty() {
            return Err(BAD.into());
        }
        if layout == row && fields.is_empty() {
            return Ok(Binding::Empty(row));
        }
        if layout == place.layout
            && fields.iter().enumerate().all(|(i, id)| match env[id] {
                Binding::Some(r) => i == slot && r == row,
                Binding::None => i != slot,
                _ => false,
            })
        {
            return Ok(Binding::Place(place));
        }
        Err(BAD.into())
    }
    fn field(
        &mut self,
        block: BlockId,
        root: Id,
        record: Binding,
        index: usize,
        cache: &mut BTreeMap<(Place, usize, usize), Id>,
    ) -> Result<Binding> {
        match record {
            Binding::Place(p) => Ok(Binding::Slot(p, index)),
            Binding::Row(p, slot) => {
                let row = p.layout.0 + 1 + slot;
                let ty = self.records[row].fields[index].ty;
                if let Type::Record(layout) = ty {
                    if p.child.is_some() {
                        return Err(BAD.into());
                    }
                    return Ok(Binding::Place(Place {
                        layout,
                        child: Some((slot, index)),
                    }));
                }
                // Repeated uses of the same pattern binding share a read
                // within this expression. No cache crosses a branch.
                let value = *cache.entry((p, slot, index)).or_insert_with(|| {
                    let receiver = self.receiver(block, root, p);
                    self.observe(
                        block,
                        receiver,
                        Observation::Field {
                            parent: p.layout,
                            variant: Some(slot),
                            index,
                        },
                    )
                });
                Ok(Binding::Scalar(value, ty))
            }
            _ => Err(BAD.into()),
        }
    }
}
type Tag = (Place, usize, Id);
type Arm = (Place, usize);
struct Frame {
    input: usize,
    root: Id,
    args: Vec<Binding>,
    tag: Option<Tag>,
    active: Option<Arm>,
}
impl Builder<'_> {
    fn enqueue(
        &mut self,
        index: usize,
        mut args: Vec<Binding>,
        tag: Option<Tag>,
        active: Option<Arm>,
    ) -> Result<Edge> {
        if !self.visited.insert(index) || self.blocks.len() >= 1024 {
            return Err(BAD.into());
        }
        let target = BlockId(self.blocks.len());
        let root = self.fresh();
        let mut parameters = vec![(root, Type::WireRecord(self.parent))];
        let mut arguments = vec![];
        for binding in &mut args {
            if let Binding::Scalar(id, ty) = binding {
                arguments.push(*id);
                *id = self.fresh();
                parameters.push((*id, *ty));
            }
        }
        let tag = tag.map(|(p, slot, value)| {
            let id = self.fresh();
            arguments.push(value);
            parameters.push((id, WORD));
            (p, slot, id)
        });
        self.blocks.push(Block {
            parameters,
            instructions: vec![],
            terminator: End::Trap(c::Trap::Explicit),
        });
        self.pending.push_back(Frame {
            input: index,
            root,
            args,
            tag,
            active,
        });
        Ok(Edge { target, arguments })
    }
    fn step(&mut self, f: &Function, block: BlockId, frame: Frame) -> Result<End> {
        let Frame {
            input,
            root,
            args,
            tag,
            active,
        } = frame;
        let b = f.blocks.get(input).ok_or(BAD)?;
        if b.parameters.len() != args.len() {
            return Err(BAD.into());
        }
        let mut env: BTreeMap<_, _> = b.parameters.iter().map(|x| x.0).zip(args).collect();
        let mut cache = BTreeMap::new();
        for ins in &b.instructions {
            let binding = match &ins.operation {
                Op::RecordField { record, field } => {
                    self.field(block, root, env[record], *field, &mut cache)?
                }
                Op::OptionNone(c::OptionPayload::Record(_)) => Binding::None,
                Op::OptionSome(id) => {
                    let Binding::Empty(row) = env[id] else {
                        return Err(BAD.into());
                    };
                    Binding::Some(row)
                }
                Op::Record { record, fields } => self.bind_record(*record, fields, &env, active)?,
                Op::Literal(c::Value::UInt {
                    ty: c::UInt::U32, ..
                }) => Binding::Scalar(self.push(block, ins.operation.clone()), WORD),
                Op::Call {
                    function,
                    arguments,
                } if function.0 == 1 && self.parent.0 == 0 => {
                    let [arg] = arguments.as_slice() else {
                        return Err(BAD.into());
                    };
                    let Binding::Place(p) = env[arg] else {
                        return Err(BAD.into());
                    };
                    if p.child.is_none() {
                        return Err(BAD.into());
                    }
                    let receiver = self.receiver(block, root, p);
                    let target = self.plan.register(*function)?;
                    let call = self.push(
                        block,
                        Op::Call {
                            function: target,
                            arguments: vec![receiver],
                        },
                    );
                    Binding::Scalar(call, WORD)
                }
                Op::Compare {
                    ty: WORD,
                    op: c::Comparison::Equal,
                    left,
                    right,
                } => {
                    let operation = Op::Compare {
                        ty: WORD,
                        op: c::Comparison::Equal,
                        left: scalar(env[left])?,
                        right: scalar(env[right])?,
                    };
                    Binding::Scalar(self.push(block, operation), Type::Bool)
                }
                Op::Binary {
                    ty: c::UInt::U32,
                    op,
                    overflow: c::Overflow::Checked,
                    left,
                    right,
                } => {
                    let operation = Op::Binary {
                        ty: c::UInt::U32,
                        op: *op,
                        overflow: c::Overflow::Checked,
                        left: scalar(env[left])?,
                        right: scalar(env[right])?,
                    };
                    Binding::Scalar(self.push(block, operation), WORD)
                }
                _ => return Err(BAD.into()),
            };
            env.insert(ins.result, binding);
        }
        let edge =
            |this: &mut Self, e: &Edge, payload: Option<Arm>, tag: Option<Tag>| -> Result<Edge> {
                let args = payload
                    .map(|(p, i)| Binding::Row(p, i))
                    .into_iter()
                    .chain(e.arguments.iter().map(|v| env[v]))
                    .collect();
                let mut out = this.enqueue(e.target.0, args, tag, payload.or(active))?;
                out.arguments.insert(0, root);
                Ok(out)
            };
        match &b.terminator {
            End::MatchOptionalRecord { option, some, none } => {
                let Binding::Slot(p, k) = env[option] else {
                    return Err(BAD.into());
                };
                let ordinal = match tag {
                    None if k == 0 => {
                        let receiver = self.receiver(block, root, p);
                        self.observe(block, receiver, Observation::Tag(p.layout))
                    }
                    Some((q, j, prev)) if p == q && k == j => prev,
                    _ => return Err(BAD.into()),
                };
                let right = self.push(
                    block,
                    Op::Literal(c::Value::UInt {
                        ty: c::UInt::U32,
                        value: k as u64,
                    }),
                );
                let condition = self.push(
                    block,
                    Op::Compare {
                        ty: WORD,
                        op: c::Comparison::Equal,
                        left: ordinal,
                        right,
                    },
                );
                Ok(End::Branch {
                    condition,
                    yes: edge(self, some, Some((p, k)), None)?,
                    no: edge(self, none, None, Some((p, k + 1, ordinal)))?,
                })
            }
            End::Trap(c::Trap::Explicit)
                if tag.is_some_and(|(p, k, _)| k == self.records[p.layout.0].fields.len()) =>
            {
                Ok(End::Trap(c::Trap::Explicit))
            }
            End::Branch { condition, yes, no } if tag.is_none() => Ok(End::Branch {
                condition: scalar(env[condition])?,
                yes: edge(self, yes, None, None)?,
                no: edge(self, no, None, None)?,
            }),
            End::Jump(e) if tag.is_none() => Ok(End::Jump(edge(self, e, None, None)?)),
            End::Return(id) if tag.is_none() => Ok(End::Return(scalar(env[id])?)),
            _ => Err(BAD.into()),
        }
    }
}

pub(super) fn kernel(
    plan: &mut Plan,
    records: &[c::RecordLayout],
    f: &Function,
) -> Result<Function> {
    let [Type::Record(parent)] = *f.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let mut builder = Builder {
        plan,
        records,
        parent,
        blocks: vec![],
        next: 0,
        visited: BTreeSet::new(),
        pending: Default::default(),
    };
    builder.enqueue(
        0,
        vec![Binding::Place(Place {
            layout: parent,
            child: None,
        })],
        None,
        None,
    )?;
    let mut n = 0;
    while let Some(frame) = builder.pending.pop_front() {
        let end = builder.step(f, BlockId(n), frame)?;
        builder.blocks[n].terminator = end;
        n += 1;
    }
    if n != f.blocks.len() {
        return Err(BAD.into());
    }
    Ok(Function {
        parameters: vec![Type::WireRecord(parent)],
        result: WORD,
        blocks: builder.blocks,
    })
}
