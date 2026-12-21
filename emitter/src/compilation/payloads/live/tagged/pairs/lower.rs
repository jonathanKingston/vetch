//! Build one checked Core kernel. Pass argument identities to every arm
//! and pass a captured ordinal only between comparisons of the same match.
use super::*;

struct Builder<'a> {
    plan: &'a mut Plan,
    blocks: Vec<Block>,
    next: usize,
}

impl Builder<'_> {
    fn fresh(&mut self) -> Id {
        let id = Id(self.next);
        self.next += 1;
        id
    }

    fn push(&mut self, block: c::BlockId, operation: Op) -> Id {
        let result = self.fresh();
        self.blocks[block.0]
            .instructions
            .push(Instruction { result, operation });
        result
    }

    fn word(&mut self, block: c::BlockId, n: u32) -> Id {
        self.push(
            block,
            Op::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value: n.into(),
            }),
        )
    }

    fn field(&mut self, block: c::BlockId, args: [Id; 2], f: Field) -> Id {
        let op = self.plan.operation(
            Observation::Field {
                parent: OUTER,
                variant: Some(f.variant),
                index: f.index,
            },
            vec![args[f.arg]],
        );
        self.push(block, op)
    }

    fn test(&mut self, block: c::BlockId, left: Id, n: u32) -> Id {
        let right = self.word(block, n);
        self.push(
            block,
            Op::Compare {
                ty: WORD,
                op: c::Comparison::Equal,
                left,
                right,
            },
        )
    }

    fn block(&mut self, captured: bool) -> (c::BlockId, [Id; 2]) {
        let args = [self.fresh(), self.fresh()];
        let mut parameters = vec![(args[0], INPUT), (args[1], INPUT)];
        if captured {
            parameters.push((self.fresh(), WORD))
        }
        let id = c::BlockId(self.blocks.len());
        self.blocks.push(Block {
            parameters,
            instructions: vec![],
            terminator: End::Trap(c::Trap::Explicit),
        });
        (id, args)
    }

    fn compile(&mut self, tree: &Decision) -> c::BlockId {
        let (id, args) = self.block(false);
        let edge = |target| Edge {
            target,
            arguments: args.to_vec(),
        };
        let end = match tree {
            Decision::Select(arg, arms) => {
                let op = self
                    .plan
                    .operation(Observation::Tag(OUTER), vec![args[*arg]]);
                let mut tag = self.push(id, op);
                let (mut block, mut params) = (id, args);
                for (i, arm) in arms.iter().enumerate() {
                    let condition = self.test(block, tag, i as u32);
                    let yes = Edge {
                        target: self.compile(arm),
                        arguments: params.to_vec(),
                    };
                    let (next, values) = self.block(true);
                    let no = Edge {
                        target: next,
                        arguments: vec![params[0], params[1], tag],
                    };
                    self.blocks[block.0].terminator = End::Branch { condition, yes, no };
                    (block, params) = (next, values);
                    tag = self.blocks[block.0].parameters[2].0;
                }
                // The exhausted path keeps its explicit trap.
                return id;
            }
            Decision::Equal(field, n, y, no) => {
                let value = self.field(id, args, *field);
                let condition = self.test(id, value, *n);
                End::Branch {
                    condition,
                    yes: edge(self.compile(y)),
                    no: edge(self.compile(no)),
                }
            }
            Decision::Literal(n) => End::Return(self.word(id, *n)),
            Decision::Read(field) => End::Return(self.field(id, args, *field)),
            Decision::Add(x, y) => {
                let left = self.field(id, args, *x);
                let right = self.field(id, args, *y);
                End::Return(self.push(
                    id,
                    Op::Binary {
                        ty: c::UInt::U32,
                        op: c::Arithmetic::Add,
                        overflow: c::Overflow::Checked,
                        left,
                        right,
                    },
                ))
            }
        };
        self.blocks[id.0].terminator = end;
        id
    }
}

pub(super) fn compile(plan: &mut Plan, tree: &Decision) -> Function {
    let mut builder = Builder {
        plan,
        blocks: vec![],
        next: 0,
    };
    builder.compile(tree);
    Function {
        parameters: vec![INPUT; 2],
        result: WORD,
        blocks: builder.blocks,
    }
}
