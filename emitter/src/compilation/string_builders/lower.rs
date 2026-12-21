//! Lower content edits to typed scalar Core. The owned string and optional
//! line counter cross every branch as explicit block arguments.
use super::{Condition, Edit, View};
use core_ir::{
    Arithmetic, Block, BlockId, Comparison, Edge, Function, Instruction, Operation, Overflow,
    Terminator, Type, UInt, Value, ValueId,
};

type Position = (BlockId, Vec<ValueId>);

struct Graph {
    blocks: Vec<Block>,
    types: Vec<Type>,
    next: usize,
}

fn word(value: u32) -> Operation {
    Operation::Literal(Value::UInt {
        ty: UInt::U32,
        value: u64::from(value),
    })
}

impl Graph {
    fn fresh(&mut self) -> ValueId {
        self.next += 1;
        ValueId(self.next - 1)
    }
    fn start(&mut self) -> Position {
        let index = BlockId(self.blocks.len());
        let ids: Vec<_> = (0..self.types.len()).map(|_| self.fresh()).collect();
        self.blocks.push(Block {
            parameters: ids
                .iter()
                .copied()
                .zip(self.types.iter().copied())
                .collect(),
            instructions: vec![],
            terminator: Terminator::Trap(core_ir::Trap::Explicit),
        });
        (index, ids)
    }
    fn emit(&mut self, block: BlockId, operation: Operation) -> ValueId {
        let result = self.fresh();
        self.blocks[block.0]
            .instructions
            .push(Instruction { result, operation });
        result
    }
    fn empty(&mut self, block: BlockId) -> ValueId {
        let empty = self.emit(block, Operation::Literal(Value::Str("".into())));
        self.emit(block, Operation::StringFromStr(empty))
    }
    fn execute(&mut self, (mut block, mut state): Position, steps: &[Edit]) -> Position {
        let text = state.len() - 2;
        let counter = text + 1;
        for step in steps {
            match step {
                Edit::Append(part) => {
                    let view = match part {
                        View::Input(n) => state[*n],
                        View::Literal(s) => {
                            self.emit(block, Operation::Literal(Value::Str(s.as_str().into())))
                        }
                    };
                    state[text] = self.emit(
                        block,
                        Operation::StringAppendStr {
                            owned: state[text],
                            view,
                        },
                    );
                }
                Edit::Clear => state[text] = self.empty(block),
                Edit::Add(n) => {
                    let right = self.emit(block, word(*n));
                    state[counter] = self.emit(
                        block,
                        Operation::Binary {
                            ty: UInt::U32,
                            op: Arithmetic::Add,
                            overflow: Overflow::Checked,
                            left: state[counter],
                            right,
                        },
                    );
                }
                Edit::If(test, yes, no) => {
                    let condition = match test {
                        Condition::Input(n) => state[*n],
                        Condition::Above(n) => {
                            let right = self.emit(block, word(*n));
                            self.emit(
                                block,
                                Operation::Compare {
                                    ty: Type::UInt(UInt::U32),
                                    op: Comparison::Greater,
                                    left: state[counter],
                                    right,
                                },
                            )
                        }
                    };
                    let next = self.start();
                    let mut arm = |edits: &[Edit]| {
                        if edits.is_empty() {
                            return Edge {
                                target: next.0,
                                arguments: state.clone(),
                            };
                        }
                        let start = self.start();
                        let target = start.0;
                        let (end, arguments) = self.execute(start, edits);
                        self.blocks[end.0].terminator = Terminator::Jump(Edge {
                            target: next.0,
                            arguments,
                        });
                        Edge {
                            target,
                            arguments: state.clone(),
                        }
                    };
                    let term = Terminator::Branch {
                        condition,
                        yes: arm(yes),
                        no: arm(no),
                    };
                    self.blocks[block.0].terminator = term;
                    (block, state) = next;
                }
            }
        }
        (block, state)
    }
}

pub(super) fn function(parameters: Vec<Type>, initial: u32, edits: &[Edit]) -> Function {
    let mut graph = Graph {
        blocks: vec![],
        types: parameters.clone(),
        next: 0,
    };
    let (start, mut state) = graph.start();
    state.push(graph.empty(start));
    state.push(graph.emit(start, word(initial)));
    graph.types.extend([Type::String, Type::UInt(UInt::U32)]);
    let (end, values) = graph.execute((start, state), edits);
    graph.blocks[end.0].terminator = Terminator::Return(values[parameters.len()]);
    Function {
        parameters,
        result: Type::String,
        blocks: graph.blocks,
    }
}
