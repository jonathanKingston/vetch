//! The two transforms use ordinary Core operations. They introduce no
//! mutation through a variable that can be observed by another caller.
use core_ir::{
    Arithmetic, Block, BlockId, Comparison, Edge, Function, Instruction, Operation, Overflow,
    Terminator, Type, UInt, Value, ValueId as V, VectorElement,
};
const WORD: Type = Type::UInt(UInt::U32);

fn ins(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: V(id),
        operation,
    }
}
fn literal(id: usize, n: u32) -> Instruction {
    ins(
        id,
        Operation::Literal(Value::UInt {
            ty: UInt::U32,
            value: n.into(),
        }),
    )
}
fn checked(id: usize, op: Arithmetic, a: usize, b: usize) -> Instruction {
    ins(
        id,
        Operation::Binary {
            ty: UInt::U32,
            op,
            left: V(a),
            right: V(b),
            overflow: Overflow::Checked,
        },
    )
}
fn edge(target: usize, args: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: args.iter().copied().map(V).collect(),
    }
}

/// A fixed private stack has a statically known length. Every pop before
/// depletion succeeds with the next captured argument in reverse order.
/// Both the terminating test and the final match then see None.
pub(super) fn drain(
    order: &[usize],
    init: u32,
    op: Arithmetic,
    n: u32,
    combine: Arithmetic,
) -> Function {
    let base = order.len();
    let mut instructions = vec![literal(base, init), literal(base + 1, n)];
    let mut acc = base;
    for &item in order.iter().rev() {
        let next = base + instructions.len();
        instructions.push(checked(next, op, acc, base + 1));
        instructions.push(checked(next + 1, combine, next, item));
        acc = next + 1;
    }
    Function {
        parameters: vec![WORD; base],
        result: WORD,
        blocks: vec![Block {
            parameters: (0..base).map(|i| (V(i), WORD)).collect(),
            instructions,
            terminator: Terminator::Return(V(acc)),
        }],
    }
}

/// Sources available to the checked expression in the loop body.
pub(super) enum Operand {
    Index,
    Count,
    Literal(u32),
}

pub(super) enum Append {
    Copy(Operand),
    Checked(Arithmetic, Operand, Operand),
}

impl Operand {
    fn load(self, body: &mut Vec<Instruction>) -> usize {
        match self {
            Self::Count => 7,
            Self::Index => 8,
            Self::Literal(n) => {
                let id = 10 + body.len();
                body.push(literal(id, n));
                id
            }
        }
    }
}

/// The cursor starts at zero and one element is appended per iteration.
/// Compute the checked expression before appending. In the indexed form
/// the private helper always updates the just-pushed slot, which cannot
/// escape, so its arithmetic has the same observable order.
pub(super) fn populate(append: Append) -> Function {
    let element = VectorElement::UInt(UInt::U32);
    let vector = Type::Vector(element);
    let mut body = Vec::new();
    let value = match append {
        Append::Copy(source) => source.load(&mut body),
        Append::Checked(op, left, right) => {
            let lhs = left.load(&mut body);
            let rhs = right.load(&mut body);
            let result = 10 + body.len();
            body.push(checked(result, op, lhs, rhs));
            result
        }
    };
    let updated = 10 + body.len();
    body.push(ins(
        updated,
        Operation::VectorAppend {
            vector: V(9),
            value: V(value),
        },
    ));
    body.push(literal(updated + 1, 1));
    body.push(checked(updated + 2, Arithmetic::Add, 8, updated + 1));
    let output = V(updated + 3);
    Function {
        parameters: vec![WORD],
        result: vector,
        blocks: vec![
            Block {
                parameters: vec![(V(0), WORD)],
                instructions: vec![literal(1, 0), ins(2, Operation::VectorEmpty(element))],
                terminator: Terminator::Jump(edge(1, &[0, 1, 2])),
            },
            Block {
                parameters: vec![(V(3), WORD), (V(4), WORD), (V(5), vector)],
                instructions: vec![ins(
                    6,
                    Operation::Compare {
                        ty: WORD,
                        op: Comparison::Less,
                        left: V(4),
                        right: V(3),
                    },
                )],
                terminator: Terminator::Branch {
                    condition: V(6),
                    yes: edge(2, &[3, 4, 5]),
                    no: edge(3, &[5]),
                },
            },
            Block {
                parameters: vec![(V(7), WORD), (V(8), WORD), (V(9), vector)],
                instructions: body,
                terminator: Terminator::Jump(edge(1, &[7, updated + 2, updated])),
            },
            Block {
                parameters: vec![(output, vector)],
                instructions: vec![],
                terminator: Terminator::Return(output),
            },
        ],
    }
}
