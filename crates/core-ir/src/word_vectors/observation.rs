//! Read-only scalar reductions over a single guarded receiver. The cursor and
//! accumulator are ordinary SSA values, never host-side iteration state.
use super::*;
use crate::{Arithmetic, Overflow, ValueId as V};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    /// Read the live length and cast it to u32.
    Length,
    /// Cast the live length to u32 before the checked addition.
    LengthPlusArgument,
    /// Optionally multiply each u32 by its zero-based index and optionally
    /// add a fresh length observation after exhausting the iterator.
    Sum { weighted: bool, add_length: bool },
}

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: V(id),
        operation,
    }
}

fn length(id: usize) -> Instruction {
    instruction(
        id,
        Operation::HostCall {
            capability: HostCapabilityId(0),
            arguments: vec![],
        },
    )
}

fn constant(id: usize, ty: UInt, value: u64) -> Instruction {
    instruction(id, Operation::Literal(Value::UInt { ty, value }))
}

fn narrow(id: usize, value: ValueId) -> Instruction {
    instruction(
        id,
        Operation::Cast {
            value,
            target: UInt::U32,
        },
    )
}

fn binary(id: usize, ty: UInt, op: Arithmetic, left: ValueId, right: ValueId) -> Instruction {
    instruction(
        id,
        Operation::Binary {
            ty,
            op,
            overflow: Overflow::Checked,
            left,
            right,
        },
    )
}

fn edge(id: usize, arguments: Vec<ValueId>) -> Edge {
    Edge {
        target: BlockId(id),
        arguments,
    }
}

impl Observation {
    pub(super) fn kernel(self) -> (Function, &'static [Effect]) {
        let Self::Sum {
            weighted,
            add_length,
        } = self
        else {
            let mut instructions = vec![length(1), narrow(2, V(1))];
            let add = self == Self::LengthPlusArgument;
            if add {
                instructions.push(binary(3, UInt::U32, Arithmetic::Add, V(2), V(0)));
            }
            let block = Block {
                parameters: if add { vec![(V(0), WORD)] } else { vec![] },
                instructions,
                terminator: Terminator::Return(if add { V(3) } else { V(2) }),
            };
            return (
                Function {
                    parameters: if add { vec![WORD] } else { vec![] },
                    result: WORD,
                    blocks: vec![block],
                },
                &[Effect::Length],
            );
        };

        // Snapshot the end once at iterator construction. Each successful
        // next reads one live element before the original checked arithmetic.
        let start = Block {
            parameters: vec![],
            instructions: vec![
                length(0),
                constant(1, UInt::Usize, 0),
                constant(2, UInt::U32, 0),
            ],
            terminator: Terminator::Jump(edge(1, vec![V(0), V(1), V(2)])),
        };
        let check = Block {
            parameters: vec![(V(3), SIZE), (V(4), SIZE), (V(5), WORD)],
            instructions: vec![instruction(
                6,
                Operation::Compare {
                    ty: SIZE,
                    op: Comparison::Less,
                    left: V(4),
                    right: V(3),
                },
            )],
            terminator: Terminator::Branch {
                condition: V(6),
                yes: edge(2, vec![V(3), V(4), V(5)]),
                no: edge(3, vec![V(5)]),
            },
        };
        let mut step = vec![
            instruction(
                10,
                Operation::HostCall {
                    capability: HostCapabilityId(1),
                    arguments: vec![V(8)],
                },
            ),
            constant(11, UInt::Usize, 1),
            binary(12, UInt::Usize, Arithmetic::Add, V(8), V(11)),
        ];
        let item = if weighted {
            step.push(narrow(13, V(8)));
            step.push(binary(14, UInt::U32, Arithmetic::Mul, V(10), V(13)));
            V(14)
        } else {
            V(10)
        };
        step.push(binary(15, UInt::U32, Arithmetic::Add, V(9), item));
        let body = Block {
            parameters: vec![(V(7), SIZE), (V(8), SIZE), (V(9), WORD)],
            instructions: step,
            terminator: Terminator::Jump(edge(1, vec![V(7), V(12), V(15)])),
        };
        let done = Block {
            parameters: vec![(V(16), WORD)],
            instructions: if add_length {
                vec![
                    length(17),
                    narrow(18, V(17)),
                    binary(19, UInt::U32, Arithmetic::Add, V(16), V(18)),
                ]
            } else {
                vec![]
            },
            terminator: Terminator::Return(if add_length { V(19) } else { V(16) }),
        };
        (
            Function {
                parameters: vec![],
                result: WORD,
                blocks: vec![start, check, body, done],
            },
            &[Effect::Length, Effect::Read],
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_effects_are_typed_and_scoped_to_each_kernel() {
        for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
            let build = |op, ty| Entry::typed("inspect".into(), Action::Observe(op), ty, profile);
            for op in [Observation::Length, Observation::LengthPlusArgument] {
                let query = build(op, Element::I32).unwrap();
                assert_eq!(query.effects(), &[Effect::Length]);
            }
            for weighted in [false, true] {
                for add_length in [false, true] {
                    let sum = Observation::Sum {
                        weighted,
                        add_length,
                    };
                    let valid = build(sum, Element::U32).unwrap();
                    assert_eq!(valid.effects(), &[Effect::Length, Effect::Read]);
                    for invalid in [Element::Bool, Element::I32, Element::U8, Element::F64] {
                        assert!(build(sum, invalid).is_err());
                    }
                }
            }
        }
    }
}
