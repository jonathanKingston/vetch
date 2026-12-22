//! Materialize only a checked, single observation of a borrowed str.
//! Both directions use the existing validated scalar operations. The
//! reverse path is deliberately linear until a last-scalar op is available.
use core_ir::{
    self as c, Block, BlockId, CharPart, Comparison, Edge, Function, Instruction, Operation as Op,
    OptionPayload, Terminator, Type, UInt, Value, ValueId as Id,
};

const WORD: Type = Type::UInt(UInt::U32);
#[derive(Debug)]
pub(super) enum Arm {
    None,
    Some,
    Unwrap,
    Current,
    Literal(char),
    Number(u32),
    Bool(bool),
    Test(Comparison, char),
    Range(char, char),
    Cases {
        tests: Vec<(char, usize)>,
        arms: Vec<Arm>,
        default: usize,
    },
}

struct Graph {
    next: usize,
    blocks: Vec<Block>,
}

fn edge(target: BlockId, arg: Id) -> Edge {
    Edge {
        target,
        arguments: vec![arg],
    }
}
fn number(n: u32) -> Op {
    Op::Literal(Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    })
}

impl Graph {
    fn id(&mut self) -> Id {
        self.next += 1;
        Id(self.next - 1)
    }
    fn block(&mut self) -> (BlockId, Id) {
        let b = BlockId(self.blocks.len());
        let view = self.id();
        self.blocks.push(Block {
            parameters: vec![(view, Type::Str)],
            instructions: vec![],
            terminator: Terminator::Trap(c::Trap::Explicit),
        });
        (b, view)
    }
    fn emit(&mut self, b: BlockId, operation: Op) -> Id {
        let result = self.id();
        self.blocks[b.0]
            .instructions
            .push(Instruction { result, operation });
        result
    }
    fn test(&mut self, b: BlockId, view: Id, op: Comparison, ch: char) -> Id {
        let left = self.emit(
            b,
            Op::StrChar {
                view,
                part: CharPart::CodePoint,
            },
        );
        let right = self.emit(b, number(ch as u32));
        self.emit(
            b,
            Op::Compare {
                ty: WORD,
                op,
                left,
                right,
            },
        )
    }
    fn arm(&mut self, arm: Arm, ty: Type) -> BlockId {
        if let Arm::Range(start, end) = arm {
            let (lo, view) = self.block();
            let condition = self.test(lo, view, Comparison::GreaterEqual, start);
            let yes = self.arm(Arm::Test(Comparison::LessEqual, end), Type::Bool);
            let no = self.arm(Arm::Bool(false), Type::Bool);
            self.blocks[lo.0].terminator = Terminator::Branch {
                condition,
                yes: edge(yes, view),
                no: edge(no, view),
            };
            return lo;
        }
        if let Arm::Cases {
            tests,
            arms,
            default,
        } = arm
        {
            let targets: Vec<_> = arms
                .into_iter()
                .map(|action| self.arm(action, ty))
                .collect();
            let mut fallback = targets[default];
            for (ch, index) in tests.into_iter().rev() {
                let (b, view) = self.block();
                let condition = self.test(b, view, Comparison::Equal, ch);
                self.blocks[b.0].terminator = Terminator::Branch {
                    condition,
                    yes: edge(targets[index], view),
                    no: edge(fallback, view),
                };
                fallback = b;
            }
            return fallback;
        }
        let (b, view) = self.block();
        let result = match arm {
            Arm::Unwrap => return b,
            Arm::None => self.emit(b, Op::OptionNone(OptionPayload::String)),
            Arm::Some | Arm::Current if ty != WORD => {
                let head = self.emit(
                    b,
                    Op::StrChar {
                        view,
                        part: CharPart::First,
                    },
                );
                let scalar = self.emit(b, Op::StringFromStr(head));
                if matches!(arm, Arm::Some) {
                    self.emit(b, Op::OptionSome(scalar))
                } else {
                    scalar
                }
            }
            Arm::Current => self.emit(
                b,
                Op::StrChar {
                    view,
                    part: CharPart::CodePoint,
                },
            ),
            Arm::Literal(ch) if ty == WORD => self.emit(b, number(ch as u32)),
            Arm::Literal(ch) => {
                let value = self.emit(b, Op::Literal(Value::Str(ch.to_string().into())));
                self.emit(b, Op::StringFromStr(value))
            }
            Arm::Number(value) => self.emit(b, number(value)),
            Arm::Bool(bit) => self.emit(b, Op::Literal(Value::Bool(bit))),
            Arm::Test(op, ch) => self.test(b, view, op, ch),
            _ => unreachable!("validated arm kind"),
        };
        self.blocks[b.0].terminator = Terminator::Return(result);
        b
    }
}

pub(super) fn build(result: Type, back: bool, some: Arm, none: Arm) -> Function {
    let mut g = Graph {
        next: 0,
        blocks: vec![],
    };
    let (entry, input) = g.block();
    let empty = g.emit(entry, Op::StrIsEmpty(input));
    // is_some and is_none require no decoding or reverse traversal.
    if let (Arm::Bool(a), Arm::Bool(b)) = (&some, &none)
        && a != b
    {
        let bit = if *a {
            g.emit(entry, Op::Not(empty))
        } else {
            empty
        };
        g.blocks[entry.0].terminator = Terminator::Return(bit);
    } else {
        let absent = g.arm(none, result);
        let mut present = g.arm(some, result);
        if back {
            let (suffix, text) = g.block();
            let rest = g.emit(
                suffix,
                Op::StrChar {
                    view: text,
                    part: CharPart::Rest,
                },
            );
            let last = g.emit(suffix, Op::StrIsEmpty(rest));
            g.blocks[suffix.0].terminator = Terminator::Branch {
                condition: last,
                yes: edge(present, text),
                no: edge(suffix, rest),
            };
            present = suffix;
        }
        g.blocks[entry.0].terminator = Terminator::Branch {
            condition: empty,
            yes: edge(absent, input),
            no: edge(present, input),
        };
    }
    Function {
        parameters: vec![Type::Str],
        result,
        blocks: g.blocks,
    }
}
