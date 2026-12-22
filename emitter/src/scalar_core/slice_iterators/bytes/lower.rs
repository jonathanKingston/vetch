//! Each iterator snapshots its extent and reads one live byte per step.
//! Fold and short-circuit predicates carry the same traversal state.
use super::{Capture, Consumer, Plan, Predicate, Result};
use core_ir::{
    Arithmetic, Block, BlockId, Comparison, Edge, Function, Instruction, Operation, Overflow,
    PointerWidth, Terminator, Trap, Type, UInt, Value, ValueId, VectorElement,
};

const TEST: BlockId = BlockId(1);
const APPLY: BlockId = BlockId(2);
const NEXT: BlockId = BlockId(3);
const DONE: BlockId = BlockId(4);
const UPPER: BlockId = BlockId(5);
const BYTE: Type = Type::UInt(UInt::U8);
const SIZE: Type = Type::UInt(UInt::Usize);

#[derive(Default)]
struct Builder {
    next: usize,
    parameters: Vec<(ValueId, Type)>,
    instructions: Vec<Instruction>,
}

impl Builder {
    fn fresh(&mut self) -> ValueId {
        let value = ValueId(self.next);
        self.next += 1;
        value
    }
    fn arg(&mut self, ty: Type) -> ValueId {
        let value = self.fresh();
        self.parameters.push((value, ty));
        value
    }
    fn emit(&mut self, operation: Operation) -> ValueId {
        let result = self.fresh();
        self.instructions.push(Instruction { result, operation });
        result
    }
    fn literal(&mut self, ty: UInt, value: u64) -> ValueId {
        self.emit(Operation::Literal(Value::UInt { ty, value }))
    }
    fn add(&mut self, ty: UInt, left: ValueId, right: ValueId) -> ValueId {
        self.emit(Operation::Binary {
            ty,
            op: Arithmetic::Add,
            overflow: Overflow::Checked,
            left,
            right,
        })
    }
    fn compare(&mut self, ty: Type, op: Comparison, left: ValueId, right: ValueId) -> ValueId {
        self.emit(Operation::Compare {
            ty,
            op,
            left,
            right,
        })
    }
    fn finish(&mut self, terminator: Terminator) -> Block {
        Block {
            parameters: std::mem::take(&mut self.parameters),
            instructions: std::mem::take(&mut self.instructions),
            terminator,
        }
    }
}

struct Cursor {
    slice: ValueId,
    probe: ValueId,
    length: ValueId,
    index: ValueId,
}
impl Cursor {
    fn start(b: &mut Builder, slice: ValueId, probe: ValueId) -> Self {
        Self {
            slice,
            probe,
            length: b.emit(Operation::ByteSliceLength(slice)),
            index: b.literal(UInt::Usize, 0),
        }
    }
    fn params(b: &mut Builder) -> Self {
        Self {
            slice: b.arg(Type::ByteSlice),
            probe: b.arg(BYTE),
            length: b.arg(SIZE),
            index: b.arg(SIZE),
        }
    }
    fn edge(&self, target: BlockId, extra: &[ValueId]) -> Edge {
        let mut arguments = vec![self.slice, self.probe, self.length, self.index];
        arguments.extend_from_slice(extra);
        Edge { target, arguments }
    }
    fn next(mut self, b: &mut Builder, extra: &[ValueId]) -> Block {
        let one = b.literal(UInt::Usize, 1);
        self.index = b.add(UInt::Usize, self.index, one);
        b.finish(Terminator::Jump(self.edge(TEST, extra)))
    }
    fn has_byte(&self, b: &mut Builder) -> ValueId {
        b.compare(SIZE, Comparison::Less, self.index, self.length)
    }
    fn read(&self, b: &mut Builder) -> ValueId {
        b.emit(Operation::ByteSliceGet {
            slice: self.slice,
            index: self.index,
        })
    }
    fn decision(&self, condition: ValueId, all: bool, upper: Option<ValueId>) -> Terminator {
        let advance = self.edge(NEXT, &[]);
        let stop = done(condition);
        let (mut yes, no) = if all {
            (advance, stop)
        } else {
            (stop, advance)
        };
        // The high bound consumes the same byte, never a second JS read.
        if let Some(byte) = upper {
            yes = self.edge(UPPER, &[byte]);
        }
        Terminator::Branch { condition, yes, no }
    }
}

fn done(value: ValueId) -> Edge {
    Edge {
        target: DONE,
        arguments: vec![value],
    }
}

enum Increment {
    Compare(Comparison),
    Filter(super::FilterPredicate),
    Byte,
    Collect(PointerWidth),
}
pub(super) fn function(width: UInt, initial: u64, predicate: Comparison) -> Function {
    accumulate(width, initial, Increment::Compare(predicate))
}
pub(super) fn filtered_count(test: super::FilterPredicate) -> Function {
    accumulate(UInt::Usize, 0, Increment::Filter(test))
}
pub(super) fn mapped_sum(width: UInt) -> Function {
    accumulate(width, 0, Increment::Byte)
}
pub(super) fn mapped_collect(width: UInt, pointer: PointerWidth) -> Function {
    accumulate(width, 0, Increment::Collect(pointer))
}
fn accumulate(width: UInt, initial: u64, increment: Increment) -> Function {
    let mut b = Builder::default();
    let element = VectorElement::UInt(width);
    let accumulator = if matches!(increment, Increment::Collect(_)) {
        Type::Vector(element)
    } else {
        Type::UInt(width)
    };
    let check_capacity = matches!(increment, Increment::Collect(PointerWidth::Bits32));
    let slice = b.arg(Type::ByteSlice);
    let (needle, comparison) = match increment {
        Increment::Compare(op) => (b.arg(BYTE), Some((op, None))),
        Increment::Filter(test) => (
            b.literal(UInt::U8, u64::from(test.limit)),
            Some((test.op, test.shift)),
        ),
        // An unconditional map needs no public predicate argument.
        Increment::Byte | Increment::Collect(_) => (b.literal(UInt::U8, 0), None),
    };
    let parameters = b.parameters.iter().map(|(_, t)| *t).collect();
    let cursor = Cursor::start(&mut b, slice, needle);
    let initial = if matches!(accumulator, Type::Vector(_)) {
        b.emit(Operation::VectorEmpty(element))
    } else {
        b.literal(width, initial)
    };
    let enter = cursor.edge(TEST, &[initial]);
    let start = if check_capacity {
        // Map over a slice preserves exact size. Vec reserves the entire
        // allocation before the first read. A 64-bit isize fits every
        // admitted JS byte view, even at four bytes per output element.
        let first_invalid = (1_u64 << 31) / if width == UInt::U8 { 1 } else { 4 };
        let limit = b.literal(UInt::Usize, first_invalid);
        let condition = b.compare(SIZE, Comparison::Less, cursor.length, limit);
        b.finish(Terminator::Branch {
            condition,
            yes: enter,
            no: Edge {
                target: BlockId(5),
                arguments: vec![],
            },
        })
    } else {
        b.finish(Terminator::Jump(enter))
    };

    let cursor = Cursor::params(&mut b);
    let total = b.arg(accumulator);
    let condition = cursor.has_byte(&mut b);
    let test = b.finish(Terminator::Branch {
        condition,
        yes: cursor.edge(APPLY, &[total]),
        no: done(total),
    });

    let cursor = Cursor::params(&mut b);
    let total = b.arg(accumulator);
    let byte = cursor.read(&mut b);
    let apply = if let Some((predicate, shift)) = comparison {
        // The checked shift amount is less than eight. Widen for Word32 and
        // truncate before the comparison to preserve Rust's u8 left shift.
        let byte = if let Some((op, n)) = shift {
            let left = b.emit(Operation::Cast {
                value: byte,
                target: UInt::U32,
            });
            let right = b.literal(UInt::U32, u64::from(n));
            let shifted = b.emit(Operation::Word32 { op, left, right });
            b.emit(Operation::Cast {
                value: shifted,
                target: UInt::U8,
            })
        } else {
            byte
        };
        let condition = b.compare(BYTE, predicate, byte, cursor.probe);
        let one = b.literal(width, 1);
        let zero = b.literal(width, 0);
        b.finish(Terminator::Branch {
            condition,
            yes: cursor.edge(NEXT, &[total, one]),
            no: cursor.edge(NEXT, &[total, zero]),
        })
    } else {
        let value = if width == UInt::U8 {
            byte
        } else {
            b.emit(Operation::Cast {
                value: byte,
                target: width,
            })
        };
        b.finish(Terminator::Jump(cursor.edge(NEXT, &[total, value])))
    };

    let cursor = Cursor::params(&mut b);
    let total = b.arg(accumulator);
    let value = b.arg(Type::UInt(width));
    let updated = if matches!(accumulator, Type::Vector(_)) {
        b.emit(Operation::VectorAppendWithCapacityTrap {
            vector: total,
            value,
        })
    } else {
        b.add(width, total, value)
    };
    let next = cursor.next(&mut b, &[updated]);

    let value = b.arg(accumulator);
    let result = if comparison.is_none() {
        value
    } else {
        b.emit(Operation::Cast {
            value,
            target: UInt::Usize,
        })
    };
    let exit = b.finish(Terminator::Return(result));
    let mut blocks = vec![start, test, apply, next, exit];
    if check_capacity {
        blocks.push(b.finish(Terminator::Trap(Trap::Explicit)));
    }
    Function {
        parameters,
        result: if comparison.is_none() {
            accumulator
        } else {
            SIZE
        },
        blocks,
    }
}

/// The empty result is true for all and false for any. A decisive byte
/// returns its predicate immediately, bypassing the increment and backedge.
pub(super) fn short_circuit(plan: &Plan<'_>, predicate: Predicate) -> Result<Function> {
    let all = plan.consumer == Consumer::All;
    let mut b = Builder::default();
    let text = plan.text.is_some();
    let input = b.arg(if text { Type::Str } else { Type::ByteSlice });
    let arg = match plan.capture {
        Capture::None => None,
        Capture::Byte => Some(b.arg(BYTE)),
        Capture::BytePair => return Err(super::BAD.into()),
        Capture::Word => Some(b.arg(Type::UInt(UInt::U32))),
        Capture::Char => Some(b.arg(Type::Str)),
    };
    let parameters = b.parameters.iter().map(|(_, t)| *t).collect();
    let slice = if text {
        b.emit(Operation::StrAsBytes(input))
    } else {
        input
    };
    let (op, probe, upper) = match (predicate, arg) {
        (Predicate::Literal(op, n), None) => (op, b.literal(UInt::U8, u64::from(n)), None),
        (Predicate::Interval(low, high), None) => (
            Comparison::GreaterEqual,
            b.literal(UInt::U8, u64::from(low)),
            Some(high),
        ),
        (Predicate::Capture(op), Some(mut value)) => {
            if plan.capture == Capture::Char {
                value = b.emit(Operation::StrChar {
                    view: value,
                    part: core_ir::CharPart::Only,
                });
            }
            if plan.capture != Capture::Byte {
                value = b.emit(Operation::Cast {
                    value,
                    target: UInt::U8,
                });
            }
            (op, value, None)
        }
        _ => return Err(super::BAD.into()),
    };
    let cursor = Cursor::start(&mut b, slice, probe);
    let start = b.finish(Terminator::Jump(cursor.edge(TEST, &[])));

    let cursor = Cursor::params(&mut b);
    let condition = cursor.has_byte(&mut b);
    let neutral = b.emit(Operation::Literal(Value::Bool(all)));
    let test = b.finish(Terminator::Branch {
        condition,
        yes: cursor.edge(APPLY, &[]),
        no: done(neutral),
    });

    let cursor = Cursor::params(&mut b);
    let byte = cursor.read(&mut b);
    let condition = b.compare(BYTE, op, byte, cursor.probe);
    let apply = b.finish(cursor.decision(condition, all, upper.map(|_| byte)));

    let next = Cursor::params(&mut b).next(&mut b, &[]);
    let value = b.arg(Type::Bool);
    let exit = b.finish(Terminator::Return(value));
    let mut blocks = vec![start, test, apply, next, exit];
    if let Some(high) = upper {
        let cursor = Cursor::params(&mut b);
        let byte = b.arg(BYTE);
        let limit = b.literal(UInt::U8, u64::from(high));
        let condition = b.compare(BYTE, Comparison::LessEqual, byte, limit);
        blocks.push(b.finish(cursor.decision(condition, all, None)));
    }
    Ok(Function {
        parameters,
        result: Type::Bool,
        blocks,
    })
}

/// A forward search increments only after a miss at i < len. A reverse
/// search starts at len and decrements only while i > 0, before reading.
/// Both report the original slice index and stop before a second read.
pub(super) fn position(plan: &Plan<'_>, predicate: Predicate) -> Result<Function> {
    use core_ir::OptionPayload;
    const HIT: BlockId = BlockId(5);
    const PAYLOAD: OptionPayload = OptionPayload::UInt(UInt::Usize);
    let mut b = Builder::default();
    const SECOND: BlockId = BlockId(6);
    let input = if plan.text.is_some() {
        Type::Str
    } else {
        Type::ByteSlice
    };
    let mut second = None;
    let (data, probe, op, upper) = match (plan.capture, predicate) {
        (
            Capture::None,
            Predicate::Literal(op @ (Comparison::Equal | Comparison::NotEqual), value),
        ) => (b.arg(input), b.literal(UInt::U8, value.into()), op, None),
        (Capture::Byte, Predicate::Capture(op @ (Comparison::Equal | Comparison::NotEqual))) => {
            if plan.consumer.needle_first() {
                let needle = b.arg(BYTE);
                (b.arg(input), needle, op, None)
            } else {
                (b.arg(input), b.arg(BYTE), op, None)
            }
        }
        (Capture::BytePair, Predicate::EitherByte) => {
            let (data, first, other) = if plan.consumer.needle_first() {
                let first = b.arg(BYTE);
                let other = b.arg(BYTE);
                (b.arg(input), first, other)
            } else {
                (b.arg(input), b.arg(BYTE), b.arg(BYTE))
            };
            second = Some(other);
            (data, first, Comparison::Equal, None)
        }
        (Capture::None, Predicate::Outside(low, high)) => (
            b.arg(input),
            b.literal(UInt::U8, low.into()),
            Comparison::Less,
            Some(high),
        ),
        _ => return Err(super::BAD.into()),
    };
    let parameters = b.parameters.iter().map(|(_, t)| *t).collect();
    // Keep the optional index in UTF-8 bytes, even inside a Unicode scalar.
    let slice = if plan.text.is_some() {
        b.emit(Operation::StrAsBytes(data))
    } else {
        data
    };
    let reverse = plan.consumer.reverse();
    let mut cursor = Cursor::start(&mut b, slice, probe);
    if reverse {
        cursor.index = cursor.length;
    }
    let start = b.finish(Terminator::Jump(cursor.edge(TEST, second.as_slice())));
    let extra = |b: &mut Builder| second.map(|_| b.arg(BYTE));

    let cursor = Cursor::params(&mut b);
    let other = extra(&mut b);
    let condition = if reverse {
        let zero = b.literal(UInt::Usize, 0);
        b.compare(SIZE, Comparison::Less, zero, cursor.index)
    } else {
        cursor.has_byte(&mut b)
    };
    let test = b.finish(Terminator::Branch {
        condition,
        yes: cursor.edge(APPLY, other.as_slice()),
        no: Edge {
            target: DONE,
            arguments: vec![],
        },
    });

    let mut cursor = Cursor::params(&mut b);
    let other = extra(&mut b);
    if reverse {
        let one = b.literal(UInt::Usize, 1);
        cursor.index = b.emit(Operation::Binary {
            ty: UInt::Usize,
            op: Arithmetic::Sub,
            overflow: Overflow::Checked,
            left: cursor.index,
            right: one,
        });
    }
    let byte = cursor.read(&mut b);
    let condition = b.compare(BYTE, op, byte, cursor.probe);
    let hit = |cursor: &Cursor, condition, no| Terminator::Branch {
        condition,
        yes: Edge {
            target: HIT,
            arguments: vec![cursor.index],
        },
        no,
    };
    let miss = if let Some(other) = other {
        cursor.edge(SECOND, &[other, byte])
    } else if upper.is_some() {
        cursor.edge(SECOND, &[byte])
    } else {
        cursor.edge(NEXT, &[])
    };
    let apply = b.finish(hit(&cursor, condition, miss));
    let cursor = Cursor::params(&mut b);
    let other = extra(&mut b);
    let next = if reverse {
        b.finish(Terminator::Jump(cursor.edge(TEST, other.as_slice())))
    } else {
        cursor.next(&mut b, other.as_slice())
    };

    let none = b.emit(Operation::OptionNone(PAYLOAD));
    let exhausted = b.finish(Terminator::Return(none));
    let index = b.arg(SIZE);
    let some = b.emit(Operation::OptionSome(index));
    let found = b.finish(Terminator::Return(some));
    let mut blocks = vec![start, test, apply, next, exhausted, found];
    if upper.is_some() || second.is_some() {
        // Both comparisons use the same byte and unchanged original index.
        let cursor = Cursor::params(&mut b);
        let other = extra(&mut b);
        let byte = b.arg(BYTE);
        let (op, limit) = match upper {
            Some(high) => (Comparison::Greater, b.literal(UInt::U8, high.into())),
            None => (Comparison::Equal, other.ok_or(super::BAD)?),
        };
        let matched = b.compare(BYTE, op, byte, limit);
        blocks.push(b.finish(hit(&cursor, matched, cursor.edge(NEXT, other.as_slice()))));
    }
    Ok(Function {
        parameters,
        result: Type::Option(PAYLOAD),
        blocks,
    })
}
