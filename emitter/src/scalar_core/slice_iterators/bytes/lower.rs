//! Each iterator snapshots its extent and reads one live byte per step.
//! Fold and short-circuit predicates carry the same traversal state.
use super::{Capture, Consumer, Plan, Predicate, Result};
use core_ir::{
    Arithmetic, Block, BlockId, Comparison, Edge, Function, Instruction, Operation, Overflow,
    Terminator, Type, UInt, Value, ValueId,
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
fn accumulate(width: UInt, initial: u64, increment: Increment) -> Function {
    let mut b = Builder::default();
    let count = Type::UInt(width);
    let slice = b.arg(Type::ByteSlice);
    let (needle, comparison) = match increment {
        Increment::Compare(op) => (b.arg(BYTE), Some((op, None))),
        Increment::Filter(test) => (
            b.literal(UInt::U8, u64::from(test.limit)),
            Some((test.op, test.shift)),
        ),
        // An unconditional sum needs no public predicate argument.
        Increment::Byte => (b.literal(UInt::U8, 0), None),
    };
    let parameters = b.parameters.iter().map(|(_, t)| *t).collect();
    let cursor = Cursor::start(&mut b, slice, needle);
    let initial = b.literal(width, initial);
    let start = b.finish(Terminator::Jump(cursor.edge(TEST, &[initial])));

    let cursor = Cursor::params(&mut b);
    let total = b.arg(count);
    let condition = cursor.has_byte(&mut b);
    let test = b.finish(Terminator::Branch {
        condition,
        yes: cursor.edge(APPLY, &[total]),
        no: done(total),
    });

    let cursor = Cursor::params(&mut b);
    let total = b.arg(count);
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
    let total = b.arg(count);
    let increment = b.arg(count);
    let sum = b.add(width, total, increment);
    let next = cursor.next(&mut b, &[sum]);

    let value = b.arg(count);
    let result = if comparison.is_none() {
        value
    } else {
        b.emit(Operation::Cast {
            value,
            target: UInt::Usize,
        })
    };
    let exit = b.finish(Terminator::Return(result));
    Function {
        parameters,
        result: if comparison.is_none() { count } else { SIZE },
        blocks: vec![start, test, apply, next, exit],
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
    let (slice, probe, op) = match (plan.capture, predicate) {
        (Capture::None, Predicate::Literal(op, value)) => (
            b.arg(Type::ByteSlice),
            b.literal(UInt::U8, value.into()),
            op,
        ),
        (Capture::Byte, Predicate::Capture(op)) => {
            if plan.consumer.needle_first() {
                let needle = b.arg(BYTE);
                (b.arg(Type::ByteSlice), needle, op)
            } else {
                (b.arg(Type::ByteSlice), b.arg(BYTE), op)
            }
        }
        _ => return Err(super::BAD.into()),
    };
    if !matches!(op, Comparison::Equal | Comparison::NotEqual) {
        return Err(super::BAD.into());
    }
    let parameters = b.parameters.iter().map(|(_, t)| *t).collect();
    let reverse = plan.consumer.reverse();
    let mut cursor = Cursor::start(&mut b, slice, probe);
    if reverse {
        cursor.index = cursor.length;
    }
    let start = b.finish(Terminator::Jump(cursor.edge(TEST, &[])));

    let cursor = Cursor::params(&mut b);
    let condition = if reverse {
        let zero = b.literal(UInt::Usize, 0);
        b.compare(SIZE, Comparison::Less, zero, cursor.index)
    } else {
        cursor.has_byte(&mut b)
    };
    let test = b.finish(Terminator::Branch {
        condition,
        yes: cursor.edge(APPLY, &[]),
        no: Edge {
            target: DONE,
            arguments: vec![],
        },
    });

    let mut cursor = Cursor::params(&mut b);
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
    let apply = b.finish(Terminator::Branch {
        condition,
        yes: Edge {
            target: HIT,
            arguments: vec![cursor.index],
        },
        no: cursor.edge(NEXT, &[]),
    });
    let cursor = Cursor::params(&mut b);
    let next = if reverse {
        b.finish(Terminator::Jump(cursor.edge(TEST, &[])))
    } else {
        cursor.next(&mut b, &[])
    };

    let none = b.emit(Operation::OptionNone(PAYLOAD));
    let exhausted = b.finish(Terminator::Return(none));
    let index = b.arg(SIZE);
    let some = b.emit(Operation::OptionSome(index));
    let found = b.finish(Terminator::Return(some));
    Ok(Function {
        parameters,
        result: Type::Option(PAYLOAD),
        blocks: vec![start, test, apply, next, exhausted, found],
    })
}
