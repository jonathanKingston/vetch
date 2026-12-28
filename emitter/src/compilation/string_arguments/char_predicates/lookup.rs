//! Non-ASCII branch of the authenticated two-level predicate. All
//! arithmetic fits u32 on both targets by Tables::bounded. A missing
//! trie row uses the indexed fallback, even outside the BMP.
use super::{Id, Type, UInt, WORD, c, tables::Tables};
use c::{
    Arithmetic as A, Block, BlockId, Comparison, Edge, Instruction, Operation as Op, Terminator,
    WordOp,
};
use std::sync::Arc;

struct Builder {
    next: usize,
    parameters: Vec<(Id, Type)>,
    instructions: Vec<Instruction>,
}

impl Builder {
    fn param(&mut self, ty: Type) -> Id {
        let id = Id(self.next);
        self.next += 1;
        self.parameters.push((id, ty));
        id
    }

    fn emit(&mut self, operation: Op) -> Id {
        let result = Id(self.next);
        self.next += 1;
        self.instructions.push(Instruction { result, operation });
        result
    }

    fn number(&mut self, n: u32) -> Id {
        self.emit(Op::Literal(c::Value::UInt {
            ty: UInt::U32,
            value: n.into(),
        }))
    }

    fn calc(&mut self, op: A, left: Id, right: Id) -> Id {
        self.emit(Op::Binary {
            ty: UInt::U32,
            op,
            overflow: c::Overflow::Checked,
            left,
            right,
        })
    }

    fn widen(&mut self, value: Id) -> Id {
        self.emit(Op::Cast {
            value,
            target: UInt::U32,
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

pub(super) fn append(blocks: &mut Vec<Block>, next: usize, tables: Tables) {
    let mut b = Builder {
        next,
        parameters: vec![],
        instructions: vec![],
    };
    let hit = BlockId(blocks.len() + 1);
    let leaf = BlockId(blocks.len() + 2);
    let point = b.param(WORD);
    let eight = b.number(8);
    let byte = b.calc(A::Div, point, eight);
    let width = b.number(tables.width);
    let row = b.calc(A::Div, byte, width);
    let size = b.number(tables.trie.len() as u32);
    let present = b.emit(Op::Compare {
        ty: WORD,
        op: Comparison::Less,
        left: row,
        right: size,
    });
    let trie = Arc::<[u8]>::from(tables.trie);
    // unwrap_or evaluates its fallback even when get succeeds.
    let index = b.number(tables.fallback);
    let fallback = b.emit(Op::StaticByte {
        bytes: trie.clone(),
        index,
    });
    blocks.push(b.finish(Terminator::Branch {
        condition: present,
        yes: Edge {
            target: hit,
            arguments: vec![point, byte, row],
        },
        no: Edge {
            target: leaf,
            arguments: vec![point, byte, fallback],
        },
    }));

    let point = b.param(WORD);
    let byte = b.param(WORD);
    let row = b.param(WORD);
    let chunk = b.emit(Op::StaticByte {
        bytes: trie,
        index: row,
    });
    blocks.push(b.finish(Terminator::Jump(Edge {
        target: leaf,
        arguments: vec![point, byte, chunk],
    })));

    let point = b.param(WORD);
    let byte = b.param(WORD);
    let chunk = b.param(Type::UInt(UInt::U8));
    let chunk = b.widen(chunk);
    let width = b.number(tables.width);
    let product = b.calc(A::Mul, chunk, width);
    let two = b.number(2);
    let half = b.calc(A::Div, product, two);
    let base = b.number(tables.base);
    let start = b.calc(A::Add, base, half);
    let low = b.calc(A::Rem, byte, width);
    let offset = b.calc(A::Add, start, low);
    let data = b.emit(Op::StaticByte {
        bytes: tables.leaf.into(),
        index: offset,
    });
    let left = b.widen(data);
    let eight = b.number(8);
    let right = b.calc(A::Rem, point, eight);
    let selected = b.emit(Op::Word32 {
        op: WordOp::Shr,
        left,
        right,
    });
    let one = b.number(1);
    let masked = b.emit(Op::Word32 {
        op: WordOp::And,
        left: selected,
        right: one,
    });
    let zero = b.number(0);
    let result = b.emit(Op::Compare {
        ty: WORD,
        op: Comparison::NotEqual,
        left: masked,
        right: zero,
    });
    blocks.push(b.finish(Terminator::Return(result)));
}
