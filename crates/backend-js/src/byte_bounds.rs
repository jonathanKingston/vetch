//! Conservative local proof search only; not a validator or a preservation proof.
//! A hit reuses a completed true guard, never reloads a view's ordinary length.
use core_ir::{
    BlockId, Comparison, Edge, Operation, Terminator, Type, UInt, ValidatedFunction, Value, ValueId,
};

struct Incoming<'a> {
    block: usize,
    edge: &'a Edge,
    is_true: bool,
}
pub(crate) struct BoundsReuse<'a> {
    function: &'a ValidatedFunction,
    incoming: Vec<Vec<Incoming<'a>>>,
    prefix_only: bool,
}
impl<'a> BoundsReuse<'a> {
    pub(crate) fn new(function: &'a ValidatedFunction) -> Self {
        let mut incoming: Vec<Vec<Incoming<'a>>> =
            (0..function.ir().blocks.len()).map(|_| vec![]).collect();
        for (block, source) in function.ir().blocks.iter().enumerate() {
            let mut add = |edge: &'a Edge, is_true| {
                incoming[edge.target.0].push(Incoming {
                    block,
                    edge,
                    is_true,
                })
            };
            match &source.terminator {
                Terminator::Jump(edge) => add(edge, false),
                Terminator::Branch { yes, no, .. } => {
                    add(yes, true);
                    add(no, false);
                }
                Terminator::MatchOptionalRecord { some, none, .. }
                | Terminator::MatchResult {
                    ok: some,
                    err: none,
                    ..
                } => {
                    // Both paths enter the predecessor inventory. Neither
                    // carries an unsigned length comparison witness.
                    add(some, false);
                    add(none, false);
                }
                _ => {}
            }
        }
        Self {
            function,
            incoming,
            prefix_only: false,
        }
    }

    pub(crate) fn loop_prefix(function: &'a ValidatedFunction) -> Self {
        Self {
            prefix_only: true,
            ..Self::new(function)
        }
    }

    // This additional restriction is about *observations*, not range safety.
    // The ordinary proof below still checks the source and both operands.
    // The bindings profile folds only a leading length test followed by a
    // byte read and a checked increment of that same u32 offset.
    fn initial_read(&self, block: usize, pos: usize, index: ValueId) -> bool {
        use core_ir::{Arithmetic, Overflow};
        let ins = &self.function.ir().blocks[block].instructions;
        let [offset, cast, view, _, read, one, add, update, ..] = ins.as_slice() else {
            return false;
        };
        pos == 3
            && matches!(offset.operation, Operation::Copy(_))
            && matches!(cast.operation,Operation::Cast{value,target: UInt::Usize} if value==offset.result && cast.result==index)
            && matches!(view.operation, Operation::Copy(_))
            && matches!(read.operation,Operation::Copy(v) if v == ins[pos].result)
            && matches!(
                one.operation,
                Operation::Literal(Value::UInt {
                    ty: UInt::U32,
                    value: 1
                })
            )
            && matches!(add.operation,Operation::Binary{ty:UInt::U32,op:Arithmetic::Add,overflow:Overflow::Checked,left,right}
                if self.canonical(block,index)==left && right==one.result)
            && matches!(update.operation,Operation::Copy(v) if v == add.result)
    }

    fn initial_test(&self, block: usize) -> bool {
        let blocks = &self.function.ir().blocks;
        let [offset, cast, view, length, compare] = blocks[block].instructions.as_slice() else {
            return false;
        };
        if !matches!(offset.operation, Operation::Copy(_))
            || !matches!(cast.operation,Operation::Cast{value,target:UInt::Usize} if value==offset.result)
            || !matches!(view.operation, Operation::Copy(_))
            || !matches!(length.operation,Operation::ByteSliceLength(v) if v==view.result)
            || !matches!(compare.operation,Operation::Compare{left,right,..} if left==cast.result && right==length.result)
        {
            return false;
        }
        // LLBC can introduce an empty header carrying simultaneous moves.
        // Do not classify an arbitrary forward comparison as a loop guard.
        let mut header = block;
        while let [source] = self.incoming[header].as_slice() {
            if source.block >= header
                || !blocks[source.block].instructions.is_empty()
                || !matches!(blocks[source.block].terminator, Terminator::Jump(_))
            {
                break;
            }
            header = source.block;
        }
        self.incoming[header]
            .iter()
            .any(|source| source.block >= block)
    }
    // Only exact identity aliases. In both supported profiles U32 -> usize is
    // lossless and its native representation remains a Number, including -0.
    fn identity_cast(&self, block: usize, value: ValueId, target: UInt) -> bool {
        let source = self.function.value_type(BlockId(block), value);
        source == Some(Type::UInt(target))
            || (source == Some(Type::UInt(UInt::U32)) && target == UInt::Usize)
    }
    fn canonical(&self, block: usize, mut value: ValueId) -> ValueId {
        let instructions = &self.function.ir().blocks[block].instructions;
        // The validated block is SSA, with definitions before uses.
        for instruction in instructions.iter().rev() {
            if instruction.result == value {
                match instruction.operation {
                    Operation::Copy(source) => value = source,
                    Operation::Cast {
                        value: source,
                        target,
                    } if self.identity_cast(block, source, target) => value = source,
                    _ => break,
                }
            }
        }
        value
    }
    fn pure(&self, block: usize, operation: &Operation) -> bool {
        match operation {
            Operation::Copy(_)
            | Operation::Literal(Value::UInt { .. } | Value::Bool(_) | Value::Unit)
            | Operation::Compare { .. } => true,
            Operation::Cast { value, target } => self.identity_cast(block, *value, *target),
            // In particular, every other length read, get, call, record/storage
            // operation and checked arithmetic revokes this small search.
            _ => false,
        }
    }
    // Functional binds can carry the cast index and observed length through
    // different blocks before the true comparison edge. Trace all remaining
    // equality/provenance obligations together; never resolve each operand along
    // an independently chosen path. Consuming the one selected length read is
    // the only exception to the pure-instruction rule.
    fn guard_provenance(
        &self,
        mut block: usize,
        slice: ValueId,
        index: ValueId,
        left: ValueId,
        length: ValueId,
        downstream_visited: &[bool],
    ) -> bool {
        // [get view, get index, compared index, compared length]. A discharged
        // pair is removed before edge substitution; no stale local IDs survive.
        let mut values = [Some(slice), Some(index), Some(left), Some(length)];
        let mut visited = downstream_visited.to_vec();
        loop {
            if visited[block] {
                return false;
            }
            visited[block] = true;
            let current = &self.function.ir().blocks[block];
            values = values.map(|value| value.map(|value| self.canonical(block, value)));
            if let (Some(index), Some(left)) = (values[1], values[2])
                && index == left
                && self.function.value_type(BlockId(block), index) == Some(Type::UInt(UInt::U32))
            {
                values[1] = None;
                values[2] = None;
            }
            let selected_length = values[3]
                .and_then(|length| current.instructions.iter().position(|i| i.result == length));
            if let Some(position) = selected_length {
                let Operation::ByteSliceLength(view) = current.instructions[position].operation
                else {
                    return false;
                };
                if values[0] != Some(self.canonical(block, view)) {
                    return false;
                }
                values[0] = None;
                values[3] = None;
                // If both obligations are now proved, only instructions after
                // the observation matter. Arbitrary earlier code is not moved.
                if values.iter().all(Option::is_none) {
                    return current.instructions[position + 1..]
                        .iter()
                        .all(|i| self.pure(block, &i.operation));
                }
            }
            if !current
                .instructions
                .iter()
                .enumerate()
                .all(|(position, i)| {
                    Some(position) == selected_length || self.pure(block, &i.operation)
                })
            {
                return false;
            }
            if values.iter().all(Option::is_none) {
                return true;
            }
            if block == 0 || self.incoming[block].len() != 1 {
                return false;
            }
            let incoming = &self.incoming[block][0];
            if visited[incoming.block] {
                return false;
            }
            let substitute = |value| {
                current
                    .parameters
                    .iter()
                    .position(|(id, _)| *id == value)
                    .map(|n| incoming.edge.arguments[n])
            };
            let mut previous = [None; 4];
            for (n, value) in values.into_iter().enumerate() {
                if let Some(value) = value {
                    let Some(argument) = substitute(value) else {
                        return false;
                    };
                    previous[n] = Some(argument);
                }
            }
            values = previous;
            block = incoming.block;
        }
    }
    // The functional importer splits each bind onto an edge. Match the
    // initial loop test, indexed read and checked increment only. The same
    // receiver and index must still be established by the normal proof.
    pub(crate) fn for_word_get(
        &self,
        block: usize,
        pos: usize,
        slice: ValueId,
        index: ValueId,
    ) -> bool {
        self.leading_read(block, pos, index) == Some(true) && self.for_get(block, pos, slice, index)
    }

    fn leading_read(&self, block: usize, pos: usize, index: ValueId) -> Option<bool> {
        use core_ir::{Arithmetic, Overflow};
        let blocks = &self.function.ir().blocks;
        let single = |b: usize| match self.incoming[b].as_slice() {
            [incoming] if b != 0 && incoming.block < b => Some(incoming),
            _ => None,
        };
        let jump = |b| {
            let source = single(b)?;
            matches!(blocks[source.block].terminator, Terminator::Jump(_)).then_some(source)
        };
        let origin = |b: usize, v: ValueId| {
            let position = blocks[b].parameters.iter().position(|(p, _)| *p == v)?;
            Some(single(b)?.edge.arguments[position])
        };
        let read = &blocks[block];
        let Terminator::Jump(next) = &read.terminator else {
            return None;
        };
        let [one, add] = blocks[next.target.0].instructions.as_slice() else {
            return None;
        };
        let Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Add,
            overflow: Overflow::Checked,
            left,
            right,
        } = add.operation
        else {
            return None;
        };
        if pos != 0
            || read.instructions.len() != 1
            || right != one.result
            || !matches!(
                one.operation,
                Operation::Literal(Value::UInt {
                    ty: UInt::U32,
                    value: 1
                })
            )
        {
            return None;
        }
        let offset_block = jump(block)?.block;
        let [cast] = blocks[offset_block].instructions.as_slice() else {
            return None;
        };
        let Operation::Cast {
            value,
            target: UInt::Usize,
        } = cast.operation
        else {
            return None;
        };
        if origin(block, index)? != cast.result
            || origin(block, origin(next.target.0, left)?)? != value
        {
            return None;
        }
        let branch = single(offset_block)?;
        let test = &blocks[branch.block];
        let length = jump(branch.block)?.block;
        let header = jump(length)?.block;
        Some(
            branch.is_true
                && matches!(test.instructions.as_slice(), [cmp] if matches!(cmp.operation, Operation::Compare {op: Comparison::Less, ..}))
                && matches!(blocks[length].instructions.as_slice(), [len] if matches!(len.operation, Operation::ByteSliceLength(_)))
                && matches!(blocks[header].instructions.as_slice(), [cast] if matches!(cast.operation, Operation::Cast{target: UInt::Usize,..}))
                && self.incoming[header].iter().any(|pred| pred.block >= block),
        )
    }

    pub(crate) fn for_get(
        &self,
        mut block: usize,
        mut end: usize,
        mut slice: ValueId,
        mut index: ValueId,
    ) -> bool {
        if self.prefix_only && !self.initial_read(block, end, index) {
            return false;
        }
        let mut visited = vec![false; self.incoming.len()];
        loop {
            if visited[block] {
                return false;
            }
            visited[block] = true;
            let current = &self.function.ir().blocks[block];
            if !current.instructions[..end]
                .iter()
                .all(|i| self.pure(block, &i.operation))
            {
                return false;
            }
            slice = self.canonical(block, slice);
            index = self.canonical(block, index);
            // Entry also has an implicit caller edge; never infer a guard from
            // a backedge into entry. Count edges, not predecessor blocks.
            if block == 0 || self.incoming[block].len() != 1 {
                return false;
            }
            let incoming = &self.incoming[block][0];
            let previous = &self.function.ir().blocks[incoming.block];
            if self.prefix_only
                && !incoming.is_true
                && (!previous.instructions.is_empty()
                    || !matches!(previous.terminator, Terminator::Jump(_)))
            {
                return false;
            }
            // Match edges can carry an implicit payload. Keep them in the
            // predecessor inventory without substituting explicit operands.
            if visited[incoming.block]
                || matches!(
                    previous.terminator,
                    Terminator::MatchOptionalRecord { .. } | Terminator::MatchResult { .. }
                )
            {
                return false;
            }
            let substitute = |value| {
                current
                    .parameters
                    .iter()
                    .position(|(id, _)| *id == value)
                    .map(|n| incoming.edge.arguments[n])
            };
            let (Some(previous_slice), Some(previous_index)) =
                (substitute(slice), substitute(index))
            else {
                return false;
            };
            // Substitute both operands simultaneously, before canonicalizing in
            // the predecessor. Value IDs are local and may be reordered/reused.
            block = incoming.block;
            slice = self.canonical(block, previous_slice);
            index = self.canonical(block, previous_index);
            if incoming.is_true
                && let Terminator::Branch { condition, .. } = previous.terminator
            {
                let condition = self.canonical(block, condition);
                let compare = previous.instructions.iter().find(|i| i.result == condition);
                if let Some(Operation::Compare {
                    ty: Type::UInt(UInt::Usize),
                    op: Comparison::Less,
                    left,
                    right,
                }) = compare.map(|i| &i.operation)
                    && self.guard_provenance(block, slice, index, *left, *right, &visited)
                {
                    return !self.prefix_only || self.initial_test(block);
                }
            }
            end = previous.instructions.len();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn storage_operations_and_other_effects_are_never_transparent() {
        let function = core_ir::Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![core_ir::Block {
                parameters: vec![],
                instructions: vec![core_ir::Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(0)),
            }],
        }
        .validate(core_ir::PointerWidth::Bits64)
        .unwrap();
        let analysis = BoundsReuse::new(&function);
        for operation in [
            Operation::RecordRead {
                record: ValueId(0),
                field: 0,
            },
            Operation::RecordWrite {
                record: ValueId(0),
                field: 0,
                value: ValueId(0),
            },
            Operation::RecordSnapshot(ValueId(0)),
            Operation::Call {
                function: core_ir::FunctionId(0),
                arguments: vec![],
            },
            Operation::ByteSliceLength(ValueId(0)),
            Operation::ByteSliceGet {
                slice: ValueId(0),
                index: ValueId(0),
            },
        ] {
            assert!(!analysis.pure(0, &operation));
        }
    }
}
