//! Bounded, single-header loops. The preheader is straight-line and the
//! iteration is a forward tree after cutting the back edges. Small shared
//! suffixes may occur repeatedly in the tree but execute on only one path.
use super::{byte_bounds::BoundsReuse, comparison, unsigned};
use core_ir::{
    Arithmetic, BlockId, Edge, Operation, Terminator, Type, ValidatedFunction, Value, ValueId,
};
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::BTreeMap;

pub(super) fn header(f: &ValidatedFunction) -> Option<usize> {
    let blocks = &f.ir().blocks;
    if !cfg!(feature = "compact-control") || blocks.len() > 64 {
        return None;
    }
    let mut header = blocks.len();
    for (i, block) in blocks.iter().enumerate() {
        if block.parameters.len() > 32 {
            return None;
        }
        for instr in &block.instructions {
            match instr.operation {
                Operation::Literal(Value::Bool(_) | Value::UInt { .. })
                | Operation::Copy(_)
                | Operation::ByteSliceLength(_)
                | Operation::ByteSliceGet { .. }
                | Operation::Compare { .. }
                | Operation::Binary {
                    ty: core_ir::UInt::U32,
                    op: Arithmetic::Add | Arithmetic::Sub,
                    overflow: core_ir::Overflow::Checked,
                    ..
                }
                | Operation::Record { .. } => {}
                Operation::Cast { value, target } => {
                    let Type::UInt(source) = f.value_type(BlockId(i), value)? else {
                        return None;
                    };
                    if unsigned::cast_kind(source, target, f.profile()).is_some() {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let mut visit = |e: &Edge| {
            if e.target.0 <= i {
                header = header.min(e.target.0);
            }
        };
        match &block.terminator {
            Terminator::Jump(e) => visit(e),
            Terminator::Branch { yes, no, .. } => {
                visit(yes);
                visit(no);
            }
            Terminator::Return(_) | Terminator::Trap(_) => {}
            _ => return None,
        }
    }
    let h = header;
    if h == blocks.len()
        || h == 0
        || blocks[..h]
            .iter()
            .enumerate()
            .any(|(i, b)| !matches!(&b.terminator, Terminator::Jump(e) if e.target.0 == i + 1))
    {
        return None;
    }
    // Block numbering need not be topological. Walk the cut graph exactly
    // as emission would. A second cycle or excessive sharing exhausts a cap.
    let mut paths = vec![0; blocks.len()];
    let mut pending = vec![0];
    let mut budget = 512usize;
    while let Some(i) = pending.pop() {
        let b = &blocks[i];
        paths[i] += 1;
        if paths[i] > 4 {
            return None;
        }
        budget = budget.checked_sub(1 + b.instructions.len() + b.parameters.len())?;
        let mut push = |e: &Edge| {
            if i < h || e.target.0 != h {
                pending.push(e.target.0);
            }
        };
        match &b.terminator {
            Terminator::Jump(e) => push(e),
            Terminator::Branch { yes, no, .. } => {
                push(yes);
                push(no);
            }
            _ => {}
        }
    }
    (!paths.contains(&0)).then_some(h)
}

#[derive(Clone)]
enum Operand {
    Local(Symbol),
    Slot(usize),
    Literal(Expr),
}

struct Loop<'a> {
    function: &'a ValidatedFunction,
    bounds: Option<BoundsReuse<'a>>,
    word_offsets: bool,
    helpers: &'a BTreeMap<unsigned::Checked, Symbol>,
    header: usize,
    slots: Vec<Symbol>,
    exit: Option<(js_tooling::Label, usize)>,
    epilogue: Option<Epilogue>,
}

/// A functional loop starts with invariant arguments, but an LLBC loop can
/// update an argument on a back edge. Find the invariant prefix by following
/// slots through the same copies and identity casts as `lower_block`. The
/// cut graph and its path count have already been bounded by `header`.
fn invariant_prefix(function: &ValidatedFunction, header: usize) -> usize {
    let ir = function.ir();
    let mut first = ir.parameters.len();
    let mut pending = vec![(header, (0..first).map(Some).collect::<Vec<_>>())];
    while let Some((index, args)) = pending.pop() {
        let block = &ir.blocks[index];
        let mut slots: BTreeMap<_, _> = block
            .parameters
            .iter()
            .zip(args)
            .filter_map(|((id, _), slot)| slot.map(|i| (*id, i)))
            .collect();
        for instr in &block.instructions {
            if let Operation::Copy(v) | Operation::Cast { value: v, .. } = instr.operation
                && let Some(&slot) = slots.get(&v)
            {
                slots.insert(instr.result, slot);
            }
        }
        for edge in super::reloop::successors(&block.terminator) {
            let forwarded = edge.arguments.iter().map(|id| slots.get(id).copied());
            if edge.target.0 == header {
                first = forwarded
                    .take(first)
                    .enumerate()
                    .take_while(|(i, slot)| *slot == Some(*i))
                    .count();
            } else {
                pending.push((edge.target.0, forwarded.collect()));
            }
        }
    }
    first
}

struct Epilogue {
    label: js_tooling::Label,
    index: usize,
    inputs: BTreeMap<ValueId, Operand>,
}

/// A record computed on the only returning path belongs after the loop if
/// its inputs are carried slots. Trace each live parameter back through raw
/// forwarding edges. A join, an iteration-local computation or a second
/// return keeps the original in-loop emission.
fn record_exit(
    f: &ValidatedFunction,
    header: usize,
) -> Option<(usize, BTreeMap<ValueId, Operand>)> {
    if !matches!(f.ir().result, Type::Record(_)) {
        return None;
    }
    let blocks = &f.ir().blocks;
    let mut returns = blocks.iter().enumerate().filter_map(|(i, b)| {
        if let Terminator::Return(v) = b.terminator {
            Some((i, v))
        } else {
            None
        }
    });
    let (index, result) = returns.next()?;
    if returns.next().is_some() || index == header {
        return None;
    }
    // Packing existing slots is already a direct return. Keep its compact
    // control flow and certified bytes. Only move computed fields past
    // the loop when an arithmetic postcondition needs its own block.
    if !blocks[index]
        .instructions
        .iter()
        .any(|i| matches!(i.operation, Operation::Binary { .. }))
    {
        return None;
    }
    let mut reads = std::collections::BTreeSet::from([result]);
    for i in &blocks[index].instructions {
        match &i.operation {
            Operation::Literal(_) => {}
            Operation::Copy(v) => {
                reads.insert(*v);
            }
            Operation::Binary { left, right, .. } => {
                reads.extend([*left, *right]);
            }
            Operation::Record { fields, .. } => reads.extend(fields),
            _ => return None,
        }
    }
    let mut sources: Vec<_> = blocks[index]
        .parameters
        .iter()
        .filter(|(id, _)| reads.contains(id))
        .map(|(id, _)| (*id, *id))
        .collect();
    let mut at = index;
    while at != header {
        let mut predecessors = blocks
            .iter()
            .enumerate()
            .flat_map(|(i, b)| {
                super::reloop::successors(&b.terminator)
                    .into_iter()
                    .map(move |e| (i, e))
            })
            .filter(|(_, e)| e.target.0 == at);
        let (from, edge) = predecessors.next()?;
        if predecessors.next().is_some() {
            return None;
        }
        for (_, id) in &mut sources {
            let pos = blocks[at].parameters.iter().position(|p| p.0 == *id)?;
            *id = edge.arguments[pos];
        }
        at = from;
    }
    let mut inputs = BTreeMap::new();
    for (id, source) in sources {
        let slot = blocks[header]
            .parameters
            .iter()
            .position(|p| p.0 == source)?;
        inputs.insert(id, Operand::Slot(slot));
    }
    Some((index, inputs))
}

impl Loop<'_> {
    fn symbol<'a>(&'a self, value: &'a Operand) -> &'a Symbol {
        match value {
            Operand::Local(s) => s,
            Operand::Slot(i) => &self.slots[*i],
            Operand::Literal(_) => unreachable!("byte slices cannot be literals"),
        }
    }

    fn read(&self, value: &Operand) -> Expr {
        match value {
            Operand::Literal(e) => e.clone(),
            _ => Expr::local(self.symbol(value)),
        }
    }

    // A return computed within the iteration can depend on a checked add
    // or a different exit path. Write the result into a dead carried slot
    // before leaving the loop. No reads or calculations are moved.
    fn done(&self, body: &mut Vec<Stmt>, result: Expr) {
        if let Some((label, slot)) = &self.exit {
            body.push(Stmt::assign(&self.slots[*slot], result));
            body.push(Stmt::break_to(label));
        } else {
            body.push(Stmt::return_(result));
        }
    }

    // Snapshot old values needed to the right before the first write.
    // All observations, conversions and traps precede these local moves.
    fn back_edge(
        &self,
        m: &mut ModuleBuilder,
        args: Vec<Operand>,
    ) -> Result<Vec<Stmt>, BuildError> {
        let mut body = vec![];
        let mut saved = BTreeMap::new();
        for (dst, arg) in args.iter().enumerate() {
            if let Operand::Slot(src) = arg
                && *src < dst
                && !saved.contains_key(src)
            {
                let old = m.symbol("saved")?;
                body.push(Stmt::constant(&old, self.read(arg)));
                saved.insert(*src, old);
            }
        }
        for (dst, arg) in args.iter().enumerate() {
            let value = match arg {
                Operand::Slot(src) if *src == dst => continue,
                Operand::Slot(src) if *src < dst => Expr::local(&saved[src]),
                _ => self.read(arg),
            };
            body.push(Stmt::assign(&self.slots[dst], value));
        }
        body.push(Stmt::continue_());
        Ok(body)
    }

    fn block(
        &self,
        m: &mut ModuleBuilder,
        index: usize,
        args: Vec<Operand>,
    ) -> Result<Vec<Stmt>, BuildError> {
        let block = &self.function.ir().blocks[index];
        let vars: BTreeMap<ValueId, Operand> =
            block.parameters.iter().map(|p| p.0).zip(args).collect();
        self.lower_block(m, index, vars)
    }

    fn lower_block(
        &self,
        m: &mut ModuleBuilder,
        index: usize,
        mut vars: BTreeMap<ValueId, Operand>,
    ) -> Result<Vec<Stmt>, BuildError> {
        let block = &self.function.ir().blocks[index];
        let mut body = vec![];
        let mut predicate = None;
        for (pos, instr) in block.instructions.iter().enumerate() {
            let read = |id| self.read(&vars[&id]);
            let expr = match instr.operation {
                Operation::Copy(v) | Operation::Cast { value: v, .. } => {
                    vars.insert(instr.result, vars[&v].clone());
                    continue;
                }
                Operation::Literal(ref v) => {
                    let literal = match v {
                        Value::UInt { ty, value } => unsigned::literal(*ty, *value)?,
                        Value::Bool(b) => Expr::boolean(*b),
                        _ => unreachable!("planned literal"),
                    };
                    vars.insert(instr.result, Operand::Literal(literal));
                    continue;
                }
                Operation::Binary {
                    ty,
                    op,
                    left,
                    right,
                    ..
                } => Expr::call(
                    Expr::local(&self.helpers[&unsigned::Checked::kind(ty, op)]),
                    vec![read(left), read(right)],
                ),
                Operation::Compare {
                    op, left, right, ..
                } => Expr::binary(comparison(op), read(left), read(right)),
                Operation::Record { ref fields, .. } => {
                    Expr::record(fields.iter().copied().map(read).collect())
                }
                Operation::ByteSliceLength(slice) => {
                    Expr::byte_slice_length(self.symbol(&vars[&slice]))
                }
                Operation::ByteSliceGet { slice, index: at } => {
                    let view = self.symbol(&vars[&slice]);
                    if self.word_offsets
                        && !self
                            .bounds
                            .as_ref()
                            .is_some_and(|b| b.for_word_get(index, pos, slice, at))
                    {
                        let value = m.symbol("value")?;
                        super::byte_offsets::capture_read(m, &mut body, &value, view, read(at))?;
                        vars.insert(instr.result, Operand::Local(value));
                        continue;
                    }
                    let token = m.numeric_index("byteIndex")?;
                    body.push(
                        if self
                            .bounds
                            .as_ref()
                            .is_some_and(|b| b.for_get(index, pos, slice, at))
                        {
                            Stmt::compact_checked_index(&token, read(at), u32::MAX)
                        } else {
                            Stmt::checked_byte_index(&token, view, read(at))
                        },
                    );
                    Expr::indexed_read(view, &token)
                }
                _ => unreachable!("planned operation"),
            };
            // An adjacent, single-use terminator operand stays in exactly
            // the same evaluation position, including when it can throw.
            if pos + 1 == block.instructions.len() {
                match &block.terminator {
                    Terminator::Return(v) if *v == instr.result => {
                        self.done(&mut body, expr);
                        return Ok(body);
                    }
                    Terminator::Branch { condition, yes, no }
                        if *condition == instr.result
                            && !yes.arguments.contains(condition)
                            && !no.arguments.contains(condition) =>
                    {
                        predicate = Some(expr);
                        break;
                    }
                    _ => {}
                }
            }
            let value = m.symbol("value")?;
            body.push(Stmt::constant(&value, expr));
            vars.insert(instr.result, Operand::Local(value));
        }
        let mut edge = |e: &Edge| -> Result<Vec<Stmt>, BuildError> {
            if let Some(tail) = &self.epilogue
                && e.target.0 == tail.index
            {
                return Ok(vec![Stmt::break_to(&tail.label)]);
            }
            let args: Vec<_> = e.arguments.iter().map(|v| vars[v].clone()).collect();
            if e.target.0 != self.header {
                return self.block(m, e.target.0, args);
            }
            if index >= self.header {
                return self.back_edge(m, args);
            }
            let mut init = vec![];
            for (slot, arg) in self.slots.iter().zip(args) {
                init.push(Stmt::mutable(slot, self.read(&arg)));
            }
            let carried = (0..self.slots.len()).map(Operand::Slot).collect();
            let body = self.block(m, self.header, carried)?;
            if let Some(tail) = &self.epilogue {
                init.push(Stmt::labeled_loop(&tail.label, body));
                init.extend(self.lower_block(m, tail.index, tail.inputs.clone())?);
            } else if let Some((label, slot)) = &self.exit {
                init.push(Stmt::labeled_loop(label, body));
                init.push(Stmt::return_(Expr::local(&self.slots[*slot])));
            } else {
                init.push(Stmt::while_(Expr::boolean(true), body));
            }
            Ok(init)
        };
        match &block.terminator {
            Terminator::Return(v) => self.done(&mut body, self.read(&vars[v])),
            Terminator::Trap(_) => body.push(Stmt::rust_panic()),
            Terminator::Jump(e) => body.extend(edge(e)?),
            Terminator::Branch { condition, yes, no } => {
                // Every path returns, breaks, throws or continues. Place the longer
                // arm after the guard. All local bindings are globally fresh.
                let test = predicate.unwrap_or_else(|| self.read(&vars[condition]));
                let yes = edge(yes)?;
                let no = edge(no)?;
                if yes.len() <= no.len() {
                    body.push(Stmt::if_then(test, yes));
                    body.extend(no);
                } else {
                    body.push(Stmt::if_then(Expr::logical_not(test), no));
                    body.extend(yes);
                }
            }
            _ => unreachable!("planned terminator"),
        }
        Ok(body)
    }
}

pub(super) fn lower(
    m: &mut ModuleBuilder,
    function: &ValidatedFunction,
    header: usize,
    helpers: &BTreeMap<unsigned::Checked, Symbol>,
    entry: &Symbol,
    bounds: Option<BoundsReuse<'_>>,
    word_offsets: bool,
) -> Result<Stmt, BuildError> {
    let parameters = function
        .ir()
        .parameters
        .iter()
        .map(|_| m.symbol("argument"))
        .collect::<Result<Vec<_>, _>>()?;
    let slots = function.ir().blocks[header]
        .parameters
        .iter()
        .map(|_| m.symbol("carried"))
        .collect::<Result<_, _>>()?;
    // Use the first carried word on an exit. Its old value is dead after
    // the result expression, and the loop checker reads this slot back.
    let ir = function.ir();
    let exit = if word_offsets && ir.result == Type::UInt(core_ir::UInt::U32) {
        let first = invariant_prefix(function, header);
        if ir.blocks[header]
            .parameters
            .get(first)
            .is_some_and(|p| p.1 == ir.result)
        {
            Some((m.label("done")?, first))
        } else {
            None
        }
    } else {
        None
    };
    let plan = Loop {
        epilogue: match record_exit(function, header) {
            Some((index, inputs)) => Some(Epilogue {
                index,
                inputs,
                label: m.label("done")?,
            }),
            None => None,
        },
        exit,
        function,
        bounds,
        word_offsets,
        helpers,
        header,
        slots,
    };
    let body = plan.block(
        m,
        0,
        parameters.iter().cloned().map(Operand::Local).collect(),
    )?;
    Ok(Stmt::function(entry, parameters, body))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{Block, Function, Instruction, PointerWidth, UInt};

    #[test]
    fn forwarded_copies_are_invariant_but_a_swap_on_one_back_edge_is_not() {
        let word = Type::UInt(UInt::U32);
        let params = |a, b, c| {
            vec![
                (ValueId(a), Type::Bool),
                (ValueId(b), word),
                (ValueId(c), word),
            ]
        };
        let edge = |target, ids: [usize; 3]| Edge {
            target: BlockId(target),
            arguments: ids.map(ValueId).to_vec(),
        };
        // The second back edge passes through another block, renumbers
        // the parameters and copies a word before forwarding it.
        for (back, expected) in [([4, 7, 6], 3), ([4, 6, 7], 1)] {
            let f = Function {
                parameters: vec![Type::Bool, word, word],
                result: word,
                blocks: vec![
                    Block {
                        parameters: params(10, 11, 12),
                        instructions: vec![],
                        terminator: Terminator::Jump(edge(1, [10, 11, 12])),
                    },
                    Block {
                        parameters: params(0, 1, 2),
                        instructions: vec![],
                        terminator: Terminator::Branch {
                            condition: ValueId(0),
                            yes: edge(1, [0, 1, 2]),
                            no: edge(2, [0, 1, 2]),
                        },
                    },
                    Block {
                        parameters: params(4, 5, 6),
                        instructions: vec![Instruction {
                            result: ValueId(7),
                            operation: Operation::Copy(ValueId(5)),
                        }],
                        terminator: Terminator::Jump(edge(1, back)),
                    },
                ],
            }
            .validate(PointerWidth::Bits64)
            .unwrap();
            assert_eq!(invariant_prefix(&f, 1), expected);
        }
    }
}
