//! Check the Number representation independently of the frontend. A view
//! length, byte getter, record field or call result is *not* a trusted word.
//! Arguments of private calls are checked at every call site. Loop inputs
//! must be closed under every incoming edge, including all back edges.
use core_ir::{
    Arithmetic, BlockId, Edge, Operation, Overflow, Terminator, Type, UInt, ValidatedFunction,
    Value, ValueId,
};
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Loop slots can change on the back edge. Capture both bindings before
/// the observable length check and use the same bindings for the lookup.
pub(super) fn capture_read(
    m: &mut ModuleBuilder,
    body: &mut Vec<Stmt>,
    value: &Symbol,
    view: &Symbol,
    offset: Expr,
) -> Result<(), BuildError> {
    let receiver = m.symbol("view")?;
    let index = m.symbol("offset")?;
    body.push(Stmt::constant(&receiver, Expr::local(view)));
    body.push(Stmt::constant(&index, offset));
    body.push(Stmt::checked_array_read(value, &receiver, &index));
    Ok(())
}

pub(super) fn checked(f: &ValidatedFunction) -> bool {
    let blocks = &f.ir().blocks;
    // Validated Core assigns unique value IDs across the entire function.
    let mut sources: BTreeMap<ValueId, Vec<ValueId>> = BTreeMap::new();
    let mut needed = vec![];
    for &(v, ty) in &blocks[0].parameters {
        if !matches!(
            ty,
            Type::ByteSlice | Type::UInt(UInt::U32 | UInt::U8) | Type::Bool
        ) {
            return false;
        }
        if ty == Type::UInt(UInt::U32) {
            sources.insert(v, vec![]);
        }
    }
    for (i, block) in blocks.iter().enumerate() {
        let word = |v| f.value_type(BlockId(i), v) == Some(Type::UInt(UInt::U32));
        for inst in &block.instructions {
            let inputs = match &inst.operation {
                Operation::Literal(Value::UInt { ty: UInt::U32, .. }) => vec![],
                Operation::Copy(v) => vec![*v],
                Operation::Cast {
                    value,
                    target: UInt::Usize,
                } if word(*value) => vec![*value],
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add | Arithmetic::Sub,
                    overflow: Overflow::Checked,
                    left,
                    right,
                } => vec![*left, *right],
                Operation::Call { arguments, .. } => {
                    needed.extend(arguments.iter().copied().filter(|v| word(*v)));
                    continue;
                }
                Operation::ByteSliceGet { index, .. } => {
                    needed.push(*index);
                    continue;
                }
                _ => continue,
            };
            sources.insert(inst.result, inputs);
        }
        let mut add = |edge: &Edge| {
            let target = edge.target.0;
            for (&(v, _), arg) in blocks[target].parameters.iter().zip(&edge.arguments) {
                sources.entry(v).or_default().push(*arg);
            }
        };
        match &block.terminator {
            Terminator::Branch { yes, no, .. } => {
                add(yes);
                add(no);
            }
            Terminator::Jump(e) => add(e),
            Terminator::Trap(_) | Terminator::Return(_) => {}
            Terminator::MatchOptionalRecord { .. } | Terminator::MatchResult { .. } => {
                return false;
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(slot) = needed.pop() {
        if seen.insert(slot) {
            let Some(inputs) = sources.get(&slot) else {
                return false;
            };
            needed.extend_from_slice(inputs);
        }
    }
    true
}
