//! Determine whether a private append may consume its input buffer.
//! Each reachable path has at most one live vector. Copies must be moves
//! of that value, including on each branch out of a loop. Inputs, calls,
//! aggregates, unknown operations and reads of old versions all fall back
//! to the ordinary persistent append.
use core_ir::{BlockId, Edge, Operation, Terminator, Type, UInt, ValidatedFunction, VectorElement};

pub(super) fn unique(function: &ValidatedFunction) -> bool {
    let ir = function.ir();
    if !matches!(
        ir.result,
        Type::Vector(VectorElement::UInt(UInt::U8 | UInt::U32))
    ) || ir.parameters.iter().any(|t| matches!(t, Type::Vector(_)))
    {
        return false;
    }
    let mut back_edge = false;
    for (i, block) in ir.blocks.iter().enumerate() {
        let is_vector = |v| matches!(function.value_type(BlockId(i), v), Some(Type::Vector(_)));
        let mut parameters = block
            .parameters
            .iter()
            .filter(|(_, ty)| matches!(ty, Type::Vector(_)));
        let mut current = parameters.next().map(|(v, _)| *v);
        if parameters.next().is_some() {
            return false;
        }
        for step in &block.instructions {
            match step.operation {
                Operation::VectorEmpty(VectorElement::UInt(UInt::U8 | UInt::U32))
                    if current.is_none() => {}
                Operation::Copy(value) if is_vector(value) => {
                    if current != Some(value) {
                        return false;
                    }
                }
                Operation::VectorAppend { vector, .. }
                | Operation::VectorAppendWithCapacityTrap { vector, .. } => {
                    if current != Some(vector) {
                        return false;
                    }
                }
                // None of these can consume or produce a vector in typed Core.
                Operation::Copy(_)
                | Operation::Literal(_)
                | Operation::ByteSliceLength(_)
                | Operation::ByteSliceGet { .. }
                | Operation::StrIsEmpty(_)
                | Operation::StrChar { .. }
                | Operation::Cast { .. }
                | Operation::Binary { .. }
                | Operation::Compare { .. }
                | Operation::Not(_) => continue,
                _ => return false,
            }
            current = Some(step.result);
        }
        let mut transfer = |edge: &Edge| {
            back_edge |= edge.target.0 <= i;
            // The destination admits at most one vector parameter.
            edge.arguments
                .iter()
                .all(|&v| !is_vector(v) || current == Some(v))
        };
        let valid = match &block.terminator {
            Terminator::Return(value) => current == Some(*value),
            Terminator::Jump(edge) => transfer(edge),
            Terminator::Branch { yes, no, .. } => transfer(yes) && transfer(no),
            Terminator::Trap(_) => true,
            _ => false,
        };
        if !valid {
            return false;
        }
    }
    back_edge
}
