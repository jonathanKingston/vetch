//! One opaque `BTreeMap<String, u32>` per root. The receiver is captured
//! outside SSA, so neither its identity nor a second alias enters the kernel.
//! Only membership, length and (for a mutable borrow) insertion are observable.
use crate::{
    Arithmetic, Block, Boundary, CompilationUnit, Export, Function, FunctionId, HostCapability,
    HostCapabilityId, Instruction, Operation, OptionPayload, Overflow, PointerWidth, Terminator,
    Type, UInt, Value, ValueId,
};

/// Branches duplicate their lexical suffix. Cap expansion before the
/// frontend materializes it and before a target traverses arbitrary raw Core.
pub const MAX_BLOCKS: usize = 127;
pub const CONTAINS: HostCapabilityId = HostCapabilityId(0);
pub const LENGTH: HostCapabilityId = HostCapabilityId(1);
pub const INSERT: HostCapabilityId = HostCapabilityId(2);
pub const WORD: Type = Type::UInt(UInt::U32);
pub const SIZE: Type = Type::UInt(UInt::Usize);
pub const OLD_VALUE: Type = Type::Option(OptionPayload::UInt(UInt::U32));

#[derive(Debug)]
pub struct Entry {
    core: CompilationUnit,
    /// `None` constructs a fresh, empty map after a closed unit return.
    receiver: Option<usize>,
}

impl Entry {
    pub fn core(&self) -> &CompilationUnit {
        &self.core
    }

    pub fn receiver(&self) -> Option<usize> {
        self.receiver
    }

    pub fn fresh(name: String, width: PointerWidth) -> Result<Self, String> {
        let function = Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(0)),
            }],
        };
        Self::checked(name, width, function, None, vec![])
    }

    pub fn borrowed(
        name: String,
        width: PointerWidth,
        function: Function,
        position: usize,
        mutable: bool,
    ) -> Result<Self, String> {
        const INVALID: &str = "unsupported text map kernel";
        if function.blocks.len() > MAX_BLOCKS
            || position > function.parameters.len()
            || !matches!(function.result, WORD | Type::Bool | OLD_VALUE | SIZE)
            || !function
                .parameters
                .iter()
                .all(|ty| matches!(*ty, WORD | Type::Str | Type::Bool))
        {
            return Err(INVALID.into());
        }
        // Structured lowering consumes each continuation once. Reject cycles,
        // shared successors and unreachable code before recursing in a target.
        let mut seen = std::collections::BTreeSet::from([0]);
        for (index, block) in function.blocks.iter().enumerate() {
            if !seen.contains(&index)
                || block.instructions.iter().any(|i| {
                    !matches!(
                        i.operation,
                        Operation::Literal(Value::UInt { ty: UInt::U32, .. } | Value::Bool(_))
                            | Operation::Copy(_)
                            | Operation::Not(_)
                            | Operation::HostCall { .. }
                            | Operation::Cast {
                                target: UInt::U32,
                                ..
                            }
                            | Operation::Binary {
                                ty: UInt::U32,
                                op: Arithmetic::Add,
                                overflow: Overflow::Checked,
                                ..
                            }
                    )
                })
            {
                return Err(INVALID.into());
            }
            match &block.terminator {
                Terminator::Return(_) => {}
                Terminator::Branch { yes, no, .. }
                    if seen.insert(yes.target.0) && seen.insert(no.target.0) => {}
                _ => return Err(INVALID.into()),
            }
        }
        let effect = |name: &str, parameters, result| HostCapability {
            name: name.into(),
            parameters,
            result,
        };
        let mut effects = vec![
            effect("text_map_contains", vec![Type::Str], Type::Bool),
            effect("text_map_length", vec![], SIZE),
        ];
        if mutable {
            effects.push(effect("text_map_insert", vec![Type::Str, WORD], OLD_VALUE));
        }
        Self::checked(name, width, function, Some(position), effects)
    }

    fn checked(
        name: String,
        width: PointerWidth,
        function: Function,
        receiver: Option<usize>,
        effects: Vec<HostCapability>,
    ) -> Result<Self, String> {
        let core = CompilationUnit::validate_with_hosts(
            vec![function],
            vec![Export {
                name,
                function: FunctionId(0),
            }],
            Boundary::CheckedRustText,
            width,
            vec![],
            vec![],
            effects,
        )
        .map_err(|e| format!("text map validation: {e}"))?;
        Ok(Self { core, receiver })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn insertion_requires_mutable_authority_and_a_real_text_key() {
        let kernel = Function {
            parameters: vec![Type::Str, WORD],
            result: OLD_VALUE,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), Type::Str), (ValueId(1), WORD)],
                instructions: vec![Instruction {
                    result: ValueId(2),
                    operation: Operation::HostCall {
                        capability: INSERT,
                        arguments: vec![ValueId(0), ValueId(1)],
                    },
                }],
                terminator: Terminator::Return(ValueId(2)),
            }],
        };
        let check = |function, mutable| {
            Entry::borrowed("insert".into(), PointerWidth::Bits32, function, 0, mutable)
        };
        assert!(check(kernel.clone(), true).is_ok());
        assert!(check(kernel.clone(), false).is_err());
        let mut bad = kernel;
        bad.parameters[0] = WORD;
        bad.blocks[0].parameters[0].1 = WORD;
        assert!(check(bad, true).is_err());
    }
}
