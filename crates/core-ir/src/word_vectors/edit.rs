//! A borrowed vector stays outside scalar SSA. Each borrow checks the
//! current length once and transfers its index on the success edge. A
//! later dereference acts on that slot, even after a scalar was copied.
use super::*;
use crate::{Arithmetic, Overflow};
use std::collections::BTreeMap;

/// Slots 0..arity are arguments. Each step then reserves one slot.
/// A borrow starts a new, exclusive cursor and produces no scalar.
/// Only Read produces an element copy. Store has no implicit read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Literal(Value),
    Borrow {
        index: usize,
        writable: bool,
    },
    Read,
    Store(usize),
    /// Early scalar return. Continuation keeps the same checked loan.
    ReturnIf {
        condition: usize,
        when: bool,
        value: usize,
    },
    Checked {
        ty: UInt,
        op: Arithmetic,
        left: usize,
        right: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    parameters: Vec<Element>,
    steps: Vec<Step>,
    result: Option<usize>,
    last_use: Vec<usize>,
}

impl Edit {
    /// Check slot provenance before constructing the typed kernel.
    /// Core validation independently checks every operand and host type.
    pub fn new(parameters: Vec<Element>, steps: Vec<Step>, result: Option<usize>) -> Option<Self> {
        let mut last_use = vec![0; parameters.len() + steps.len()];
        let mut borrowed = None;
        let mut mutable = false;
        for (i, step) in steps.iter().enumerate() {
            let mut use_slot = |slot: usize| {
                if slot >= parameters.len() {
                    let index = slot - parameters.len();
                    if index >= i
                        || matches!(
                            steps[index],
                            Step::Store(_) | Step::Borrow { .. } | Step::ReturnIf { .. }
                        )
                    {
                        return None;
                    }
                }
                last_use[slot] = i;
                Some(())
            };
            match step {
                Step::Literal(value)
                    if matches!(
                        value.ty(),
                        WORD | Type::UInt(UInt::U8) | Type::Bool | Type::I32 | Type::F64
                    ) => {}
                Step::Borrow { index, writable } => {
                    use_slot(*index)?;
                    borrowed = Some(*writable);
                    mutable |= writable;
                }
                Step::Read if borrowed.is_some() => {}
                Step::Store(slot) if borrowed == Some(true) => use_slot(*slot)?,
                Step::ReturnIf {
                    condition, value, ..
                } if borrowed.is_some() && result.is_some() => {
                    use_slot(*condition)?;
                    use_slot(*value)?;
                }
                Step::Checked {
                    ty: UInt::U8 | UInt::U32,
                    op: Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul,
                    left,
                    right,
                } => {
                    use_slot(*left)?;
                    use_slot(*right)?;
                }
                _ => return None,
            }
        }
        if let Some(slot) = result {
            if slot >= parameters.len()
                && matches!(
                    steps.get(slot - parameters.len())?,
                    Step::Store(_) | Step::Borrow { .. } | Step::ReturnIf { .. }
                )
            {
                return None;
            }
            last_use[slot] = steps.len();
        }
        mutable.then_some(Self {
            parameters,
            steps,
            result,
            last_use,
        })
    }

    pub fn parameters(&self) -> &[Element] {
        &self.parameters
    }

    pub fn returns_element(&self) -> bool {
        self.result.is_some()
    }

    pub(super) fn kernel(&self, element: Element) -> (Function, &'static [Effect]) {
        let count = self
            .steps
            .iter()
            .filter(|s| matches!(s, Step::Borrow { .. } | Step::ReturnIf { .. }))
            .count();
        let read = self.steps.contains(&Step::Read);
        let store = self.steps.iter().any(|s| matches!(s, Step::Store(_)));
        let effects: &'static [Effect] = match (read, store) {
            (true, true) => &[Effect::Length, Effect::Read, Effect::Store],
            (true, false) => &[Effect::Length, Effect::Read],
            (false, true) => &[Effect::Length, Effect::Store],
            (false, false) => &[Effect::Length],
        };
        let host = |id, arguments| Operation::HostCall {
            capability: HostCapabilityId(id),
            arguments,
        };
        let parameters: Vec<_> = self.parameters.iter().map(|ty| ty.ty()).collect();
        let mut blocks = vec![];
        let mut next = (0..).map(ValueId);
        let mut args: Vec<_> = next.by_ref().zip(parameters.iter().copied()).collect();
        let mut slots: BTreeMap<_, _> = args.iter().copied().enumerate().collect();
        let mut instructions = vec![];
        let mut current = None;
        let mut early = false;
        for (i, step) in self.steps.iter().enumerate() {
            let mut emit = |operation| {
                let result = next.next().unwrap();
                instructions.push(Instruction { result, operation });
                result
            };
            let (value, ty) = match step {
                Step::Borrow { .. } | Step::ReturnIf { .. } => {
                    let (condition, at, advance_on, exit) = match step {
                        Step::Borrow { index, .. } => {
                            let at = emit(Operation::Cast {
                                value: slots[index].0,
                                target: UInt::Usize,
                            });
                            let length = emit(host(0, vec![]));
                            let valid = emit(Operation::Compare {
                                ty: SIZE,
                                op: Comparison::Less,
                                left: at,
                                right: length,
                            });
                            (
                                valid,
                                at,
                                true,
                                Edge {
                                    target: BlockId(count + 1),
                                    arguments: vec![],
                                },
                            )
                        }
                        Step::ReturnIf {
                            condition,
                            when,
                            value,
                        } => {
                            early = true;
                            (
                                slots[condition].0,
                                current.unwrap(),
                                !when,
                                Edge {
                                    target: BlockId(count + 2),
                                    arguments: vec![slots[value].0],
                                },
                            )
                        }
                        _ => unreachable!(),
                    };
                    // Transfer exactly the live scalar copies, never an older loan.
                    slots.retain(|&slot, _| self.last_use[slot] > i);
                    let mut arguments = vec![at];
                    let checked = next.next().unwrap();
                    current = Some(checked);
                    let mut incoming = vec![(checked, SIZE)];
                    for pair in slots.values_mut() {
                        arguments.push(pair.0);
                        pair.0 = next.next().unwrap();
                        incoming.push(*pair);
                    }
                    let advance = Edge {
                        target: BlockId(blocks.len() + 1),
                        arguments,
                    };
                    let (yes, no) = if advance_on {
                        (advance, exit)
                    } else {
                        (exit, advance)
                    };
                    blocks.push(Block {
                        parameters: std::mem::replace(&mut args, incoming),
                        instructions: std::mem::take(&mut instructions),
                        terminator: Terminator::Branch { condition, yes, no },
                    });
                    continue;
                }
                Step::Literal(value) => (emit(Operation::Literal(value.clone())), value.ty()),
                Step::Read => (emit(host(1, vec![current.unwrap()])), element.ty()),
                Step::Store(value) => {
                    emit(host(
                        1 + usize::from(read),
                        vec![current.unwrap(), slots[value].0],
                    ));
                    continue;
                }
                Step::Checked {
                    ty,
                    op,
                    left,
                    right,
                } => (
                    emit(Operation::Binary {
                        ty: *ty,
                        op: *op,
                        overflow: Overflow::Checked,
                        left: slots[left].0,
                        right: slots[right].0,
                    }),
                    Type::UInt(*ty),
                ),
            };
            slots.insert(parameters.len() + i, (value, ty));
        }
        let (result, output) = if let Some(slot) = self.result {
            (element.ty(), slots[&slot].0)
        } else {
            let id = next.next().unwrap();
            instructions.push(Instruction {
                result: id,
                operation: Operation::Literal(Value::Unit),
            });
            (Type::Unit, id)
        };
        blocks.push(Block {
            parameters: args,
            instructions,
            terminator: Terminator::Return(output),
        });
        blocks.push(Block {
            parameters: vec![],
            instructions: vec![],
            terminator: Terminator::Trap(Trap::IndexOutOfBounds),
        });
        if early {
            let returned = next.next().unwrap();
            blocks.push(Block {
                parameters: vec![(returned, element.ty())],
                instructions: vec![],
                terminator: Terminator::Return(returned),
            });
        }
        (
            Function {
                parameters,
                result,
                blocks,
            },
            effects,
        )
    }
}
