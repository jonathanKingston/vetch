//! A closed live vector boundary. The host is scoped to exactly one
//! guarded receiver per invocation. Neither the receiver nor a reference
//! to its contents can flow through ordinary scalar SSA values.
use crate::{
    Block, BlockId, Boundary, Comparison, CompilationUnit, Edge, Export, Function, FunctionId,
    HostCapability, HostCapabilityId, Instruction, Operation, PointerWidth, Terminator, Trap, Type,
    UInt, UnitError, Value, ValueId,
};
mod edit;
mod observation;
pub use edit::{Edit, Step};
pub use observation::Observation;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Read(u32),
    /// Two independent live observations. Identical indices still read twice.
    ReadPair {
        left: u32,
        right: u32,
        op: crate::Arithmetic,
    },
    IndexedPair(IndexedPair),
    Nested {
        outer: u32,
        inner: u32,
    },
    ReadArgument,
    Observe(Observation),
    /// Read the element and convert it to a u32, retaining the u32 index ABI.
    ReadWidenedArgument,
    /// Match Vec::pop, widening the element or returning the absent literal.
    PopOrWord(u32),
    ReadOffset(Offset),
    Remove(u32),
    ReturnOwned,
    PushOwned,
    PushBorrowed,
    PushSeries(PushSeries),
    /// Ordered, nonescaping scalar loans on a single borrowed receiver.
    Edit(Edit),
}

/// Scalar arguments are numbered from zero after the vector receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadIndex {
    Literal(u32),
    Argument(usize),
}

/// Both index expressions refer to this call's immutable arguments.
/// They never share the result of a host read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexedPair {
    arity: usize,
    indices: [ReadIndex; 2],
    op: crate::Arithmetic,
}

impl IndexedPair {
    pub fn new(arity: usize, indices: [ReadIndex; 2], op: crate::Arithmetic) -> Option<Self> {
        use crate::Arithmetic::{Add, Mul, Sub};
        if !(1..=2).contains(&arity)
            || !matches!(op, Add | Sub | Mul)
            || indices.iter().any(|index| match index {
                ReadIndex::Literal(i) => *i == u32::MAX,
                ReadIndex::Argument(i) => *i >= arity,
            })
            || !(0..arity).all(|i| indices.contains(&ReadIndex::Argument(i)))
        {
            return None;
        }
        Some(Self { arity, indices, op })
    }

    pub fn arity(&self) -> usize {
        self.arity
    }
}

/// A checked u32 calculation before widening, never a usize operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Offset {
    Add(u32),
    Sub(u32),
}

/// Immutable scalar slots. Keep every call, including repeated uses of
/// the same value. No mutable receiver can enter the slot map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PushSeries {
    arity: usize,
    order: std::sync::Arc<[usize]>,
    remove: Option<u32>,
}

impl PushSeries {
    pub fn new(arity: usize, order: Vec<usize>) -> Option<Self> {
        Self::checked(arity, order, None)
    }

    pub fn then_remove(arity: usize, order: Vec<usize>, index: u32) -> Option<Self> {
        if index == u32::MAX {
            return None;
        }
        Self::checked(arity, order, Some(index))
    }

    pub fn removal(&self) -> Option<u32> {
        self.remove
    }

    fn checked(arity: usize, order: Vec<usize>, remove: Option<u32>) -> Option<Self> {
        if arity == 0
            || (remove.is_none() && order.len() < 2)
            || arity > order.len()
            || order.iter().any(|&slot| slot >= arity)
        {
            return None;
        }
        let mut used = vec![false; arity];
        for &slot in &order {
            used[slot] = true;
        }
        used.iter().all(|&x| x).then(|| Self {
            arity,
            order: order.into(),
            remove,
        })
    }

    pub fn arity(&self) -> usize {
        self.arity
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Length,
    /// Capture the checked outer element and return its current length.
    SelectLength,
    Read,
    Store,
    Remove,
    /// The invocation takes ownership of the exact returned row. No
    /// record reference or primitive proxy is returned to scalar SSA.
    RemoveRow,
    Pop,
    Push,
}

/// Element authority is independent of the index type. A dynamic index
/// remains a u32 even when the receiver stores booleans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Element {
    U8,
    U32,
    Bool,
    I32,
    F64,
}

impl Element {
    fn ty(self) -> Type {
        match self {
            Self::U8 => Type::UInt(UInt::U8),
            Self::U32 => WORD,
            Self::Bool => Type::Bool,
            Self::I32 => Type::I32,
            Self::F64 => Type::F64,
        }
    }
}

const WORD: Type = Type::UInt(UInt::U32);
const SIZE: Type = Type::UInt(UInt::Usize);

impl Effect {
    fn contract(self, element: Element) -> HostCapability {
        let (name, parameters, result) = match self {
            Self::Length => ("word_vec_length", vec![], SIZE),
            Self::SelectLength => ("word_vec_select_length", vec![SIZE], SIZE),
            Self::Read => ("word_vec_element", vec![SIZE], element.ty()),
            Self::Store => ("word_vec_store", vec![SIZE, element.ty()], Type::Unit),
            Self::Remove => ("word_vec_remove", vec![SIZE], element.ty()),
            Self::RemoveRow => ("word_vec_remove_row", vec![SIZE], Type::Unit),
            Self::Pop => ("word_vec_pop", vec![], element.ty()),
            Self::Push => ("word_vec_push", vec![element.ty()], Type::Unit),
        };
        HostCapability {
            name: name.into(),
            parameters,
            result,
        }
    }
}

/// A live vector observation can return a field from a captured row,
/// or append a fresh row whose fields are arguments and typed constants.
/// The pure scalar kernel still owns bounds checks and host-call order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Init {
    Argument,
    Bool(bool),
    U32(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowOp {
    Field(usize),
    Append(Vec<Init>),
    Remove,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub fields: Vec<(String, Element)>,
    pub operation: RowOp,
}

impl Row {
    fn valid(&self, action: &Action, ty: Element) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        if self.fields.iter().any(|(name, kind)| {
            !matches!(kind, Element::U32 | Element::Bool)
                || name.is_empty()
                || name == "__proto__"
                || !seen.insert(name)
        }) {
            return false;
        }
        match (&self.operation, action) {
            // The element tag is the first field type, never the type of the
            // removed value. Only a nonempty checked row has such a tag.
            (RowOp::Remove, Action::Remove(i)) => {
                *i < u32::MAX && self.fields.first().is_some_and(|(_, t)| *t == ty)
            }
            (RowOp::Field(index), Action::Read(_)) => {
                self.fields.get(*index).is_some_and(|(_, t)| *t == ty)
            }
            (RowOp::Append(init), Action::PushBorrowed) => {
                init.len() == self.fields.len()
                    && init.iter().filter(|i| **i == Init::Argument).count() == 1
                    && init.iter().zip(&self.fields).all(|(i, (_, actual))| {
                        *actual
                            == match i {
                                Init::Argument => ty,
                                Init::Bool(_) => Element::Bool,
                                Init::U32(_) => Element::U32,
                            }
                    })
            }
            _ => false,
        }
    }
}

/// A typed, source-checked result when the optional vector is absent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Absent {
    Word(u32),
    Flag(bool),
}

impl From<u32> for Absent {
    fn from(n: u32) -> Self {
        Self::Word(n)
    }
}

#[derive(Debug)]
enum Projection {
    Field(String),
    Optional { absent: Absent },
}

/// Keep the public return convention, private kernel and allowed host
/// operations inseparable. Direct transfers and owned pushes return the
/// captured receiver after a successful unit result, without another read.
#[derive(Debug)]
pub struct Entry {
    action: Action,
    element: Element,
    core: CompilationUnit,
    row: Option<Row>,
    projection: Option<Projection>,
    effects: &'static [Effect],
}

impl Entry {
    pub fn new(name: String, action: Action, profile: PointerWidth) -> Result<Self, UnitError> {
        Self::typed(name, action, Element::U32, profile)
    }

    pub fn typed(
        name: String,
        action: Action,
        element: Element,
        profile: PointerWidth,
    ) -> Result<Self, UnitError> {
        Self::build(name, action, element, profile, None)
    }

    fn build(
        name: String,
        action: Action,
        element: Element,
        profile: PointerWidth,
        row: Option<Row>,
    ) -> Result<Self, UnitError> {
        let remove_row = row.as_ref().is_some_and(|r| r.operation == RowOp::Remove);
        let v = ValueId;
        let call = |result, id, arguments| Instruction {
            result: v(result),
            operation: Operation::HostCall {
                capability: HostCapabilityId(id),
                arguments,
            },
        };
        // Values 0..=4 belong to the bounds check and its success edge.
        // Any prefix uses IDs starting at 5. Length and then read/remove
        // occupy consecutive capabilities after any prefix capability.
        let indexed =
            |parameters, inputs, mut instructions: Vec<Instruction>, index, length: usize| {
                instructions.extend([
                    Instruction {
                        result: v(0),
                        operation: index,
                    },
                    call(1, length, vec![]),
                    Instruction {
                        result: v(2),
                        operation: Operation::Compare {
                            ty: SIZE,
                            op: Comparison::Less,
                            left: v(0),
                            right: v(1),
                        },
                    },
                ]);
                Function {
                    parameters,
                    result: if remove_row { Type::Unit } else { element.ty() },
                    blocks: vec![
                        Block {
                            parameters: inputs,
                            instructions,
                            terminator: Terminator::Branch {
                                condition: v(2),
                                yes: Edge {
                                    target: BlockId(1),
                                    arguments: vec![v(0)],
                                },
                                no: Edge {
                                    target: BlockId(2),
                                    arguments: vec![],
                                },
                            },
                        },
                        Block {
                            parameters: vec![(v(3), SIZE)],
                            instructions: vec![call(4, length + 1, vec![v(3)])],
                            terminator: Terminator::Return(v(4)),
                        },
                        Block {
                            parameters: vec![],
                            instructions: vec![],
                            terminator: Terminator::Trap(Trap::IndexOutOfBounds),
                        },
                    ],
                }
            };
        let paired = |arity: usize, [left, right]: [ReadIndex; 2], op| {
            // IDs 0..11 form the fixed pair graph. The entry parameters
            // are 12 and 13, and 14 carries the right operand if needed.
            let entry = |slot| v(12 + slot);
            let mut first_edge = vec![v(0)];
            let mut right_params = vec![(v(3), SIZE)];
            if let ReadIndex::Argument(slot) = right {
                first_edge.push(entry(slot));
                right_params.push((v(14), WORD));
            }
            // Keep the first scalar (not a borrow) across the second
            // check. The second length can differ even for one receiver.
            let inspect = |i: usize, at: ReadIndex| {
                [
                    Instruction {
                        result: v(i),
                        operation: match at {
                            ReadIndex::Literal(n) => Operation::Literal(Value::UInt {
                                ty: UInt::Usize,
                                value: n.into(),
                            }),
                            ReadIndex::Argument(slot) => Operation::Cast {
                                value: if i == 0 { entry(slot) } else { v(14) },
                                target: UInt::Usize,
                            },
                        },
                    },
                    call(i + 1, 0, vec![]),
                    Instruction {
                        result: v(i + 2),
                        operation: Operation::Compare {
                            ty: SIZE,
                            op: Comparison::Less,
                            left: v(i),
                            right: v(i + 1),
                        },
                    },
                ]
            };
            let branch = |condition, target, arguments| Terminator::Branch {
                condition: v(condition),
                yes: Edge {
                    target: BlockId(target),
                    arguments,
                },
                no: Edge {
                    target: BlockId(3),
                    arguments: vec![],
                },
            };
            let mut second = vec![call(4, 1, vec![v(3)])];
            second.extend(inspect(5, right));
            (
                Function {
                    parameters: vec![WORD; arity],
                    result: element.ty(),
                    blocks: vec![
                        Block {
                            parameters: (0..arity).map(|i| (entry(i), WORD)).collect(),
                            instructions: inspect(0, left).into(),
                            terminator: branch(2, 1, first_edge),
                        },
                        Block {
                            parameters: right_params,
                            instructions: second,
                            terminator: branch(7, 2, vec![v(4), v(5)]),
                        },
                        Block {
                            parameters: vec![(v(8), element.ty()), (v(9), SIZE)],
                            instructions: vec![
                                call(10, 1, vec![v(9)]),
                                Instruction {
                                    result: v(11),
                                    operation: match element {
                                        Element::I32 => {
                                            Operation::Numeric(crate::Numeric::CheckedI32 {
                                                op,
                                                left: v(8),
                                                right: v(10),
                                            })
                                        }
                                        Element::F64 => {
                                            Operation::Numeric(crate::Numeric::Float64 {
                                                op,
                                                left: v(8),
                                                right: v(10),
                                            })
                                        }
                                        // The unsigned operation rejects Boolean operands
                                        // in Core validation, including hand-built entries.
                                        Element::U8 | Element::U32 | Element::Bool => {
                                            Operation::Binary {
                                                ty: if element == Element::U8 {
                                                    UInt::U8
                                                } else {
                                                    UInt::U32
                                                },
                                                op,
                                                overflow: crate::Overflow::Checked,
                                                left: v(8),
                                                right: v(10),
                                            }
                                        }
                                    },
                                },
                            ],
                            terminator: Terminator::Return(v(11)),
                        },
                        Block {
                            parameters: vec![],
                            instructions: vec![],
                            terminator: Terminator::Trap(Trap::IndexOutOfBounds),
                        },
                    ],
                },
                &[Effect::Length, Effect::Read] as &'static [Effect],
            )
        };
        let (function, effects): (Function, &'static [Effect]) = match action {
            Action::Edit(ref edit) => edit.kernel(element),
            Action::Observe(observation) => observation.kernel(),
            Action::ReturnOwned => (
                Function {
                    parameters: vec![],
                    result: Type::Unit,
                    blocks: vec![Block {
                        parameters: vec![],
                        instructions: vec![Instruction {
                            result: v(0),
                            operation: Operation::Literal(Value::Unit),
                        }],
                        terminator: Terminator::Return(v(0)),
                    }],
                },
                &[],
            ),
            Action::ReadPair { left, right, op } => {
                paired(0, [ReadIndex::Literal(left), ReadIndex::Literal(right)], op)
            }
            Action::IndexedPair(pair) => paired(pair.arity, pair.indices, pair.op),
            Action::Nested { outer, inner } => {
                let literal = |i: u32| {
                    Operation::Literal(Value::UInt {
                        ty: UInt::Usize,
                        value: i.into(),
                    })
                };
                // The successful edge transfers the exact index just checked.
                // Only SelectLength can establish the captured inner receiver.
                let guard = |start: usize, index, length, next| Block {
                    parameters: if start == 0 {
                        vec![]
                    } else {
                        vec![(v(start - 1), SIZE)]
                    },
                    instructions: vec![
                        Instruction {
                            result: v(start),
                            operation: literal(index),
                        },
                        length,
                        Instruction {
                            result: v(start + 2),
                            operation: Operation::Compare {
                                ty: SIZE,
                                op: Comparison::Less,
                                left: v(start),
                                right: v(start + 1),
                            },
                        },
                    ],
                    terminator: Terminator::Branch {
                        condition: v(start + 2),
                        yes: Edge {
                            target: BlockId(next),
                            arguments: vec![v(start)],
                        },
                        no: Edge {
                            target: BlockId(3),
                            arguments: vec![],
                        },
                    },
                };
                (
                    Function {
                        parameters: vec![],
                        result: element.ty(),
                        blocks: vec![
                            guard(0, outer, call(1, 0, vec![]), 1),
                            guard(4, inner, call(5, 1, vec![v(3)]), 2),
                            Block {
                                parameters: vec![(v(7), SIZE)],
                                instructions: vec![call(8, 2, vec![v(7)])],
                                terminator: Terminator::Return(v(8)),
                            },
                            Block {
                                parameters: vec![],
                                instructions: vec![],
                                terminator: Terminator::Trap(Trap::IndexOutOfBounds),
                            },
                        ],
                    },
                    &[Effect::Length, Effect::SelectLength, Effect::Read],
                )
            }
            Action::PopOrWord(default) => (
                Function {
                    parameters: vec![],
                    result: WORD,
                    blocks: vec![
                        Block {
                            parameters: vec![],
                            instructions: vec![
                                call(0, 0, vec![]),
                                Instruction {
                                    result: v(1),
                                    operation: Operation::Literal(Value::UInt {
                                        ty: UInt::Usize,
                                        value: 0,
                                    }),
                                },
                                Instruction {
                                    result: v(2),
                                    operation: Operation::Compare {
                                        ty: SIZE,
                                        op: Comparison::Equal,
                                        left: v(0),
                                        right: v(1),
                                    },
                                },
                            ],
                            terminator: Terminator::Branch {
                                condition: v(2),
                                yes: Edge {
                                    target: BlockId(1),
                                    arguments: vec![],
                                },
                                no: Edge {
                                    target: BlockId(2),
                                    arguments: vec![],
                                },
                            },
                        },
                        Block {
                            parameters: vec![],
                            instructions: vec![Instruction {
                                result: v(3),
                                operation: Operation::Literal(Value::UInt {
                                    ty: UInt::U32,
                                    value: default.into(),
                                }),
                            }],
                            terminator: Terminator::Return(v(3)),
                        },
                        Block {
                            parameters: vec![],
                            instructions: vec![
                                call(4, 1, vec![]),
                                Instruction {
                                    result: v(5),
                                    operation: Operation::Cast {
                                        value: v(4),
                                        target: UInt::U32,
                                    },
                                },
                            ],
                            terminator: Terminator::Return(v(5)),
                        },
                    ],
                },
                &[Effect::Length, Effect::Pop],
            ),
            Action::Read(_)
            | Action::ReadArgument
            | Action::ReadWidenedArgument
            | Action::ReadOffset(_)
            | Action::Remove(_) => {
                let mut instructions = Vec::new();
                let (parameters, inputs, index) =
                    if let Action::Read(index) | Action::Remove(index) = action {
                        (
                            vec![],
                            vec![],
                            Operation::Literal(Value::UInt {
                                ty: UInt::Usize,
                                value: index.into(),
                            }),
                        )
                    } else {
                        // Any overflow traps before the live length call. The
                        // successful edge always carries the widened value.
                        let value = if let Action::ReadOffset(offset) = action {
                            let (op, k) = match offset {
                                Offset::Add(k) => (crate::Arithmetic::Add, k),
                                Offset::Sub(k) => (crate::Arithmetic::Sub, k),
                            };
                            instructions.push(Instruction {
                                result: v(6),
                                operation: Operation::Literal(Value::UInt {
                                    ty: UInt::U32,
                                    value: k.into(),
                                }),
                            });
                            instructions.push(Instruction {
                                result: v(7),
                                operation: Operation::Binary {
                                    ty: UInt::U32,
                                    op,
                                    overflow: crate::Overflow::Checked,
                                    left: v(5),
                                    right: v(6),
                                },
                            });
                            v(7)
                        } else {
                            v(5)
                        };
                        (
                            vec![WORD],
                            vec![(v(5), WORD)],
                            Operation::Cast {
                                value,
                                target: UInt::Usize,
                            },
                        )
                    };
                let mut function = indexed(parameters, inputs, instructions, index, 0);
                if matches!(action, Action::ReadWidenedArgument) {
                    let success = &mut function.blocks[1];
                    success.instructions.push(Instruction {
                        result: v(6),
                        operation: Operation::Cast {
                            value: v(4),
                            target: UInt::U32,
                        },
                    });
                    success.terminator = Terminator::Return(v(6));
                    function.result = WORD;
                }
                (
                    function,
                    if remove_row {
                        &[Effect::Length, Effect::RemoveRow]
                    } else if matches!(action, Action::Remove(_)) {
                        &[Effect::Length, Effect::Remove]
                    } else {
                        &[Effect::Length, Effect::Read]
                    },
                )
            }
            Action::PushSeries(ref series) => {
                // Each instruction performs a distinct host method lookup.
                // The next instruction runs only on a successful return.
                let base = if series.remove.is_some() { 5 } else { 0 };
                let parameters = vec![element.ty(); series.arity];
                let inputs = parameters
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| (v(base + i), ty))
                    .collect();
                let instructions = series
                    .order
                    .iter()
                    .enumerate()
                    .map(|(i, &source)| call(base + series.arity + i, 0, vec![v(base + source)]))
                    .collect();
                if let Some(index) = series.remove {
                    let index = Operation::Literal(Value::UInt {
                        ty: UInt::Usize,
                        value: index.into(),
                    });
                    (
                        indexed(parameters, inputs, instructions, index, 1),
                        &[Effect::Push, Effect::Length, Effect::Remove],
                    )
                } else {
                    (
                        Function {
                            parameters,
                            result: Type::Unit,
                            blocks: vec![Block {
                                parameters: inputs,
                                instructions,
                                terminator: Terminator::Return(v(series.arity
                                    + series.order.len()
                                    - 1)),
                            }],
                        },
                        &[Effect::Push],
                    )
                }
            }
            Action::PushOwned | Action::PushBorrowed => (
                Function {
                    parameters: vec![element.ty()],
                    result: Type::Unit,
                    blocks: vec![Block {
                        parameters: vec![(v(0), element.ty())],
                        instructions: vec![call(1, 0, vec![v(0)])],
                        terminator: Terminator::Return(v(1)),
                    }],
                },
                &[Effect::Push],
            ),
        };
        let core = CompilationUnit::validate_with_hosts(
            vec![function],
            vec![Export {
                name,
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![],
            vec![],
            effects.iter().map(|e| e.contract(element)).collect(),
        )?;
        Ok(Self {
            action,
            element,
            core,
            row,
            projection: None,
            effects,
        })
    }

    /// Validate through the record, then bind a fresh observation of the
    /// declared vector for the length and indexed read. No field writes.
    pub fn with_vector_field(mut self, field: String) -> Result<Self, String> {
        if !matches!(self.action, Action::Read(i) if i < u32::MAX)
            || !matches!(self.element, Element::U32 | Element::Bool)
            || self.projection.is_some()
            || self.row.is_some()
            || field.is_empty()
            || field == "__proto__"
        {
            return Err("expected one borrowed vector field read".into());
        }
        self.projection = Some(Projection::Field(field));
        Ok(self)
    }
    pub fn vector_field(&self) -> Option<&str> {
        match &self.projection {
            Some(Projection::Field(field)) => Some(field),
            _ => None,
        }
    }

    /// Null returns a source-checked literal without invoking the vector
    /// kernel. A present wrapper binds exactly one fresh payload read.
    pub fn with_optional_vector(mut self, absent: impl Into<Absent>) -> Result<Self, String> {
        let absent = absent.into();
        if !matches!(
            (self.element, absent),
            (Element::Bool, Absent::Flag(_)) | (Element::U32, Absent::Word(_))
        ) || self.projection.is_some()
            || self.row.is_some()
            || !matches!(self.action, Action::Read(i) if i < u32::MAX)
        {
            return Err("expected checked optional word vector read".into());
        }
        self.projection = Some(Projection::Optional { absent });
        Ok(self)
    }

    pub fn absent_value(&self) -> Option<Absent> {
        match self.projection {
            Some(Projection::Optional { absent }) => Some(absent),
            _ => None,
        }
    }

    pub fn with_row(mut self, row: Row) -> Result<Self, String> {
        if self.projection.is_some() || self.row.is_some() || !row.valid(&self.action, self.element)
        {
            return Err("vector row disagrees with scalar observation".into());
        }
        if row.operation == RowOp::Remove {
            // Revalidate the unit with a unit-valued effect. Changing just
            // the boundary would leave a scalar-returning kernel behind.
            return Self::build(
                self.core.exports()[0].name.clone(),
                self.action,
                self.element,
                self.core.profile(),
                Some(row),
            )
            .map_err(|e| e.to_string());
        }
        self.row = Some(row);
        Ok(self)
    }
    pub fn row(&self) -> Option<&Row> {
        self.row.as_ref()
    }

    pub fn element(&self) -> Element {
        self.element
    }

    pub fn action(&self) -> Action {
        self.action.clone()
    }
    pub fn core(&self) -> &CompilationUnit {
        &self.core
    }
    pub fn effects(&self) -> &[Effect] {
        self.effects
    }
}
