//! Typed Core IR, structural validator and exact reference interpreter.
//! Closed units add typed calls, nominal values and explicit ordered record storage.
#![doc = include_str!("../README.md")]

pub mod collection_edits;
mod numeric;
pub mod procedures;
pub mod record_options;
pub mod text_maps;
pub mod word_vectors;
pub use numeric::Numeric;
pub mod result_inputs;
pub mod result_packing;
mod result_value;
pub use result_value::{ResultArm, ResultPayload, ResultType};

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PointerWidth {
    Bits32,
    Bits64,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UInt {
    U8,
    U32,
    U64,
    Usize,
}
impl UInt {
    /// Fixed u64 is always BigInt in the JS backend, whereas a 64-bit
    /// usize has a mixed representation. Do not alias those two types.
    pub fn accepts_cast(self, target: Self) -> bool {
        match (self, target) {
            (Self::U64, other) | (other, Self::U64) => matches!(other, Self::U8 | Self::U32),
            _ => true,
        }
    }

    fn bits(self, profile: PointerWidth) -> u32 {
        match self {
            Self::U8 => 8,
            Self::U32 => 32,
            Self::U64 => 64,
            Self::Usize => match profile {
                PointerWidth::Bits32 => 32,
                PointerWidth::Bits64 => 64,
            },
        }
    }
    fn modulus(self, profile: PointerWidth) -> u128 {
        1u128 << self.bits(profile)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VectorElement {
    I32,
    F64,
    Bool,
    UInt(UInt),
    String,
    Record(RecordId),
}
impl VectorElement {
    pub fn ty(self) -> Type {
        match self {
            Self::I32 => Type::I32,
            Self::F64 => Type::F64,
            Self::Bool => Type::Bool,
            Self::UInt(width) => Type::UInt(width),
            Self::String => Type::String,
            Self::Record(id) => Type::Record(id),
        }
    }
}

/// Payload of a general `Option<T>`. Only owned text may be nested once.
/// Nominal record and enum identities are checked against the unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionPayload {
    /// An inner `Option<String>`, distinct from the outer absence.
    OptionalString,
    Unit,
    I32,
    F64,
    Bool,
    UInt(UInt),
    Str,
    String,
    Enum(EnumId),
    Record(RecordId),
}
impl OptionPayload {
    pub fn ty(self) -> Type {
        match self {
            Self::OptionalString => Type::Option(Self::String),
            Self::I32 => Type::I32,
            Self::F64 => Type::F64,
            Self::Unit => Type::Unit,
            Self::Bool => Type::Bool,
            Self::UInt(width) => Type::UInt(width),
            Self::Str => Type::Str,
            Self::String => Type::String,
            Self::Enum(id) => Type::Enum(id),
            Self::Record(id) => Type::Record(id),
        }
    }
    /// The payload descriptor for a value type, if `Option<ty>` is admitted.
    pub fn of(ty: Type) -> Option<Self> {
        Some(match ty {
            Type::Option(Self::String) => Self::OptionalString,
            Type::I32 => Self::I32,
            Type::F64 => Self::F64,
            Type::Unit => Self::Unit,
            Type::Bool => Self::Bool,
            Type::UInt(width) => Self::UInt(width),
            Type::Str => Self::Str,
            Type::String => Self::String,
            Type::Enum(id) => Self::Enum(id),
            Type::Record(id) => Self::Record(id),
            _ => return None,
        })
    }
}

/// Maximum length of an owned vector produced by shared append.
pub const VECTOR_APPEND_MAX_LENGTH: u32 = u32::MAX;

/// Inclusive Unicode White_Space ranges used by Rust's `char::is_whitespace`.
/// All admitted whitespace scalars fit in one UTF-16 code unit. The JS target
/// uses these ranges and tests the complete alphabet against native Rust.
pub const RUST_WHITE_SPACE_RANGES: [(char, char); 10] = [
    ('\u{0009}', '\u{000D}'),
    ('\u{0020}', '\u{0020}'),
    ('\u{0085}', '\u{0085}'),
    ('\u{00A0}', '\u{00A0}'),
    ('\u{1680}', '\u{1680}'),
    ('\u{2000}', '\u{200A}'),
    ('\u{2028}', '\u{2029}'),
    ('\u{202F}', '\u{202F}'),
    ('\u{205F}', '\u{205F}'),
    ('\u{3000}', '\u{3000}'),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Type {
    Array {
        element: UInt,
        length: u64,
    },
    /// Read-only borrowed bytes; public inputs retain the existing u32 length cap.
    ByteSlice,
    /// Immutable UTF-8 text, currently used only by private string lowering.
    Str,
    /// Owned UTF-8 contents. Capacity, pointer identity, and in-place string mutation are outside this model.
    String,
    /// Homogeneous owned value. Element aliases and mutation are outside this model.
    Vector(VectorElement),
    /// Private optional value with a nominal immutable record payload.
    OptionalRecord(RecordId),
    /// General `Option<T>`: the default emitter's `null | { value: T }`.
    Option(OptionPayload),
    /// Private tagged value with an owned payload on each branch.
    Result(ResultType),
    /// An opaque borrowed record identity owned by a checked host.
    WireRecord(RecordId),
    /// An opaque host array containing records of the given nominal element type.
    WireVector(RecordId),
    /// Normal absence or a checked host's opaque borrowed record identity.
    OptionalWireRecord(RecordId),
    Enum(EnumId),
    External(ExternalType),
    RecordRef {
        record: RecordId,
        access: RecordAccess,
    },
    Record(RecordId),
    Unit,
    UInt(UInt),
    I32,
    F64,
    Bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Array(ArrayValue),
    ByteSlice(Arc<[u8]>),
    Str(Arc<str>),
    String(Arc<str>),
    Vector {
        element: VectorElement,
        elements: Arc<[Value]>,
    },
    OptionalRecord {
        record: RecordId,
        payload: Option<RecordValue>,
    },
    Option {
        payload: OptionPayload,
        value: Option<Arc<Value>>,
    },
    Result {
        layout: ResultType,
        arm: ResultArm,
        payload: Arc<Value>,
    },
    WireRecord {
        record: RecordId,
        token: u64,
    },
    WireVector {
        element: RecordId,
        token: u64,
    },
    OptionalWireRecord {
        record: RecordId,
        token: Option<u64>,
    },
    Enum {
        layout: EnumId,
        discriminant: u32,
    },
    RecordRef(RecordHandle),
    External(ExternalHandle),
    Record(RecordValue),
    Unit,
    UInt {
        ty: UInt,
        value: u64,
    },
    I32(i32),
    /// IEEE 754 binary64 bits. Structural equality distinguishes signed zero
    /// and NaN encodings. Rust comparisons decode the operands first.
    F64(u64),
    Bool(bool),
}
impl Value {
    /// Raw aggregate constructor; function argument admission validates every
    /// element and its profile-specific range before reference execution.
    pub fn array(element: UInt, elements: Vec<Value>) -> Self {
        Self::Array(ArrayValue::new(element, elements))
    }
    pub fn bytes(bytes: Vec<u8>) -> Self {
        Self::ByteSlice(bytes.into())
    }
    pub fn vector(element: VectorElement, elements: Vec<Value>) -> Self {
        Self::Vector {
            element,
            elements: elements.into(),
        }
    }
    pub fn record(record: RecordId, fields: Vec<Value>) -> Self {
        Self::Record(RecordValue::new(record, fields))
    }
    pub fn ty(&self) -> Type {
        match self {
            Self::Array(value) => Type::Array {
                element: value.element_type(),
                length: value.length(),
            },
            Self::ByteSlice(_) => Type::ByteSlice,
            Self::Str(_) => Type::Str,
            Self::String(_) => Type::String,
            Self::Vector { element, .. } => Type::Vector(*element),
            Self::OptionalRecord { record, .. } => Type::OptionalRecord(*record),
            Self::Option { payload, .. } => Type::Option(*payload),
            Self::Result { layout, .. } => Type::Result(*layout),
            Self::WireRecord { record, .. } => Type::WireRecord(*record),
            Self::WireVector { element, .. } => Type::WireVector(*element),
            Self::OptionalWireRecord { record, .. } => Type::OptionalWireRecord(*record),
            Self::Enum { layout, .. } => Type::Enum(*layout),
            Self::UInt { ty, .. } => Type::UInt(*ty),
            Self::I32(_) => Type::I32,
            Self::F64(_) => Type::F64,
            Self::Bool(_) => Type::Bool,
            Self::Unit => Type::Unit,
            Self::Record(value) => Type::Record(value.record_id()),
            Self::External(handle) => Type::External(handle.kind()),
            Self::RecordRef(handle) => Type::RecordRef {
                record: handle.record_id(),
                access: handle.access(),
            },
        }
    }
    fn in_range(&self, profile: PointerWidth) -> bool {
        match self {
            Self::UInt { ty, value } => u128::from(*value) < ty.modulus(profile),
            Self::I32(_) | Self::F64(_) | Self::Str(_) | Self::Bool(_) | Self::Unit => true,
            Self::Option { value: None, .. } => true,
            Self::Option {
                payload,
                value: Some(value),
            } => value.ty() == payload.ty() && value.in_range(profile),
            // Owned and aggregate values require typed construction operations.
            Self::Array(_)
            | Self::ByteSlice(_)
            | Self::String(_)
            | Self::Vector { .. }
            | Self::OptionalRecord { .. }
            | Self::Result { .. }
            | Self::OptionalWireRecord { .. }
            | Self::WireRecord { .. }
            | Self::WireVector { .. }
            | Self::Enum { .. }
            | Self::External(_)
            | Self::RecordRef(_)
            | Self::Record(_) => false,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ValueId(pub usize);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockId(pub usize);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Overflow {
    Checked,
    Wrapping,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TextSearch {
    Contains,
    StartsWith,
    EndsWith,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Trap {
    IndexOutOfBounds,
    InvalidCharacter,
    Overflow,
    VectorCapacity,
    Underflow,
    DivisionByZero,
    Explicit,
}

/// Bitwise operations on two u32 values. Rust checked shifts trap at 32;
/// the count is never masked to fit the machine instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordOp {
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

/// A checked fixed-width shift. Counts retain all 64 bits until validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ShiftDirection {
    Left,
    Right,
}

/// A decoded plain `format!` template. Each argument refers to an already
/// evaluated primitive with an unambiguous standard Display implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DisplayPart {
    Text(String),
    Argument(ValueId),
}

/// Projections of one Unicode scalar step. Empty input has empty text
/// pieces and a zero CodePoint. Only enforces a single scalar at the ABI.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CharPart {
    CodePoint,
    Only,
    First,
    Rest,
}

#[derive(Debug, Clone)]
pub enum Operation {
    /// Rust u32::checked_* returns a private Option, unlike overflow-checking
    /// binary operators which trap on the same invalid inputs.
    CheckedU32 {
        op: Arithmetic,
        left: ValueId,
        right: ValueId,
    },
    Numeric(Numeric),
    Xor64 {
        left: ValueId,
        right: ValueId,
    },
    Shift64 {
        direction: ShiftDirection,
        left: ValueId,
        right: ValueId,
    },
    Word32 {
        op: WordOp,
        left: ValueId,
        right: ValueId,
    },
    EnumConstruct {
        layout: EnumId,
        discriminant: u32,
    },
    EnumDiscriminant(ValueId),
    VectorEmpty(VectorElement),
    /// A fresh vector of captured unsigned values, in source order.
    VectorLiteral {
        element: UInt,
        values: Vec<ValueId>,
    },
    /// A dense, immutable snapshot of UTF-8 string contents.
    TextVectorLiteral(Vec<Arc<str>>),
    /// Repeat an already evaluated primitive. The count is an unsigned word
    /// before Rust widens it to usize, so it fits both target profiles.
    VectorRepeat {
        element: UInt,
        value: ValueId,
        count: ValueId,
    },
    /// Number of elements of an already validated owned vector.
    VectorLength(ValueId),
    /// Bounds-checked value read of an owned immutable vector.
    VectorIndex {
        vector: ValueId,
        index: ValueId,
    },
    /// Observe the current length of a captured host array.
    WireVectorLength(ValueId),
    /// Check the current length against the full-width index, then read the element.
    WireVectorIndex {
        vector: ValueId,
        index: ValueId,
    },
    /// Allocate an ordered vector value with one element appended. The old
    /// vector stays unchanged. Owned append results are capped at the maximum
    /// length representable by a dense array in the shared JS backend.
    VectorAppend {
        vector: ValueId,
        value: ValueId,
    },
    /// The same value operation, with a distinct failure at the array limit.
    /// Frontends use this when the source boundary exposes array capacity.
    VectorAppendWithCapacityTrap {
        vector: ValueId,
        value: ValueId,
    },
    OptionalRecordNone(RecordId),
    OptionalRecordSome(ValueId),
    /// `None` of a general `Option<T>`.
    OptionNone(OptionPayload),
    /// Observe only the scalar discriminant. Unlike a Some edge this never
    /// requests the payload. A live boundary can observe the difference.
    ScalarOptionIsSome(ValueId),
    /// `Some(value)`; the payload type is the operand's validated type.
    OptionSome(ValueId),
    Result {
        layout: ResultType,
        arm: ResultArm,
        payload: ValueId,
    },
    /// Decimal display for an i32 or u32, with no flags or padding.
    IntegerToString(ValueId),
    /// Plain `{}` for i32, u32, bool and borrowed UTF-8 text.
    FormatDisplay(Vec<DisplayPart>),
    /// Parse a str as the type of the already evaluated i32/u32 fallback.
    /// No Result or parse error escapes this operation.
    ParseIntegerOr {
        text: ValueId,
        fallback: ValueId,
    },
    StringFromStr(ValueId),
    StringAsStr(ValueId),
    Array {
        element: UInt,
        values: Vec<ValueId>,
    },
    ArrayLength(ValueId),
    ArrayGet {
        array: ValueId,
        index: ValueId,
    },
    ArraySetCopy {
        array: ValueId,
        index: ValueId,
        value: ValueId,
    },
    /// Borrow the substring with Rust's Unicode whitespace removed at both edges.
    StrTrim(ValueId),
    /// Replace non-overlapping literal matches, including every scalar
    /// boundary for an empty pattern. The replacement is literal text.
    StrReplace {
        text: ValueId,
        pattern: ValueId,
        replacement: ValueId,
    },
    /// Strip one literal string prefix. The private result distinguishes
    /// an empty suffix from no match, borrowing only the original text.
    StrStripPrefix {
        text: ValueId,
        prefix: ValueId,
    },
    StrStripSuffix {
        text: ValueId,
        suffix: ValueId,
    },
    /// The two substrings use private immutable content snapshots. The
    /// source checker still tracks both as views of the original input.
    StrSplitOnce {
        text: ValueId,
        delimiter: ValueId,
        pair: RecordId,
    },
    /// Rust String + &str. The source consumes the left operand.
    StringAppendStr {
        owned: ValueId,
        view: ValueId,
    },
    /// A literal &str pattern. Never a regular expression or host callback.
    StrSearch {
        kind: TextSearch,
        text: ValueId,
        needle: ValueId,
    },
    /// Check whether the borrowed UTF-8 contents are empty.
    StrIsEmpty(ValueId),
    StrChar {
        view: ValueId,
        part: CharPart,
    },
    /// Immutable UTF-8 bytes of a validated string view.
    StrAsBytes(ValueId),
    ByteSliceLength(ValueId),
    /// Read one byte from an immutable table embedded in the operation.
    /// Both pointer profiles use a u32 index and trap on every miss.
    StaticByte {
        bytes: Arc<[u8]>,
        index: ValueId,
    },
    ByteSliceGet {
        slice: ValueId,
        index: ValueId,
    },
    /// Explicit mutable identity; this is not an immutable record copy.
    RecordAllocate {
        value: ValueId,
        access: RecordAccess,
    },
    RecordProject {
        record: ValueId,
        field: usize,
    },
    RecordRead {
        record: ValueId,
        field: usize,
    },
    RecordWrite {
        record: ValueId,
        field: usize,
        value: ValueId,
    },
    RecordLink {
        record: ValueId,
        field: usize,
        value: ValueId,
    },
    RecordSnapshot(ValueId),
    RecordShare(ValueId),
    Record {
        record: RecordId,
        fields: Vec<ValueId>,
    },
    RecordField {
        record: ValueId,
        field: usize,
    },
    RecordUpdate {
        record: ValueId,
        field: usize,
        value: ValueId,
    },
    Call {
        function: FunctionId,
        arguments: Vec<ValueId>,
    },
    /// Calls execute in instruction order and may fail before resuming.
    HostCall {
        capability: HostCapabilityId,
        arguments: Vec<ValueId>,
    },
    Literal(Value),
    Copy(ValueId),
    Not(ValueId),
    Binary {
        ty: UInt,
        op: Arithmetic,
        overflow: Overflow,
        left: ValueId,
        right: ValueId,
    },
    Compare {
        ty: Type,
        op: Comparison,
        left: ValueId,
        right: ValueId,
    },
    Cast {
        value: ValueId,
        target: UInt,
    },
}
#[derive(Debug, Clone)]
pub struct Instruction {
    pub result: ValueId,
    pub operation: Operation,
}
#[derive(Debug, Clone)]
pub struct Edge {
    pub target: BlockId,
    pub arguments: Vec<ValueId>,
}
#[derive(Debug, Clone)]
pub enum Terminator {
    Return(ValueId),
    Jump(Edge),
    Branch {
        condition: ValueId,
        yes: Edge,
        no: Edge,
    },
    /// The Some successor receives a typed payload before its explicit operands.
    /// The None successor receives only its explicit operands. This matches
    /// optional records, optional wire records and general `Option<T>`.
    MatchOptionalRecord {
        option: ValueId,
        some: Edge,
        none: Edge,
    },
    /// The selected successor receives its typed payload before the edge operands.
    MatchResult {
        result: ValueId,
        ok: Edge,
        err: Edge,
    },
    Trap(Trap),
}
#[derive(Debug, Clone)]
pub struct Block {
    pub parameters: Vec<(ValueId, Type)>,
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}
#[derive(Debug, Clone)]
pub struct Function {
    pub parameters: Vec<Type>,
    pub result: Type,
    pub blocks: Vec<Block>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidationError {
    ExpectedArray(ValueId),
    ArrayLengthOutOfRange(u64),
    ExternalReferenceScope,
    ExternalReferenceEscape,
    ExpectedRecordReference(ValueId),
    ReadOnlyReference(ValueId),
    ExpectedScalarField {
        record: RecordId,
        field: usize,
    },
    ExpectedRecordField {
        record: RecordId,
        field: usize,
    },
    UnknownRecord(RecordId),
    ExpectedRecord(ValueId),
    RecordArity(RecordId),
    ExpectedStringPair(RecordId),
    UnknownField {
        record: RecordId,
        field: usize,
    },
    UnknownFunction(FunctionId),
    UnknownHostCapability(HostCapabilityId),
    HostArity {
        capability: HostCapabilityId,
        expected: usize,
        actual: usize,
    },
    UnknownEnum(EnumId),
    UnknownEnumDiscriminant {
        layout: EnumId,
        discriminant: u32,
    },
    ExpectedEnum(ValueId),
    ExpectedVector(ValueId),
    ExpectedWireVector(ValueId),
    ExpectedOptionalRecord(ValueId),
    ExpectedResult(ValueId),
    ExpectedDecimalInteger(ValueId),
    ExpectedDisplayArgument(ValueId),
    /// The operand's type cannot be an `Option` payload.
    OptionPayload(ValueId),
    OptionalPayloadType {
        target: BlockId,
        expected: Type,
        actual: Type,
    },
    CallArity {
        function: FunctionId,
        expected: usize,
        actual: usize,
    },
    NoEntry,
    EntrySignature,
    DuplicateValue(ValueId),
    UndefinedValue(ValueId),
    TypeMismatch {
        value: ValueId,
        expected: Type,
        actual: Type,
    },
    LiteralOutOfRange,
    InvalidComparison,
    InvalidCast,
    UnknownBlock(BlockId),
    EdgeArity,
}
impl fmt::Display for ValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ValidationError {}

/// Immutable validated IR. Raw construction cannot enter the interpreter directly.
/// ```compile_fail
/// use core_ir::ValidatedFunction;
/// let forged = ValidatedFunction {};
/// ```
#[derive(Debug)]
pub struct ValidatedFunction {
    function: Function,
    profile: PointerWidth,
    records: Arc<[RecordLayout]>,
    enums: Arc<[EnumLayout]>,
    types: Vec<BTreeMap<ValueId, Type>>,
}
impl Function {
    /// Validate every block, including unreachable ones. IDs are globally unique,
    /// but operands are block-local: cross-block values must use edge arguments.
    /// Cyclic edges preserve typed transfers but do not establish termination.
    /// Reference execution uses an explicit budget; calls require closed-unit validation.
    pub fn validate(self, profile: PointerWidth) -> Result<ValidatedFunction, ValidationError> {
        self.validate_in(profile, &[], &Arc::from([]), &Arc::from([]), &[], false)
    }
    fn validate_in(
        self,
        profile: PointerWidth,
        signatures: &[Signature],
        records: &Arc<[RecordLayout]>,
        enums: &Arc<[EnumLayout]>,
        capabilities: &[HostCapability],
        external_scope: bool,
    ) -> Result<ValidatedFunction, ValidationError> {
        let check_type = |ty: Type| -> Result<(), ValidationError> {
            if matches!(ty, Type::External(_)) && !external_scope {
                return Err(ValidationError::ExternalReferenceScope);
            }
            if let Type::Array { length, .. } = ty
                && u128::from(length) >= UInt::Usize.modulus(profile)
            {
                return Err(ValidationError::ArrayLengthOutOfRange(length));
            }
            check_type(ty, records, enums)
        };
        if matches!(self.result, Type::External(_)) {
            return Err(ValidationError::ExternalReferenceEscape);
        }
        check_type(self.result)?;
        for ty in &self.parameters {
            check_type(*ty)?;
        }
        let entry = self.blocks.first().ok_or(ValidationError::NoEntry)?;
        if entry
            .parameters
            .iter()
            .map(|(_, ty)| *ty)
            .collect::<Vec<_>>()
            != self.parameters
        {
            return Err(ValidationError::EntrySignature);
        }
        let mut defined = BTreeSet::new();
        let mut types = vec![];
        for block in &self.blocks {
            let mut local = BTreeMap::new();
            for &(id, ty) in &block.parameters {
                check_type(ty)?;
                bind(&mut defined, &mut local, id, ty)?;
            }
            for instruction in &block.instructions {
                let ty = operation_type(
                    &instruction.operation,
                    &local,
                    profile,
                    signatures,
                    records,
                    enums,
                    capabilities,
                )?;
                check_type(ty)?;
                bind(&mut defined, &mut local, instruction.result, ty)?;
            }
            let edge = |edge: &Edge, payload: Option<Type>| -> Result<(), ValidationError> {
                let target = self
                    .blocks
                    .get(edge.target.0)
                    .ok_or(ValidationError::UnknownBlock(edge.target))?;
                let mut parameters = target.parameters.iter();
                if let Some(expected) = payload {
                    let Some(&(_, actual)) = parameters.next() else {
                        return Err(ValidationError::EdgeArity);
                    };
                    if expected != actual {
                        return Err(ValidationError::OptionalPayloadType {
                            target: edge.target,
                            expected,
                            actual,
                        });
                    }
                }
                if edge.arguments.len() != parameters.len() {
                    return Err(ValidationError::EdgeArity);
                }
                for (&arg, &(_, ty)) in edge.arguments.iter().zip(parameters) {
                    expect(&local, arg, ty)?;
                }
                Ok(())
            };
            match &block.terminator {
                Terminator::Return(value) => expect(&local, *value, self.result)?,
                Terminator::Jump(target) => edge(target, None)?,
                Terminator::Branch { condition, yes, no } => {
                    expect(&local, *condition, Type::Bool)?;
                    edge(yes, None)?;
                    edge(no, None)?;
                }
                Terminator::MatchOptionalRecord { option, some, none } => {
                    let payload = match lookup(&local, *option)? {
                        Type::OptionalRecord(id) => Type::Record(id),
                        Type::OptionalWireRecord(id) => Type::WireRecord(id),
                        Type::Option(payload) => payload.ty(),
                        _ => return Err(ValidationError::ExpectedOptionalRecord(*option)),
                    };
                    edge(some, Some(payload))?;
                    edge(none, None)?;
                }
                Terminator::MatchResult { result, ok, err } => {
                    let Type::Result(layout) = lookup(&local, *result)? else {
                        return Err(ValidationError::ExpectedResult(*result));
                    };
                    edge(ok, Some(layout.payload(ResultArm::Ok)))?;
                    edge(err, Some(layout.payload(ResultArm::Err)))?;
                }
                Terminator::Trap(_) => {}
            }
            types.push(local);
        }
        Ok(ValidatedFunction {
            function: self,
            profile,
            records: Arc::clone(records),
            enums: Arc::clone(enums),
            types,
        })
    }
}

fn check_type(
    ty: Type,
    records: &[RecordLayout],
    enums: &[EnumLayout],
) -> Result<(), ValidationError> {
    if let Type::Result(layout) = ty {
        check_type(layout.payload(ResultArm::Ok), records, enums)?;
        check_type(layout.payload(ResultArm::Err), records, enums)?;
    }
    if let Type::Record(id)
    | Type::RecordRef { record: id, .. }
    | Type::OptionalRecord(id)
    | Type::Option(OptionPayload::Record(id))
    | Type::WireRecord(id)
    | Type::WireVector(id)
    | Type::OptionalWireRecord(id)
    | Type::Vector(VectorElement::Record(id)) = ty
    {
        records
            .get(id.0)
            .ok_or(ValidationError::UnknownRecord(id))?;
    }
    if let Type::External(kind) = ty
        && kind.layout().0 >= records.len()
    {
        return Err(ValidationError::UnknownRecord(kind.layout()));
    }
    let observation = match ty {
        Type::External(ExternalType::U32Observation { record, field }) => {
            Some((record, field, true))
        }
        Type::External(ExternalType::OptionalU32Observation { record, field }) => {
            Some((record, field, false))
        }
        _ => None,
    };
    if let Some((record, field, word)) = observation {
        match records[record.0].fields.get(field).map(|field| field.ty) {
            Some(Type::Option(OptionPayload::UInt(UInt::U32))) => {}
            Some(Type::UInt(UInt::U32)) if word => {}
            _ => return Err(ValidationError::UnknownField { record, field }),
        }
    }
    if let Type::External(ExternalType::DataObservation { record, field }) = ty
        && !matches!(
            records[record.0].fields.get(field).map(|field| field.ty),
            Some(Type::Bool | Type::String | Type::Enum(_))
        )
    {
        return Err(ValidationError::UnknownField { record, field });
    }
    if let Type::Enum(layout) | Type::Option(OptionPayload::Enum(layout)) = ty
        && layout.0 >= enums.len()
    {
        return Err(ValidationError::UnknownEnum(layout));
    }
    Ok(())
}

fn bind(
    defined: &mut BTreeSet<ValueId>,
    local: &mut BTreeMap<ValueId, Type>,
    id: ValueId,
    ty: Type,
) -> Result<(), ValidationError> {
    if !defined.insert(id) {
        return Err(ValidationError::DuplicateValue(id));
    }
    local.insert(id, ty);
    Ok(())
}
fn lookup(local: &BTreeMap<ValueId, Type>, id: ValueId) -> Result<Type, ValidationError> {
    local
        .get(&id)
        .copied()
        .ok_or(ValidationError::UndefinedValue(id))
}
fn expect(
    local: &BTreeMap<ValueId, Type>,
    id: ValueId,
    expected: Type,
) -> Result<(), ValidationError> {
    let actual = lookup(local, id)?;
    if actual != expected {
        return Err(ValidationError::TypeMismatch {
            value: id,
            expected,
            actual,
        });
    }
    Ok(())
}
fn decimal_type(local: &BTreeMap<ValueId, Type>, value: ValueId) -> Result<Type, ValidationError> {
    match lookup(local, value)? {
        ty @ (Type::I32 | Type::UInt(UInt::U32)) => Ok(ty),
        _ => Err(ValidationError::ExpectedDecimalInteger(value)),
    }
}
fn array_type(
    local: &BTreeMap<ValueId, Type>,
    value: ValueId,
) -> Result<(UInt, u64), ValidationError> {
    match lookup(local, value)? {
        Type::Array { element, length } => Ok((element, length)),
        _ => Err(ValidationError::ExpectedArray(value)),
    }
}
fn reference_type(
    local: &BTreeMap<ValueId, Type>,
    value: ValueId,
) -> Result<(RecordId, RecordAccess), ValidationError> {
    match lookup(local, value)? {
        Type::RecordRef { record, access } => Ok((record, access)),
        _ => Err(ValidationError::ExpectedRecordReference(value)),
    }
}
fn storage_field_type(
    records: &[RecordLayout],
    record: RecordId,
    field: usize,
) -> Result<Type, ValidationError> {
    records
        .get(record.0)
        .ok_or(ValidationError::UnknownRecord(record))?
        .fields
        .get(field)
        .map(|f| f.ty)
        .ok_or(ValidationError::UnknownField { record, field })
}
fn operation_type(
    op: &Operation,
    local: &BTreeMap<ValueId, Type>,
    profile: PointerWidth,
    signatures: &[Signature],
    records: &[RecordLayout],
    enums: &[EnumLayout],
    capabilities: &[HostCapability],
) -> Result<Type, ValidationError> {
    Ok(match *op {
        Operation::EnumConstruct {
            layout,
            discriminant,
        } => {
            let declared = enums
                .get(layout.0)
                .ok_or(ValidationError::UnknownEnum(layout))?;
            if !declared.discriminants.contains(&discriminant) {
                return Err(ValidationError::UnknownEnumDiscriminant {
                    layout,
                    discriminant,
                });
            }
            Type::Enum(layout)
        }
        Operation::EnumDiscriminant(value) => {
            if !matches!(lookup(local, value)?, Type::Enum(_)) {
                return Err(ValidationError::ExpectedEnum(value));
            }
            Type::UInt(UInt::U32)
        }
        Operation::VectorLiteral {
            element,
            ref values,
        } => {
            if values.len() > VECTOR_APPEND_MAX_LENGTH as usize {
                return Err(ValidationError::ArrayLengthOutOfRange(values.len() as u64));
            }
            for value in values {
                expect(local, *value, Type::UInt(element))?;
            }
            Type::Vector(VectorElement::UInt(element))
        }
        Operation::VectorRepeat {
            element,
            value,
            count,
        } => {
            expect(local, value, Type::UInt(element))?;
            expect(local, count, Type::UInt(UInt::U32))?;
            Type::Vector(VectorElement::UInt(element))
        }
        Operation::TextVectorLiteral(ref values) => {
            if values.len() > VECTOR_APPEND_MAX_LENGTH as usize {
                return Err(ValidationError::ArrayLengthOutOfRange(values.len() as u64));
            }
            Type::Vector(VectorElement::String)
        }
        Operation::VectorEmpty(element) => {
            if let VectorElement::Record(id) = element {
                records
                    .get(id.0)
                    .ok_or(ValidationError::UnknownRecord(id))?;
            }
            Type::Vector(element)
        }
        Operation::VectorLength(vector) => {
            if !matches!(lookup(local, vector)?, Type::Vector(_)) {
                return Err(ValidationError::ExpectedVector(vector));
            }
            Type::UInt(UInt::Usize)
        }
        Operation::VectorIndex { vector, index } => {
            let Type::Vector(element) = lookup(local, vector)? else {
                return Err(ValidationError::ExpectedVector(vector));
            };
            expect(local, index, Type::UInt(UInt::Usize))?;
            element.ty()
        }
        Operation::WireVectorLength(vector) => {
            if !matches!(lookup(local, vector)?, Type::WireVector(_)) {
                return Err(ValidationError::ExpectedWireVector(vector));
            }
            Type::UInt(UInt::Usize)
        }
        Operation::WireVectorIndex { vector, index } => {
            let Type::WireVector(element) = lookup(local, vector)? else {
                return Err(ValidationError::ExpectedWireVector(vector));
            };
            expect(local, index, Type::UInt(UInt::Usize))?;
            Type::WireRecord(element)
        }
        Operation::Result {
            layout,
            arm,
            payload,
        } => {
            expect(local, payload, layout.payload(arm))?;
            Type::Result(layout)
        }
        Operation::ScalarOptionIsSome(id) => {
            if !matches!(
                lookup(local, id)?,
                Type::Option(
                    OptionPayload::UInt(UInt::U32)
                        | OptionPayload::I32
                        | OptionPayload::Bool
                        | OptionPayload::F64
                )
            ) {
                return Err(ValidationError::OptionPayload(id));
            }
            Type::Bool
        }
        Operation::OptionNone(payload) => Type::Option(payload),
        Operation::OptionSome(value) => {
            let ty = lookup(local, value)?;
            Type::Option(OptionPayload::of(ty).ok_or(ValidationError::OptionPayload(value))?)
        }
        Operation::VectorAppend { vector, value }
        | Operation::VectorAppendWithCapacityTrap { vector, value } => {
            let Type::Vector(element) = lookup(local, vector)? else {
                return Err(ValidationError::ExpectedVector(vector));
            };
            expect(local, value, element.ty())?;
            Type::Vector(element)
        }
        Operation::OptionalRecordNone(record) => Type::OptionalRecord(record),
        Operation::OptionalRecordSome(value) => {
            let Type::Record(record) = lookup(local, value)? else {
                return Err(ValidationError::ExpectedRecord(value));
            };
            Type::OptionalRecord(record)
        }
        Operation::IntegerToString(value) => {
            decimal_type(local, value)?;
            Type::String
        }
        Operation::FormatDisplay(ref parts) => {
            for part in parts {
                if let DisplayPart::Argument(id) = part
                    && !matches!(
                        lookup(local, *id)?,
                        Type::Str | Type::Bool | Type::I32 | Type::UInt(UInt::U32)
                    )
                {
                    return Err(ValidationError::ExpectedDisplayArgument(*id));
                }
            }
            Type::String
        }
        Operation::ParseIntegerOr { text, fallback } => {
            expect(local, text, Type::Str)?;
            decimal_type(local, fallback)?
        }
        Operation::StringFromStr(view) => {
            expect(local, view, Type::Str)?;
            Type::String
        }
        Operation::StringAsStr(string) => {
            expect(local, string, Type::String)?;
            Type::Str
        }
        Operation::Array {
            element,
            ref values,
        } => {
            for value in values {
                expect(local, *value, Type::UInt(element))?;
            }
            Type::Array {
                element,
                length: u64::try_from(values.len()).expect("32/64-bit host length fits Core u64"),
            }
        }
        Operation::ArrayLength(array) => {
            array_type(local, array)?;
            Type::UInt(UInt::Usize)
        }
        Operation::ArrayGet { array, index } => {
            let (element, _) = array_type(local, array)?;
            expect(local, index, Type::UInt(UInt::Usize))?;
            Type::UInt(element)
        }
        Operation::ArraySetCopy {
            array,
            index,
            value,
        } => {
            let (element, length) = array_type(local, array)?;
            expect(local, index, Type::UInt(UInt::Usize))?;
            expect(local, value, Type::UInt(element))?;
            Type::Array { element, length }
        }
        Operation::StrReplace {
            text,
            pattern,
            replacement,
        } => {
            for id in [text, pattern, replacement] {
                expect(local, id, Type::Str)?;
            }
            Type::String
        }
        Operation::StrSplitOnce {
            text,
            delimiter,
            pair,
        } => {
            expect(local, text, Type::Str)?;
            expect(local, delimiter, Type::Str)?;
            let layout = records
                .get(pair.0)
                .ok_or(ValidationError::UnknownRecord(pair))?;
            if !layout
                .fields
                .iter()
                .map(|f| f.ty)
                .eq([Type::String, Type::String])
            {
                return Err(ValidationError::ExpectedStringPair(pair));
            }
            Type::OptionalRecord(pair)
        }
        Operation::StringAppendStr { owned, view } => {
            expect(local, owned, Type::String)?;
            expect(local, view, Type::Str)?;
            Type::String
        }
        Operation::StrStripPrefix { text, prefix }
        | Operation::StrStripSuffix {
            text,
            suffix: prefix,
        } => {
            expect(local, text, Type::Str)?;
            expect(local, prefix, Type::Str)?;
            Type::Option(OptionPayload::Str)
        }
        Operation::StrTrim(view) => {
            expect(local, view, Type::Str)?;
            Type::Str
        }
        Operation::StrSearch { text, needle, .. } => {
            expect(local, text, Type::Str)?;
            expect(local, needle, Type::Str)?;
            Type::Bool
        }
        Operation::StrIsEmpty(view) => {
            expect(local, view, Type::Str)?;
            Type::Bool
        }
        Operation::StrChar { view, part } => {
            expect(local, view, Type::Str)?;
            match part {
                CharPart::CodePoint | CharPart::Only => Type::UInt(UInt::U32),
                CharPart::First | CharPart::Rest => Type::Str,
            }
        }
        Operation::StrAsBytes(view) => {
            expect(local, view, Type::Str)?;
            Type::ByteSlice
        }
        Operation::ByteSliceLength(slice) => {
            expect(local, slice, Type::ByteSlice)?;
            Type::UInt(UInt::Usize)
        }
        Operation::StaticByte { ref bytes, index } => {
            if u32::try_from(bytes.len()).is_err() {
                return Err(ValidationError::ArrayLengthOutOfRange(bytes.len() as u64));
            }
            expect(local, index, Type::UInt(UInt::U32))?;
            Type::UInt(UInt::U8)
        }
        Operation::ByteSliceGet { slice, index } => {
            expect(local, slice, Type::ByteSlice)?;
            expect(local, index, Type::UInt(UInt::Usize))?;
            Type::UInt(UInt::U8)
        }
        Operation::RecordAllocate { value, access } => {
            let Type::Record(record) = lookup(local, value)? else {
                return Err(ValidationError::ExpectedRecord(value));
            };
            Type::RecordRef { record, access }
        }
        Operation::RecordSnapshot(value) => {
            let (record, _) = reference_type(local, value)?;
            Type::Record(record)
        }
        Operation::RecordShare(value) => {
            let (record, _) = reference_type(local, value)?;
            Type::RecordRef {
                record,
                access: RecordAccess::ReadOnly,
            }
        }
        Operation::RecordProject { record, field } => {
            let (id, access) = reference_type(local, record)?;
            let Type::Record(child) = storage_field_type(records, id, field)? else {
                return Err(ValidationError::ExpectedRecordField { record: id, field });
            };
            Type::RecordRef {
                record: child,
                access,
            }
        }
        Operation::RecordRead { record, field } => {
            let (id, _) = reference_type(local, record)?;
            let ty = storage_field_type(records, id, field)?;
            if matches!(
                ty,
                Type::Array { .. }
                    | Type::ByteSlice
                    | Type::Str
                    | Type::Record(_)
                    | Type::RecordRef { .. }
            ) {
                return Err(ValidationError::ExpectedScalarField { record: id, field });
            }
            ty
        }
        Operation::RecordWrite {
            record,
            field,
            value,
        } => {
            let (id, access) = reference_type(local, record)?;
            if access != RecordAccess::ReadWrite {
                return Err(ValidationError::ReadOnlyReference(record));
            }
            expect(local, value, storage_field_type(records, id, field)?)?;
            Type::Unit
        }
        Operation::RecordLink {
            record,
            field,
            value,
        } => {
            let (id, access) = reference_type(local, record)?;
            if access != RecordAccess::ReadWrite {
                return Err(ValidationError::ReadOnlyReference(record));
            }
            let Type::Record(child) = storage_field_type(records, id, field)? else {
                return Err(ValidationError::ExpectedRecordField { record: id, field });
            };
            expect(
                local,
                value,
                Type::RecordRef {
                    record: child,
                    access: RecordAccess::ReadWrite,
                },
            )?;
            Type::Unit
        }
        Operation::Record { record, ref fields } => {
            let layout = records
                .get(record.0)
                .ok_or(ValidationError::UnknownRecord(record))?;
            if fields.len() != layout.fields.len() {
                return Err(ValidationError::RecordArity(record));
            }
            for (&value, field) in fields.iter().zip(&layout.fields) {
                expect(local, value, field.ty)?;
            }
            Type::Record(record)
        }
        Operation::RecordField { record, field } => {
            let Type::Record(id) = lookup(local, record)? else {
                return Err(ValidationError::ExpectedRecord(record));
            };
            records
                .get(id.0)
                .ok_or(ValidationError::UnknownRecord(id))?
                .fields
                .get(field)
                .ok_or(ValidationError::UnknownField { record: id, field })?
                .ty
        }
        Operation::RecordUpdate {
            record,
            field,
            value,
        } => {
            let Type::Record(id) = lookup(local, record)? else {
                return Err(ValidationError::ExpectedRecord(record));
            };
            let ty = records
                .get(id.0)
                .ok_or(ValidationError::UnknownRecord(id))?
                .fields
                .get(field)
                .ok_or(ValidationError::UnknownField { record: id, field })?
                .ty;
            expect(local, value, ty)?;
            Type::Record(id)
        }
        Operation::Call {
            function,
            ref arguments,
        } => {
            let signature = signatures
                .get(function.0)
                .ok_or(ValidationError::UnknownFunction(function))?;
            if matches!(signature.result, Type::External(_))
                || !signature.private_external
                    && signature
                        .parameters
                        .iter()
                        .any(|ty| matches!(ty, Type::External(_)))
            {
                return Err(ValidationError::ExternalReferenceEscape);
            }
            if arguments.len() != signature.parameters.len() {
                return Err(ValidationError::CallArity {
                    function,
                    expected: signature.parameters.len(),
                    actual: arguments.len(),
                });
            }
            for (&argument, &ty) in arguments.iter().zip(&signature.parameters) {
                expect(local, argument, ty)?;
            }
            signature.result
        }
        Operation::HostCall {
            capability,
            ref arguments,
        } => {
            let entry = capabilities
                .get(capability.0)
                .ok_or(ValidationError::UnknownHostCapability(capability))?;
            if arguments.len() != entry.parameters.len() {
                return Err(ValidationError::HostArity {
                    capability,
                    expected: entry.parameters.len(),
                    actual: arguments.len(),
                });
            }
            for (&argument, &ty) in arguments.iter().zip(&entry.parameters) {
                expect(local, argument, ty)?;
            }
            entry.result
        }
        Operation::Literal(ref value) => {
            if !value.in_range(profile) {
                return Err(ValidationError::LiteralOutOfRange);
            }
            value.ty()
        }
        Operation::Copy(id) => {
            let ty = lookup(local, id)?;
            if matches!(ty, Type::External(_)) {
                return Err(ValidationError::ExternalReferenceEscape);
            }
            ty
        }
        Operation::Not(id) => {
            expect(local, id, Type::Bool)?;
            Type::Bool
        }
        Operation::CheckedU32 { left, right, .. } => {
            expect(local, left, Type::UInt(UInt::U32))?;
            expect(local, right, Type::UInt(UInt::U32))?;
            Type::Option(OptionPayload::UInt(UInt::U32))
        }
        Operation::Numeric(op) => op.validate(local)?,
        Operation::Shift64 { left, right, .. } | Operation::Xor64 { left, right } => {
            expect(local, left, Type::UInt(UInt::U64))?;
            expect(local, right, Type::UInt(UInt::U64))?;
            Type::UInt(UInt::U64)
        }
        Operation::Word32 { left, right, .. } => {
            expect(local, left, Type::UInt(UInt::U32))?;
            expect(local, right, Type::UInt(UInt::U32))?;
            Type::UInt(UInt::U32)
        }
        Operation::Binary {
            ty, left, right, ..
        } => {
            expect(local, left, Type::UInt(ty))?;
            expect(local, right, Type::UInt(ty))?;
            Type::UInt(ty)
        }
        Operation::Compare {
            ty,
            op,
            left,
            right,
        } => {
            if matches!(
                ty,
                Type::Array { .. }
                    | Type::ByteSlice
                    | Type::Vector(_)
                    | Type::OptionalRecord(_)
                    | Type::Option(_)
                    | Type::Result(_)
                    | Type::OptionalWireRecord(_)
                    | Type::WireRecord(_)
                    | Type::WireVector(_)
                    | Type::Enum(_)
                    | Type::Record(_)
                    | Type::External(_)
                    | Type::RecordRef { .. }
            ) {
                return Err(ValidationError::InvalidComparison);
            }
            // Text compares by content: equal UTF-8 is equal UTF-16.
            if matches!(ty, Type::Bool | Type::Unit | Type::Str | Type::String)
                && !matches!(op, Comparison::Equal | Comparison::NotEqual)
            {
                return Err(ValidationError::InvalidComparison);
            }
            expect(local, left, ty)?;
            expect(local, right, ty)?;
            Type::Bool
        }
        Operation::Cast { value, target } => {
            if !matches!(lookup(local, value)?, Type::UInt(from) if from.accepts_cast(target)) {
                return Err(ValidationError::InvalidCast);
            }
            Type::UInt(target)
        }
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutionError {
    StorageContextRequired,
    StorageContextMismatch,
    Storage(StorageError),
    UnknownFunction(FunctionId),
    CallContextRequired(FunctionId),
    HostContextRequired(HostCapabilityId),
    WireHostContextRequired,
    WireObservation(HostFailure),
    WireLengthOutOfRange,

    HostFailure {
        capability: HostCapabilityId,
        error: HostFailure,
    },
    HostResultShape(HostCapabilityId),
    HostResultOutOfRange(HostCapabilityId),
    StepLimit,
    ArgumentCount,
    ArgumentShape {
        index: usize,
    },
    ArgumentType {
        index: usize,
        expected: Type,
        actual: Type,
    },
    ArgumentOutOfRange {
        index: usize,
    },
    Trap(Trap),
}
impl fmt::Display for ExecutionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ExecutionError {}
impl ValidatedFunction {
    /// Read-only validated IR for backend admission/lowering. Mutating a clone
    /// produces raw IR that must be validated again.
    /// ```compile_fail
    /// use core_ir::ValidatedFunction;
    /// fn mutate(f: &ValidatedFunction) { f.ir().blocks.clear(); }
    /// ```
    pub fn ir(&self) -> &Function {
        &self.function
    }
    /// Facts reconstructed by validation, scoped to the original immutable block.
    pub fn value_type(&self, block: BlockId, value: ValueId) -> Option<Type> {
        self.types.get(block.0)?.get(&value).copied()
    }
    pub fn profile(&self) -> PointerWidth {
        self.profile
    }
    pub fn execute(&self, arguments: &[Value]) -> Result<Value, ExecutionError> {
        self.execute_in(arguments, None, None, None, None)
    }
    /// Bounded reference execution, including cyclic control. Charge one step
    /// per instruction or terminator and per dynamically repeated element.
    pub fn execute_with_fuel(
        &self,
        arguments: &[Value],
        fuel: usize,
    ) -> Result<Value, ExecutionError> {
        self.execute_in(arguments, None, Some(fuel), None, None)
    }
    fn execute_in<'a>(
        &'a self,
        arguments: &[Value],
        functions: Option<&'a [ValidatedFunction]>,
        mut fuel: Option<usize>,
        mut storage: Option<&mut RecordStorage>,
        mut host: Option<host::HostContext<'_>>,
    ) -> Result<Value, ExecutionError> {
        let mut stack = vec![Frame::new(self, arguments, None, storage.as_deref())?];
        loop {
            if let Some(remaining) = &mut fuel {
                if *remaining == 0 {
                    return Err(ExecutionError::StepLimit);
                }
                *remaining -= 1;
            }
            let frame = stack.last_mut().expect("entry frame or pending caller");
            let block = &frame.function.function.blocks[frame.block.0];
            if let Some(instruction) = block.instructions.get(frame.instruction) {
                frame.instruction += 1;
                // Reject an unaffordable repetition before allocating its storage.
                if let Operation::VectorRepeat { count, .. } = instruction.operation
                    && let Some(remaining) = &mut fuel
                {
                    *remaining = remaining
                        .checked_sub(integer(&frame.values[&count]) as usize)
                        .ok_or(ExecutionError::StepLimit)?;
                }
                if let Operation::Call {
                    function,
                    arguments,
                } = &instruction.operation
                {
                    let functions =
                        functions.ok_or(ExecutionError::CallContextRequired(*function))?;
                    let callee = functions
                        .get(function.0)
                        .ok_or(ExecutionError::UnknownFunction(*function))?;
                    let arguments: Vec<_> = arguments
                        .iter()
                        .map(|id| frame.values[id].clone())
                        .collect();
                    let return_to = instruction.result;
                    stack.push(Frame::new(
                        callee,
                        &arguments,
                        Some(return_to),
                        storage.as_deref(),
                    )?);
                } else if let Operation::HostCall {
                    capability,
                    arguments,
                } = &instruction.operation
                {
                    let host = host
                        .as_mut()
                        .ok_or(ExecutionError::HostContextRequired(*capability))?;
                    let arguments: Vec<_> = arguments
                        .iter()
                        .map(|id| frame.values[id].clone())
                        .collect();
                    let value = host.invoke(
                        *capability,
                        &arguments,
                        &frame.function.records,
                        &frame.function.enums,
                        frame.function.profile,
                    )?;
                    frame.values.insert(instruction.result, value);
                } else {
                    let value = if let Some(result) = host::evaluate_wire_vector(
                        &instruction.operation,
                        &frame.values,
                        frame.function.profile,
                        host.as_mut(),
                    ) {
                        result?
                    } else if let Some(result) = evaluate_storage(
                        &instruction.operation,
                        &frame.values,
                        storage.as_deref_mut(),
                    ) {
                        result?
                    } else {
                        evaluate(
                            &instruction.operation,
                            &frame.values,
                            frame.function.profile,
                        )
                        .map_err(ExecutionError::Trap)?
                    };
                    frame.values.insert(instruction.result, value);
                }
                continue;
            }
            let (edge, payload) = match &block.terminator {
                Terminator::Return(id) => {
                    let value = frame.values[id].clone();
                    let return_to = frame.return_to;
                    stack.pop();
                    if let Some(caller) = stack.last_mut() {
                        caller
                            .values
                            .insert(return_to.expect("callee result slot"), value);
                        continue;
                    }
                    return Ok(value);
                }
                Terminator::Trap(trap) => return Err(ExecutionError::Trap(*trap)),
                Terminator::Jump(edge) => (edge, None),
                Terminator::Branch { condition, yes, no } => {
                    let edge = if boolean(&frame.values[condition]) {
                        yes
                    } else {
                        no
                    };
                    (edge, None)
                }
                Terminator::MatchOptionalRecord { option, some, none } => {
                    let payload = match &frame.values[option] {
                        Value::OptionalRecord { payload, .. } => payload.clone().map(Value::Record),
                        Value::Option { value, .. } => value.as_deref().cloned(),
                        Value::OptionalWireRecord { record, token } => {
                            token.map(|token| Value::WireRecord {
                                record: *record,
                                token,
                            })
                        }
                        _ => unreachable!("validated optional record"),
                    };
                    match payload {
                        Some(value) => (some, Some(value)),
                        None => (none, None),
                    }
                }
                Terminator::MatchResult { result, ok, err } => {
                    let Value::Result { arm, payload, .. } = &frame.values[result] else {
                        unreachable!("validated Result operand");
                    };
                    let edge = match arm {
                        ResultArm::Ok => ok,
                        ResultArm::Err => err,
                    };
                    (edge, Some(payload.as_ref().clone()))
                }
            };
            let incoming: Vec<_> = payload
                .into_iter()
                .chain(edge.arguments.iter().map(|id| frame.values[id].clone()))
                .collect();
            frame.block = edge.target;
            frame.instruction = 0;
            frame.values = frame.function.function.blocks[edge.target.0]
                .parameters
                .iter()
                .map(|&(id, _)| id)
                .zip(incoming)
                .collect();
        }
    }
}
struct Signature {
    parameters: Vec<Type>,
    result: Type,
    private_external: bool,
}
struct Frame<'a> {
    function: &'a ValidatedFunction,
    block: BlockId,
    instruction: usize,
    values: BTreeMap<ValueId, Value>,
    return_to: Option<ValueId>,
}
impl<'a> Frame<'a> {
    fn new(
        function: &'a ValidatedFunction,
        arguments: &[Value],
        return_to: Option<ValueId>,
        storage: Option<&RecordStorage>,
    ) -> Result<Self, ExecutionError> {
        if arguments.len() != function.function.parameters.len() {
            return Err(ExecutionError::ArgumentCount);
        }
        for (index, (value, &expected)) in arguments
            .iter()
            .zip(&function.function.parameters)
            .enumerate()
        {
            if value.ty() != expected {
                return Err(ExecutionError::ArgumentType {
                    index,
                    expected,
                    actual: value.ty(),
                });
            }
            if let Value::RecordRef(handle) = value {
                storage
                    .ok_or(ExecutionError::StorageContextRequired)?
                    .validate_handle(handle)
                    .map_err(ExecutionError::Storage)?;
                continue;
            }
            match records::check_value(
                value,
                expected,
                &function.records,
                &function.enums,
                function.profile,
            ) {
                Ok(()) => {}
                Err(records::ValueError::Range) => {
                    return Err(ExecutionError::ArgumentOutOfRange { index });
                }
                Err(records::ValueError::Shape) => {
                    return Err(ExecutionError::ArgumentShape { index });
                }
            }
        }
        Ok(Self {
            function,
            block: BlockId(0),
            instruction: 0,
            return_to,
            values: function.function.blocks[0]
                .parameters
                .iter()
                .map(|&(id, _)| id)
                .zip(arguments.iter().cloned())
                .collect(),
        })
    }
}

fn compare<T: PartialOrd>(op: Comparison, a: T, b: T) -> Value {
    Value::Bool(match op {
        Comparison::Equal => a == b,
        Comparison::NotEqual => a != b,
        Comparison::Less => a < b,
        Comparison::LessEqual => a <= b,
        Comparison::Greater => a > b,
        Comparison::GreaterEqual => a >= b,
    })
}

fn integer(value: &Value) -> u128 {
    match value {
        Value::UInt { value, .. } => u128::from(*value),
        Value::Array(_)
        | Value::ByteSlice(_)
        | Value::Str(_)
        | Value::String(_)
        | Value::Vector { .. }
        | Value::OptionalRecord { .. }
        | Value::Option { .. }
        | Value::Result { .. }
        | Value::OptionalWireRecord { .. }
        | Value::WireRecord { .. }
        | Value::WireVector { .. }
        | Value::External(_)
        | Value::Enum { .. }
        | Value::Bool(_)
        | Value::I32(_)
        | Value::F64(_)
        | Value::Unit
        | Value::Record(_)
        | Value::RecordRef(_) => {
            unreachable!("validated unsigned operand")
        }
    }
}
fn boolean(value: &Value) -> bool {
    match value {
        Value::Bool(value) => *value,
        Value::Array(_)
        | Value::ByteSlice(_)
        | Value::Str(_)
        | Value::String(_)
        | Value::Vector { .. }
        | Value::OptionalRecord { .. }
        | Value::Option { .. }
        | Value::Result { .. }
        | Value::OptionalWireRecord { .. }
        | Value::WireRecord { .. }
        | Value::WireVector { .. }
        | Value::External(_)
        | Value::Enum { .. }
        | Value::UInt { .. }
        | Value::I32(_)
        | Value::F64(_)
        | Value::Unit
        | Value::Record(_)
        | Value::RecordRef(_) => {
            unreachable!("validated Boolean operand")
        }
    }
}
fn evaluate_storage(
    op: &Operation,
    values: &BTreeMap<ValueId, Value>,
    storage: Option<&mut RecordStorage>,
) -> Option<Result<Value, ExecutionError>> {
    if !matches!(
        op,
        Operation::RecordAllocate { .. }
            | Operation::RecordProject { .. }
            | Operation::RecordRead { .. }
            | Operation::RecordWrite { .. }
            | Operation::RecordLink { .. }
            | Operation::RecordSnapshot(_)
            | Operation::RecordShare(_)
    ) {
        return None;
    }
    Some((|| {
        let storage = storage.ok_or(ExecutionError::StorageContextRequired)?;
        let handle = |id: &ValueId| {
            let Value::RecordRef(handle) = &values[id] else {
                unreachable!("validated reference operand")
            };
            handle
        };
        Ok(match *op {
            Operation::RecordAllocate { value, access } => {
                let Value::Record(value) = &values[&value] else {
                    unreachable!("validated record allocation")
                };
                Value::RecordRef(
                    storage
                        .allocate(value.record_id(), value.fields().to_vec(), access)
                        .map_err(ExecutionError::Storage)?,
                )
            }
            Operation::RecordProject { record, field } => Value::RecordRef(
                storage
                    .project(handle(&record), field)
                    .map_err(ExecutionError::Storage)?,
            ),
            Operation::RecordRead { record, field } => storage
                .read_scalar(handle(&record), field)
                .map_err(ExecutionError::Storage)?,
            Operation::RecordWrite {
                record,
                field,
                value,
            } => {
                storage
                    .write_value(handle(&record), field, values[&value].clone())
                    .map_err(ExecutionError::Storage)?;
                Value::Unit
            }
            Operation::RecordLink {
                record,
                field,
                value,
            } => {
                storage
                    .replace_record_field(handle(&record), field, handle(&value))
                    .map_err(ExecutionError::Storage)?;
                Value::Unit
            }
            Operation::RecordSnapshot(record) => storage
                .snapshot(handle(&record))
                .map_err(ExecutionError::Storage)?,
            Operation::RecordShare(record) => Value::RecordRef(handle(&record).shared()),
            _ => unreachable!("storage opcode checked above"),
        })
    })())
}
fn evaluate(
    op: &Operation,
    values: &BTreeMap<ValueId, Value>,
    profile: PointerWidth,
) -> Result<Value, Trap> {
    Ok(match *op {
        Operation::Array {
            element,
            values: ref operands,
        } => Value::array(
            element,
            operands.iter().map(|id| values[id].clone()).collect(),
        ),
        Operation::ArrayLength(id) => {
            let Value::Array(array) = &values[&id] else {
                unreachable!("validated array")
            };
            Value::UInt {
                ty: UInt::Usize,
                value: array.length(),
            }
        }
        Operation::ArrayGet { array, index } => {
            let Value::Array(array) = &values[&array] else {
                unreachable!("validated array")
            };
            let Value::UInt { value: index, .. } = &values[&index] else {
                unreachable!("validated usize index")
            };
            array.get(*index)?
        }
        Operation::ArraySetCopy {
            array,
            index,
            value,
        } => {
            let Value::Array(array) = &values[&array] else {
                unreachable!("validated array")
            };
            let Value::UInt { value: index, .. } = &values[&index] else {
                unreachable!("validated usize index")
            };
            Value::Array(array.set_copy(*index, &values[&value])?)
        }
        Operation::Record { record, ref fields } => {
            Value::record(record, fields.iter().map(|id| values[id].clone()).collect())
        }
        Operation::RecordField { record, field } => {
            let Value::Record(record) = &values[&record] else {
                unreachable!("validated record");
            };
            record.fields()[field].clone()
        }
        Operation::RecordUpdate {
            record,
            field,
            value,
        } => {
            let Value::Record(record) = &values[&record] else {
                unreachable!("validated record");
            };
            let mut fields = record.fields().to_vec();
            fields[field] = values[&value].clone();
            Value::record(record.record_id(), fields)
        }
        Operation::RecordAllocate { .. }
        | Operation::RecordProject { .. }
        | Operation::RecordRead { .. }
        | Operation::RecordWrite { .. }
        | Operation::RecordLink { .. }
        | Operation::RecordSnapshot(_)
        | Operation::RecordShare(_) => unreachable!("storage uses explicit context dispatcher"),
        Operation::Call { .. }
        | Operation::HostCall { .. }
        | Operation::WireVectorLength(_)
        | Operation::WireVectorIndex { .. } => {
            unreachable!("ordered host observations and calls use the dispatcher")
        }
        Operation::TextVectorLiteral(ref items) => Value::vector(
            VectorElement::String,
            items.iter().cloned().map(Value::String).collect(),
        ),
        Operation::VectorEmpty(element) => Value::vector(element, vec![]),
        Operation::VectorLiteral {
            element,
            values: ref items,
        } => Value::vector(
            VectorElement::UInt(element),
            items.iter().map(|id| values[id].clone()).collect(),
        ),
        Operation::VectorRepeat {
            element,
            value,
            count,
        } => Value::vector(
            VectorElement::UInt(element),
            vec![values[&value].clone(); integer(&values[&count]) as usize],
        ),
        Operation::VectorLength(vector) => {
            let Value::Vector { elements, .. } = &values[&vector] else {
                unreachable!("validated vector operand");
            };
            Value::UInt {
                ty: UInt::Usize,
                value: elements.len() as u64,
            }
        }
        Operation::VectorIndex { vector, index } => {
            let Value::Vector { elements, .. } = &values[&vector] else {
                unreachable!("validated vector operand");
            };
            let index = integer(&values[&index]);
            if index >= elements.len() as u128 {
                return Err(Trap::IndexOutOfBounds);
            }
            // The full-width comparison makes the native index conversion lossless.
            elements[index as usize].clone()
        }
        Operation::Result {
            layout,
            arm,
            payload,
        } => Value::Result {
            layout,
            arm,
            payload: Arc::new(values[&payload].clone()),
        },
        Operation::ScalarOptionIsSome(id) => {
            Value::Bool(matches!(values[&id], Value::Option { value: Some(_), .. }))
        }
        Operation::OptionNone(payload) => Value::Option {
            payload,
            value: None,
        },
        Operation::OptionSome(value) => {
            let value = values[&value].clone();
            Value::Option {
                payload: OptionPayload::of(value.ty()).expect("validated option payload"),
                value: Some(Arc::new(value)),
            }
        }
        Operation::VectorAppend { vector, value }
        | Operation::VectorAppendWithCapacityTrap { vector, value } => {
            let Value::Vector { element, elements } = &values[&vector] else {
                unreachable!("validated vector operand");
            };
            if elements.len() as u128 >= u128::from(VECTOR_APPEND_MAX_LENGTH) {
                let trap = match op {
                    Operation::VectorAppendWithCapacityTrap { .. } => Trap::VectorCapacity,
                    _ => Trap::Overflow,
                };
                return Err(trap);
            }
            let mut result = elements.to_vec();
            result.push(values[&value].clone());
            Value::vector(*element, result)
        }
        Operation::OptionalRecordNone(record) => Value::OptionalRecord {
            record,
            payload: None,
        },
        Operation::OptionalRecordSome(value) => {
            let Value::Record(payload) = &values[&value] else {
                unreachable!("validated optional record payload");
            };
            Value::OptionalRecord {
                record: payload.record_id(),
                payload: Some(payload.clone()),
            }
        }
        Operation::EnumConstruct {
            layout,
            discriminant,
        } => Value::Enum {
            layout,
            discriminant,
        },
        Operation::EnumDiscriminant(id) => {
            let Value::Enum { discriminant, .. } = values[&id] else {
                unreachable!("validated enum operand");
            };
            Value::UInt {
                ty: UInt::U32,
                value: discriminant.into(),
            }
        }
        Operation::IntegerToString(value) => Value::String(
            match values[&value] {
                Value::I32(n) => n.to_string(),
                Value::UInt {
                    ty: UInt::U32,
                    value,
                } => value.to_string(),
                _ => unreachable!("validated decimal integer"),
            }
            .into(),
        ),
        Operation::FormatDisplay(ref parts) => {
            let mut out = String::new();
            for part in parts {
                match part {
                    DisplayPart::Text(text) => out.push_str(text),
                    DisplayPart::Argument(id) => match &values[id] {
                        Value::Str(text) => out.push_str(text),
                        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
                        Value::I32(n) => out.push_str(&n.to_string()),
                        Value::UInt {
                            ty: UInt::U32,
                            value,
                        } => out.push_str(&value.to_string()),
                        _ => unreachable!("validated Display argument"),
                    },
                }
            }
            Value::String(out.into())
        }
        Operation::ParseIntegerOr { text, fallback } => {
            let Value::Str(text) = &values[&text] else {
                unreachable!("validated UTF-8 view")
            };
            match values[&fallback] {
                Value::I32(n) => Value::I32(text.parse::<i32>().unwrap_or(n)),
                Value::UInt {
                    ty: UInt::U32,
                    value,
                } => Value::UInt {
                    ty: UInt::U32,
                    value: text.parse::<u32>().map(u64::from).unwrap_or(value),
                },
                _ => unreachable!("validated decimal fallback"),
            }
        }
        Operation::StringFromStr(view) => {
            let Value::Str(contents) = &values[&view] else {
                unreachable!("validated UTF-8 view");
            };
            Value::String(Arc::clone(contents))
        }
        Operation::StringAsStr(string) => {
            let Value::String(contents) = &values[&string] else {
                unreachable!("validated owned string");
            };
            Value::Str(Arc::clone(contents))
        }
        Operation::StrReplace {
            text,
            pattern,
            replacement,
        } => {
            let (Value::Str(text), Value::Str(pattern), Value::Str(replacement)) =
                (&values[&text], &values[&pattern], &values[&replacement])
            else {
                unreachable!("validated literal replacement operands")
            };
            Value::String(text.replace(pattern.as_ref(), replacement).into())
        }
        Operation::StringAppendStr { owned, view } => {
            let (Value::String(owned), Value::Str(view)) = (&values[&owned], &values[&view]) else {
                unreachable!("validated string concatenation")
            };
            Value::String((owned.to_string() + view).into())
        }
        Operation::StrSplitOnce {
            text,
            delimiter,
            pair,
        } => {
            let (Value::Str(text), Value::Str(delimiter)) = (&values[&text], &values[&delimiter])
            else {
                unreachable!("validated string split")
            };
            Value::OptionalRecord {
                record: pair,
                payload: text.split_once(delimiter.as_ref()).map(|(left, right)| {
                    RecordValue::new(
                        pair,
                        vec![Value::String(left.into()), Value::String(right.into())],
                    )
                }),
            }
        }
        Operation::StrStripSuffix { text, suffix } => {
            let (Value::Str(text), Value::Str(suffix)) = (&values[&text], &values[&suffix]) else {
                unreachable!("validated borrowed strings")
            };
            Value::Option {
                payload: OptionPayload::Str,
                value: text
                    .strip_suffix(suffix.as_ref())
                    .map(|prefix| Arc::new(Value::Str(prefix.into()))),
            }
        }
        Operation::StrStripPrefix { text, prefix } => {
            let (Value::Str(text), Value::Str(prefix)) = (&values[&text], &values[&prefix]) else {
                unreachable!("validated borrowed strings")
            };
            Value::Option {
                payload: OptionPayload::Str,
                value: text
                    .strip_prefix(prefix.as_ref())
                    .map(|suffix| Arc::new(Value::Str(suffix.into()))),
            }
        }
        Operation::StrTrim(view) => {
            let Value::Str(contents) = &values[&view] else {
                unreachable!("validated UTF-8 view");
            };
            Value::Str(contents.trim().into())
        }
        Operation::StrSearch { kind, text, needle } => {
            let (Value::Str(text), Value::Str(needle)) = (&values[&text], &values[&needle]) else {
                unreachable!("validated string pattern")
            };
            Value::Bool(match kind {
                TextSearch::Contains => text.contains(needle.as_ref()),
                TextSearch::StartsWith => text.starts_with(needle.as_ref()),
                TextSearch::EndsWith => text.ends_with(needle.as_ref()),
            })
        }
        Operation::StrIsEmpty(view) => {
            let Value::Str(contents) = &values[&view] else {
                unreachable!("validated UTF-8 view");
            };
            Value::Bool(contents.is_empty())
        }
        Operation::StrChar { view, part } => {
            let Value::Str(text) = &values[&view] else {
                unreachable!("validated UTF-8 view");
            };
            let first = text.chars().next();
            let width = first.map_or(0, char::len_utf8);
            if part == CharPart::Only && (width == 0 || width != text.len()) {
                return Err(Trap::InvalidCharacter);
            }
            match part {
                CharPart::CodePoint | CharPart::Only => Value::UInt {
                    ty: UInt::U32,
                    value: first.map_or(0, u64::from),
                },
                CharPart::First => Value::Str(text[..width].into()),
                CharPart::Rest => Value::Str(text[width..].into()),
            }
        }
        Operation::StrAsBytes(view) => {
            let Value::Str(contents) = &values[&view] else {
                unreachable!("validated UTF-8 view");
            };
            Value::ByteSlice(Arc::from(contents.as_bytes()))
        }
        Operation::ByteSliceLength(slice) => {
            let Value::ByteSlice(bytes) = &values[&slice] else {
                unreachable!("validated byte slice")
            };
            Value::UInt {
                ty: UInt::Usize,
                value: bytes.len() as u64,
            }
        }
        Operation::StaticByte { ref bytes, index } => {
            let index =
                usize::try_from(integer(&values[&index])).map_err(|_| Trap::IndexOutOfBounds)?;
            let byte = bytes.get(index).ok_or(Trap::IndexOutOfBounds)?;
            Value::UInt {
                ty: UInt::U8,
                value: u64::from(*byte),
            }
        }
        Operation::ByteSliceGet { slice, index } => {
            let Value::ByteSlice(bytes) = &values[&slice] else {
                unreachable!("validated byte slice")
            };
            let index = integer(&values[&index]);
            // Full-width check precedes host-index conversion, including on 32-bit hosts.
            if index >= bytes.len() as u128 {
                return Err(Trap::IndexOutOfBounds);
            }
            Value::UInt {
                ty: UInt::U8,
                value: u64::from(bytes[index as usize]),
            }
        }
        Operation::Literal(ref value) => value.clone(),
        Operation::Copy(id) => values[&id].clone(),
        Operation::Not(id) => Value::Bool(!boolean(&values[&id])),
        Operation::Cast { value, target } => Value::UInt {
            ty: target,
            value: (integer(&values[&value]) % target.modulus(profile)) as u64,
        },
        Operation::CheckedU32 { op, left, right } => {
            let a = integer(&values[&left]) as u32;
            let b = integer(&values[&right]) as u32;
            let result = match op {
                Arithmetic::Add => a.checked_add(b),
                Arithmetic::Sub => a.checked_sub(b),
                Arithmetic::Mul => a.checked_mul(b),
                Arithmetic::Div => a.checked_div(b),
                Arithmetic::Rem => a.checked_rem(b),
            };
            Value::Option {
                payload: OptionPayload::UInt(UInt::U32),
                value: result.map(|n| {
                    Arc::new(Value::UInt {
                        ty: UInt::U32,
                        value: u64::from(n),
                    })
                }),
            }
        }
        Operation::Numeric(op) => op.evaluate(values)?,
        Operation::Xor64 { left, right } => Value::UInt {
            ty: UInt::U64,
            value: (integer(&values[&left]) ^ integer(&values[&right])) as u64,
        },
        Operation::Shift64 {
            direction,
            left,
            right,
        } => {
            let x = integer(&values[&left]) as u64;
            // A truncating cast could turn e.g. 2^32 into a valid zero count.
            let count = u32::try_from(integer(&values[&right])).map_err(|_| Trap::Overflow)?;
            let value = match direction {
                ShiftDirection::Left => x.checked_shl(count),
                ShiftDirection::Right => x.checked_shr(count),
            }
            .ok_or(Trap::Overflow)?;
            Value::UInt {
                ty: UInt::U64,
                value,
            }
        }
        Operation::Word32 { op, left, right } => {
            // The validator establishes the width of both operands.
            let a = integer(&values[&left]) as u32;
            let b = integer(&values[&right]) as u32;
            let word = match op {
                WordOp::And => a & b,
                WordOp::Or => a | b,
                WordOp::Xor => a ^ b,
                WordOp::Shl => a.checked_shl(b).ok_or(Trap::Overflow)?,
                WordOp::Shr => a.checked_shr(b).ok_or(Trap::Overflow)?,
            };
            Value::UInt {
                ty: UInt::U32,
                value: u64::from(word),
            }
        }
        Operation::Binary {
            ty,
            op,
            overflow,
            left,
            right,
        } => {
            let (a, b) = (integer(&values[&left]), integer(&values[&right]));
            let modulus = ty.modulus(profile);
            let n = match op {
                Arithmetic::Add => a + b,
                Arithmetic::Mul => a * b,
                Arithmetic::Sub => {
                    if a < b {
                        if overflow == Overflow::Checked {
                            return Err(Trap::Underflow);
                        }
                        a + modulus - b
                    } else {
                        a - b
                    }
                }
                Arithmetic::Div => {
                    if b == 0 {
                        return Err(Trap::DivisionByZero);
                    }
                    a / b
                }
                Arithmetic::Rem => {
                    if b == 0 {
                        return Err(Trap::DivisionByZero);
                    }
                    a % b
                }
            };
            if overflow == Overflow::Checked && n >= modulus {
                return Err(Trap::Overflow);
            }
            Value::UInt {
                ty,
                value: (n % modulus) as u64,
            }
        }
        Operation::Compare {
            ty,
            op,
            left,
            right,
        } => {
            let (a, b) = match ty {
                Type::I32 => {
                    let (Value::I32(a), Value::I32(b)) = (&values[&left], &values[&right]) else {
                        unreachable!("validated i32 comparison")
                    };
                    return Ok(compare(op, *a, *b));
                }
                Type::F64 => {
                    let (Value::F64(a), Value::F64(b)) = (&values[&left], &values[&right]) else {
                        unreachable!("validated f64 comparison")
                    };
                    return Ok(compare(op, f64::from_bits(*a), f64::from_bits(*b)));
                }
                Type::Unit => (0, 0),
                Type::Str | Type::String => {
                    let text = |id: &ValueId| match &values[id] {
                        Value::Str(text) | Value::String(text) => Arc::clone(text),
                        _ => unreachable!("validated text operand"),
                    };
                    let equal = text(&left) == text(&right);
                    return Ok(Value::Bool(match op {
                        Comparison::Equal => equal,
                        Comparison::NotEqual => !equal,
                        _ => unreachable!("validated text equality"),
                    }));
                }
                Type::Array { .. }
                | Type::ByteSlice
                | Type::Vector(_)
                | Type::OptionalRecord(_)
                | Type::Option(_)
                | Type::Result(_)
                | Type::OptionalWireRecord(_)
                | Type::WireRecord(_)
                | Type::WireVector(_)
                | Type::Enum(_)
                | Type::Record(_)
                | Type::External(_)
                | Type::RecordRef { .. } => {
                    unreachable!("unsupported types cannot reach a comparison")
                }
                Type::UInt(_) => (integer(&values[&left]), integer(&values[&right])),
                Type::Bool => (
                    u128::from(boolean(&values[&left])),
                    u128::from(boolean(&values[&right])),
                ),
            };
            compare(op, a, b)
        }
    })
}

mod external;
pub use external::{
    ExternalAbi, ExternalAbiError, ExternalCapability, ExternalEffect, ExternalHandle, ExternalType,
};

mod unit;
pub use unit::{Boundary, CompilationUnit, Export, FunctionId, PayloadView, UnitError};

mod enums;
pub use enums::{EnumError, EnumId, EnumLayout};

mod records;
pub use records::{RecordError, RecordField, RecordId, RecordLayout, RecordValue};

mod storage;
pub use storage::{RecordAccess, RecordHandle, RecordStorage, StorageError};

mod host;
pub use host::{
    ContractError, Host, HostCapability, HostCapabilityError, HostCapabilityId, HostFailure,
};
mod arrays;
pub use arrays::ArrayValue;
