//! Typed Core → restricted builders → Oxc backend, still opt-in.
//! Complete units include checked primitive public boundaries; standalone
//! private kernels require their caller to supply admission.
mod arrays;
mod assembly;
pub use assembly::ClosedModule;
use assembly::Section;
mod byte_bounds;
mod byte_offsets;
mod dispatch;
mod external;
mod forward;
mod fresh_append;
pub use external::CheckedExternalTargets;
mod callbacks;
mod detached;
pub mod dom;
mod host_imports;
mod host_result;
pub mod named_callbacks;
pub mod payloads;
pub mod procedures;
pub use host_imports::{
    CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets, HostImport, WireFieldTarget,
};
mod longs;
mod numeric;
mod option_boundary;
pub mod record_options;
mod record_storage;
mod reloop;
mod structured;
mod text;
mod text_maps;
pub use text::text_vector_transfers;
pub mod collection_edits;
mod unsigned;
pub mod word_vectors;
mod words;

use core_ir::{
    Arithmetic, BlockId, Comparison, EnumLayout, ExternalType, HostCapabilityId, Operation,
    OptionPayload, Overflow, RecordLayout, Terminator, Type, UInt, ValidatedFunction, Value,
    ValueId, VectorElement,
};
use js_tooling::{
    Binary, BuildError, Expr, GeneratedModule, ModuleBuilder, SchemaField, Stmt, Symbol,
};
use std::{collections::BTreeMap, fmt};

/// The same closed ASCII module-export policy used by Oxc builders and declarations.
pub fn validate_export_name(name: &str) -> Result<(), LoweringError> {
    js_tooling::validate_export_name(name)?;
    Ok(())
}

/// Whether a public name can also be emitted as a strict-mode local declaration.
/// Declaration generation uses this only after `validate_export_name` succeeds.
pub fn is_binding_name(name: &str) -> bool {
    ModuleBuilder::new().symbol(name).is_ok()
}

/// Private generated-core overflow token; not the production public panic ABI.
pub const OVERFLOW_TRAP: &str = "CoreIR.Overflow";
/// Whether this build has the opt-in compact-control printer, whose output the
/// generic Lean checker reads (so its front ends may admit what that checker covers).
pub const COMPACT_CONTROL: bool = cfg!(feature = "compact-control");

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweringError {
    UnsupportedSignature,
    UnsupportedControlFlow,
    UnsupportedOperation(ValueId),
    InvalidHostImport(HostCapabilityId),
    InvalidWireField(HostCapabilityId),
    InvalidExternalTargets,
    UnsupportedHostSignature(HostCapabilityId),
    Construction(BuildError),
}
impl From<BuildError> for LoweringError {
    fn from(error: BuildError) -> Self {
        Self::Construction(error)
    }
}
impl fmt::Display for LoweringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for LoweringError {}

/// Lower one straight-line validated function with u32 signature and only u32
/// literals, copies and checked additions. Refuse all other operations/control,
/// including unused instructions and unreachable blocks. Never remove a trap.
pub fn lower_checked_u32_add(
    function: &ValidatedFunction,
    export_name: &str,
) -> Result<GeneratedModule, LoweringError> {
    let ir = function.ir();
    if ir.result != Type::UInt(UInt::U32)
        || ir.parameters.iter().any(|ty| *ty != Type::UInt(UInt::U32))
    {
        return Err(LoweringError::UnsupportedSignature);
    }
    if ir.blocks.len() != 1 || !matches!(ir.blocks[0].terminator, Terminator::Return(_)) {
        return Err(LoweringError::UnsupportedControlFlow);
    }
    let block = &ir.blocks[0];
    let mut uses_add = false;
    for instruction in &block.instructions {
        match instruction.operation {
            Operation::Literal(Value::UInt { ty: UInt::U32, .. }) | Operation::Copy(_) => {}
            Operation::Binary {
                ty: UInt::U32,
                op: Arithmetic::Add,
                overflow: Overflow::Checked,
                ..
            } => uses_add = true,
            _ => return Err(LoweringError::UnsupportedOperation(instruction.result)),
        }
    }
    let mut module = ModuleBuilder::new();
    let mut declarations = vec![];
    let helper = if uses_add {
        let name = module.symbol("checkedAddU32")?;
        declarations.push(add_helper(&mut module, &name)?);
        Some(name)
    } else {
        None
    };
    let entry = module.symbol("entry")?;
    let mut values = BTreeMap::new();
    let mut parameters = vec![];
    for &(id, _) in &block.parameters {
        let symbol = module.symbol("argument")?;
        values.insert(id, symbol.clone());
        parameters.push(symbol);
    }
    let mut body = vec![];
    for instruction in &block.instructions {
        let expression = match instruction.operation {
            Operation::Literal(Value::UInt { value, .. }) => Expr::number(value)?,
            Operation::Copy(id) => Expr::local(&values[&id]),
            Operation::Binary { left, right, .. } => Expr::call(
                Expr::local(helper.as_ref().expect("admitted add has a helper")),
                vec![Expr::local(&values[&left]), Expr::local(&values[&right])],
            ),
            _ => unreachable!("all operations admitted before construction"),
        };
        let symbol = module.symbol("value")?;
        body.push(Stmt::constant(&symbol, expression));
        values.insert(instruction.result, symbol);
    }
    let Terminator::Return(result) = block.terminator else {
        unreachable!("return admitted above")
    };
    body.push(Stmt::return_(Expr::local(&values[&result])));
    declarations.push(Stmt::function(&entry, parameters, body));
    Ok(module.finish(declarations, vec![(export_name.into(), entry)])?)
}

fn add_helper(module: &mut ModuleBuilder, name: &Symbol) -> Result<Stmt, BuildError> {
    let left = module.symbol("left")?;
    let right = module.symbol("right")?;
    let sum = module.symbol("sum")?;
    Ok(Stmt::function(
        name,
        vec![left.clone(), right.clone()],
        vec![
            Stmt::constant(
                &sum,
                Expr::binary(Binary::Add, Expr::local(&left), Expr::local(&right)),
            ),
            Stmt::if_else(
                Expr::binary(
                    Binary::Greater,
                    Expr::local(&sum),
                    Expr::number(u64::from(u32::MAX))?,
                ),
                vec![Stmt::throw(Expr::string(OVERFLOW_TRAP))],
                vec![],
            ),
            Stmt::return_(Expr::local(&sum)),
        ],
    ))
}

fn checked_word_helper(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    subtract: bool,
) -> Result<Symbol, BuildError> {
    let op = if subtract {
        Arithmetic::Sub
    } else {
        Arithmetic::Add
    };
    unsigned::Checked::kind(UInt::U32, op).declare(m, decls)
}

fn vector_append_helper(
    module: &mut ModuleBuilder,
    name: &Symbol,
    distinguish_capacity: bool,
    in_place: bool,
) -> Result<Stmt, BuildError> {
    let input = module.symbol("vector")?;
    let element = module.symbol("element")?;
    let output = module.symbol("appended")?;
    let index = module.numeric_index("index")?;
    let tail = module.numeric_index("tail")?;
    let mut body = Vec::new();
    if distinguish_capacity {
        body.push(Stmt::if_else(
            Expr::binary(
                Binary::Equal,
                Expr::byte_slice_length(&input),
                Expr::number(u64::from(core_ir::VECTOR_APPEND_MAX_LENGTH))?,
            ),
            vec![Stmt::array_capacity_panic()],
            vec![],
        ));
    }
    body.push(Stmt::checked_index(
        &tail,
        Expr::byte_slice_length(&input),
        core_ir::VECTOR_APPEND_MAX_LENGTH,
    ));
    let target = if in_place {
        &input
    } else {
        body.extend([
            Stmt::constant(&output, Expr::record(vec![])),
            Stmt::for_each_index(
                &input,
                &index,
                vec![Stmt::indexed_write(
                    &output,
                    &index,
                    Expr::indexed_read(&input, &index),
                )],
            ),
        ]);
        &output
    };
    body.extend([
        Stmt::indexed_write(target, &tail, Expr::local(&element)),
        Stmt::return_(Expr::local(target)),
    ]);
    Ok(Stmt::function(name, vec![input, element], body))
}

/// Private scalar kernel for integration into a guarded LLBC module.
#[derive(Debug)]
pub struct PrivateScalarModule {
    pub module: GeneratedModule,
    pub entry_name: String,
}
/// Unsigned/Boolean/Unit and flat immutable-array control; callers supply the
/// canonical private boundary, including exact dense private array shapes.
pub fn lower_scalar_private(
    function: &ValidatedFunction,
) -> Result<PrivateScalarModule, LoweringError> {
    let mut m = ModuleBuilder::new();
    let mut decls = vec![];
    let entry = scalar_into(
        &mut m,
        function,
        &mut decls,
        None,
        ScalarTables {
            static_bytes: &Default::default(),
            records: &[],
            enums: &[],
            host_symbols: &host_imports::Targets {
                entries: BTreeMap::new(),
                wire: false,
                external: false,
                lengths: Default::default(),
            },
            record_objects: &[],
            copies: None,
            complete_unit: false,
            byte_reads: ByteReads::ReuseGuard,
            decimal_parser: None,
            live_checks: &[],
        },
    )?;
    let entry_name = entry.generated_name().to_owned();
    let module = m.finish(decls, vec![])?;
    Ok(PrivateScalarModule { module, entry_name })
}
#[derive(Clone, Copy)]
struct FunctionLinks<'a> {
    inline_forward: bool,
    entries: &'a [Symbol],
    entry: &'a Symbol,
}
#[derive(Clone, Copy)]
struct ScalarTables<'a> {
    static_bytes: &'a BTreeMap<&'a [u8], Symbol>,
    decimal_parser: Option<&'a [Symbol; 2]>,
    live_checks: &'a [(OptionPayload, Symbol)],
    byte_reads: ByteReads,
    complete_unit: bool,
    records: &'a [RecordLayout],
    enums: &'a [EnumLayout],
    host_symbols: &'a host_imports::Targets,
    record_objects: &'a [Symbol],
    copies: Option<&'a [Symbol]>,
}

fn comparison(op: Comparison) -> Binary {
    match op {
        Comparison::Equal => Binary::Equal,
        Comparison::NotEqual => Binary::NotEqual,
        Comparison::Less => Binary::Less,
        Comparison::LessEqual => Binary::LessEqual,
        Comparison::Greater => Binary::Greater,
        Comparison::GreaterEqual => Binary::GreaterEqual,
    }
}

fn scoped_kernel(
    m: &mut ModuleBuilder,
    function: &ValidatedFunction,
    body: &mut Vec<Stmt>,
    targets: &host_imports::Targets,
) -> Result<Symbol, LoweringError> {
    scalar_into(
        m,
        function,
        body,
        None,
        ScalarTables {
            static_bytes: &Default::default(),
            records: &[],
            enums: &[],
            record_objects: &[],
            copies: None,
            complete_unit: true,
            byte_reads: ByteReads::ReuseGuard,
            decimal_parser: None,
            live_checks: &[],
            host_symbols: targets,
        },
    )
}

// A checked u32 literal widened to usize stays an exact Number. Only
// follow the adjacent SSA definitions in this block. Dynamic indices
// still require the full-width check before any conversion.
fn widened_literal(prior: &[core_ir::Instruction], index: ValueId) -> Option<u32> {
    let [.., literal, cast] = prior else {
        return None;
    };
    let Operation::Cast {
        value,
        target: UInt::Usize,
    } = cast.operation
    else {
        return None;
    };
    if cast.result != index || value != literal.result {
        return None;
    }
    let Operation::Literal(Value::UInt {
        ty: UInt::U32,
        value,
    }) = literal.operation
    else {
        return None;
    };
    u32::try_from(value).ok()
}

// The constructor is immediately before the index computation, so the
// array is fresh. Earlier instructions (including traps) still execute.
fn fresh_word_slot(
    prior: &[core_ir::Instruction],
    array: ValueId,
    index: ValueId,
) -> Option<usize> {
    let [.., make, _, _] = prior else {
        return None;
    };
    let Operation::Array {
        element: UInt::U32,
        values,
    } = &make.operation
    else {
        return None;
    };
    let slot = usize::try_from(widened_literal(prior, index)?).ok()?;
    (make.result == array && slot < values.len()).then_some(slot)
}

fn scalar_into(
    m: &mut ModuleBuilder,
    function: &ValidatedFunction,
    decls: &mut Vec<Stmt>,
    links: Option<FunctionLinks<'_>>,
    tables: ScalarTables<'_>,
) -> Result<js_tooling::Symbol, LoweringError> {
    scalar_with_helpers(
        m,
        function,
        decls,
        links,
        tables,
        &mut UnitHelpers::default(),
    )
}

// Symbols are private to one lowering section. Never reuse a computed value.
#[derive(Default)]
struct UnitHelpers {
    arithmetic: BTreeMap<unsigned::Checked, Symbol>,
    trim: Option<Symbol>,
    // The in-place helper is valid only for a uniquely owned vector.
    append_trapping: BTreeMap<bool, Symbol>,
}

fn scalar_with_helpers(
    m: &mut ModuleBuilder,
    function: &ValidatedFunction,
    decls: &mut Vec<Stmt>,
    links: Option<FunctionLinks<'_>>,
    tables: ScalarTables<'_>,
    shared: &mut UnitHelpers,
) -> Result<js_tooling::Symbol, LoweringError> {
    let ScalarTables {
        static_bytes,
        decimal_parser,
        live_checks,
        byte_reads,
        records,
        enums,
        host_symbols,
        record_objects,
        copies,
        complete_unit,
    } = tables;
    let ir = function.ir();
    let accepted = |t: Type| {
        if matches!(t, Type::UInt(UInt::U64)) {
            return complete_unit;
        }
        if matches!(
            t,
            Type::Vector(VectorElement::UInt(UInt::U64))
                | Type::Array {
                    element: UInt::U64,
                    ..
                }
        ) {
            return false;
        }
        matches!(
            t,
            Type::Unit
                | Type::Bool
                | Type::UInt(_)
                | Type::ByteSlice
                | Type::Str
                | Type::String
                | Type::Vector(
                    VectorElement::Bool | VectorElement::UInt(_) | VectorElement::String
                )
        ) || (complete_unit
            && matches!(
                t,
                Type::I32 | Type::F64 | Type::Vector(VectorElement::I32 | VectorElement::F64)
            ))
            || matches!(t, Type::Record(id) | Type::OptionalRecord(id) | Type::Vector(VectorElement::Record(id)) if id.0 < records.len())
            || matches!(t, Type::RecordRef {record,..} if copies.is_some() && record.0 < records.len())
            || matches!(t, Type::Enum(id) if id.0 < enums.len())
            || matches!(t, Type::Option(payload) if option_payload(payload, records.len(), enums.len()))
            || matches!(t, Type::Result(layout) if [core_ir::ResultArm::Ok, core_ir::ResultArm::Err].into_iter().all(|arm| {
                let payload = match layout.payload(arm) {
                    Type::Option(payload) => payload,
                    Type::OptionalRecord(id) => OptionPayload::Record(id),
                    ty => OptionPayload::of(ty).expect("private Result payload type"),
                };
                option_payload(payload, records.len(), enums.len())
            }))
            || (host_symbols.external && matches!(t, Type::External(_)))
            || (host_symbols.wire
                && matches!(t, Type::WireRecord(id) | Type::OptionalWireRecord(id) | Type::WireVector(id) if id.0 < records.len()))
            || arrays::accepted(t)
    };
    if !accepted(ir.result) || ir.parameters.iter().any(|t| !accepted(*t)) {
        return Err(LoweringError::UnsupportedSignature);
    }
    // A 32-bit usize uses the word helpers. Keep the same key when
    // collecting and calling helpers, including in mixed-width functions.
    let word_kind = |ty, op| {
        let ty = match (ty, function.profile()) {
            (UInt::Usize, core_ir::PointerWidth::Bits32) => UInt::U32,
            _ => ty,
        };
        unsigned::Checked::kind(ty, op)
    };
    let mut arithmetic = std::collections::BTreeSet::new();
    let mut vector_append = false;
    let mut vector_append_capacity = false;

    let mut trim = false;
    let mut replace = false;
    let mut casts = std::collections::BTreeSet::new();
    let mut array_copies = std::collections::BTreeSet::new();
    for (index, b) in ir.blocks.iter().enumerate() {
        if b.parameters.iter().any(|(_, ty)| !accepted(*ty)) {
            return Err(LoweringError::UnsupportedSignature);
        }
        for i in &b.instructions {
            // Inspect every result, including unused instructions and dead blocks.
            if !accepted(
                function
                    .value_type(BlockId(index), i.result)
                    .expect("validated result fact"),
            ) {
                return Err(LoweringError::UnsupportedOperation(i.result));
            }
            match i.operation {
                Operation::StaticByte { ref bytes, .. }
                    if static_bytes.contains_key(bytes.as_ref()) => {}
                Operation::Array { .. } => {}
                Operation::ArrayLength(array)
                | Operation::ArrayGet { array, .. }
                | Operation::ArraySetCopy { array, .. } => {
                    let ty = function
                        .value_type(BlockId(index), array)
                        .expect("validated array fact");
                    if !arrays::accepted(ty) {
                        return Err(LoweringError::UnsupportedOperation(i.result));
                    }
                    if matches!(i.operation, Operation::ArraySetCopy { .. }) {
                        array_copies.insert(arrays::length(ty));
                    }
                }
                Operation::Record { record, .. } if record.0 < records.len() => {}
                Operation::RecordField { .. } | Operation::RecordUpdate { .. }
                    if !records.is_empty() => {}
                Operation::Call { .. } if links.is_some() => {}
                Operation::HostCall { capability, .. }
                    if host_symbols.entries.contains_key(&capability.0) => {}
                ref op if copies.is_some() && record_storage::is_operation(op) => {}
                Operation::Literal(Value::Unit)
                | Operation::Literal(Value::Bool(_))
                | Operation::Literal(Value::UInt { .. })
                | Operation::Literal(Value::Str(_))
                | Operation::Copy(_)
                | Operation::Not(_) => {}
                Operation::EnumConstruct {
                    layout,
                    discriminant,
                } if enums
                    .get(layout.0)
                    .is_some_and(|layout| layout.discriminants.contains(&discriminant)) => {}
                Operation::EnumDiscriminant(value)
                    if function
                        .value_type(BlockId(index), value)
                        .is_some_and(|ty| matches!(ty, Type::Enum(id) if id.0 < enums.len())) => {}
                Operation::TextVectorLiteral(_) => {}
                Operation::VectorEmpty(element) if accepted(Type::Vector(element)) => {}
                Operation::VectorLiteral { element, .. }
                | Operation::VectorRepeat { element, .. }
                    if matches!(element, UInt::U8 | UInt::U32) => {}
                Operation::OptionalRecordNone(record) if accepted(Type::OptionalRecord(record)) => {
                }
                Operation::OptionalRecordSome(_) => {}
                Operation::OptionNone(payload) if accepted(Type::Option(payload)) => {}
                Operation::ScalarOptionIsSome(_)
                | Operation::OptionSome(_)
                | Operation::Result { .. } => {}
                Operation::WireVectorLength(_) | Operation::WireVectorIndex { .. }
                    if host_symbols.wire => {}
                Operation::VectorAppend { .. } => vector_append = true,
                Operation::VectorAppendWithCapacityTrap { .. } => vector_append_capacity = true,
                Operation::VectorLength(_)
                | Operation::VectorIndex { .. }
                | Operation::ByteSliceLength(_)
                | Operation::ByteSliceGet { .. }
                | Operation::StringFromStr(_)
                | Operation::StringAsStr(_)
                | Operation::StrStripSuffix { .. }
                | Operation::StrSplitOnce { .. }
                | Operation::StringAppendStr { .. }
                | Operation::StrStripPrefix { .. }
                | Operation::StrAsBytes(_)
                | Operation::StrChar { .. }
                | Operation::StrIsEmpty(_) => {}
                Operation::StrSearch { .. } if complete_unit => {}
                Operation::IntegerToString(_) if complete_unit => {}
                Operation::FormatDisplay(ref parts) if complete_unit && parts.len() <= 256 => {}
                Operation::ParseIntegerOr { .. } if decimal_parser.is_some() => {}
                Operation::StrTrim(_) => trim = true,
                Operation::StrReplace { .. } => replace = true,
                // Validated text equality is content equality; JS `===` on
                // well-formed strings agrees with Rust's UTF-8 `==`.
                Operation::Compare { ty, .. }
                    if accepted(ty)
                        && !matches!(
                            ty,
                            Type::ByteSlice
                                | Type::Vector(_)
                                | Type::OptionalRecord(_)
                                | Type::Option(_)
                                | Type::Result(_)
                                | Type::Enum(_)
                                | Type::RecordRef { .. }
                                | Type::External(_)
                        ) => {}
                Operation::Cast { value, target } => {
                    let Some(Type::UInt(source)) = function.value_type(BlockId(index), value)
                    else {
                        unreachable!("validated unsigned cast fact");
                    };
                    if let Some(kind) = unsigned::cast_kind(source, target, function.profile()) {
                        casts.insert(kind);
                    }
                }
                Operation::Binary {
                    ty: UInt::Usize,
                    overflow: Overflow::Checked,
                    ..
                } if complete_unit && function.profile() == core_ir::PointerWidth::Bits64 => {}
                Operation::Binary {
                    ty: ty @ (UInt::U32 | UInt::U8 | UInt::Usize),
                    op: op @ (Arithmetic::Add | Arithmetic::Sub),
                    overflow: Overflow::Checked,
                    ..
                } if complete_unit || ty == UInt::U32 => {
                    arithmetic.insert(word_kind(ty, op));
                }
                // Keep the standalone private-kernel interface on its original subset.
                Operation::Shift64 { .. }
                | Operation::Xor64 { .. }
                | Operation::Binary {
                    ty: UInt::U64,
                    op: Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul,
                    overflow: Overflow::Checked,
                    ..
                }
                | Operation::Binary {
                    ty: UInt::U64,
                    op: Arithmetic::Mul,
                    overflow: Overflow::Wrapping,
                    ..
                }
                | Operation::Binary {
                    ty: UInt::U32 | UInt::U8 | UInt::Usize,
                    op: Arithmetic::Mul | Arithmetic::Div | Arithmetic::Rem,
                    overflow: Overflow::Checked,
                    ..
                }
                | Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul,
                    overflow: Overflow::Wrapping,
                    ..
                }
                | Operation::CheckedU32 { .. }
                | Operation::Literal(Value::F64(_))
                | Operation::Literal(Value::I32(_))
                | Operation::Numeric(_)
                | Operation::Word32 { .. }
                    if complete_unit => {}
                _ => return Err(LoweringError::UnsupportedOperation(i.result)),
            }
        }
        if let Terminator::Trap(trap) = b.terminator
            && trap != core_ir::Trap::Explicit
            && !(trap == core_ir::Trap::IndexOutOfBounds
                && host_symbols.entries.values().any(|target| {
                    matches!(
                        target,
                        host_imports::Target::WordVector(
                            _,
                            core_ir::word_vectors::Effect::Length
                                | core_ir::word_vectors::Effect::Read
                                | core_ir::word_vectors::Effect::Remove
                                | core_ir::word_vectors::Effect::RemoveRow
                        )
                    )
                }))
        {
            return Err(LoweringError::UnsupportedControlFlow);
        }
    }

    if complete_unit
        && links.is_none()
        && let Some(bytes) = arrays::byte_lookup(function)
    {
        let entry = m.symbol("block")?;
        decls.push(arrays::lookup_body(m, &entry, bytes)?);
        return Ok(entry);
    }

    let mut long_helpers = BTreeMap::new();
    let mut arithmetic_helpers = words::ArithmeticHelpers::default();
    let mut usize64_helpers = unsigned::Usize64Helpers::default();
    let mut helpers = BTreeMap::new();
    for kind in arithmetic {
        if let Some(code) = shared.arithmetic.get(&kind) {
            helpers.insert(kind, code.clone());
            continue;
        }
        let f = match kind {
            unsigned::Checked::AddU8 => words::byte_sum(m, decls)?,
            _ => kind.declare(m, decls)?,
        };
        if cfg!(feature = "compact-control") {
            shared.arithmetic.insert(kind, f.clone());
        }
        helpers.insert(kind, f);
    }
    let replace_helper = if replace {
        Some(text::replace_helper(m, decls)?)
    } else {
        None
    };
    let trim_helper = if trim {
        if let Some(code) = &shared.trim {
            Some(code.clone())
        } else {
            let code = text::trim_helper(m, decls)?;
            if cfg!(feature = "compact-control") {
                shared.trim = Some(code.clone());
            }
            Some(code)
        }
    } else {
        None
    };
    let mut cast_helpers = BTreeMap::new();
    for kind in casts {
        let symbol = m.symbol("unsignedCast")?;
        decls.push(unsigned::cast_helper(m, &symbol, kind)?);
        cast_helpers.insert(kind, symbol);
    }
    let mut array_helpers = BTreeMap::new();
    for length in array_copies {
        let symbol = m.symbol("copyArray")?;
        decls.push(arrays::copy_helper(m, &symbol, length)?);
        array_helpers.insert(length, symbol);
    }

    let in_place = (vector_append || vector_append_capacity) && fresh_append::unique(function);
    let vector_append = if vector_append {
        let name = m.symbol("vectorAppend")?;
        decls.push(vector_append_helper(m, &name, false, in_place)?);
        Some(name)
    } else {
        None
    };
    let vector_append_capacity = if vector_append_capacity {
        if let Some(code) = shared.append_trapping.get(&in_place) {
            Some(code.clone())
        } else {
            let name = m.symbol("vectorAppendWithCapacityTrap")?;
            decls.push(vector_append_helper(m, &name, true, in_place)?);
            if cfg!(feature = "compact-control") {
                shared.append_trapping.insert(in_place, name.clone());
            }
            Some(name)
        }
    } else {
        None
    };
    // Keep the established forward-only output byte stable. Functions with a
    // backward edge use a local dispatch loop, never recursive block calls.
    let cyclic = ir.blocks.iter().enumerate().any(|(index, block)| {
        let backward = |edge: &core_ir::Edge| edge.target.0 <= index;
        match &block.terminator {
            Terminator::Jump(edge) => backward(edge),
            Terminator::Branch { yes, no, .. } => backward(yes) || backward(no),
            Terminator::MatchOptionalRecord { some, none, .. } => backward(some) || backward(none),
            Terminator::MatchResult { ok, err, .. } => backward(ok) || backward(err),
            _ => false,
        }
    });
    // Reusing an index proof changes the observable getter schedule.
    // Both loop emitters must follow the same requested public contract.
    let word_offsets = matches!(byte_reads, ByteReads::BoundedWords { .. });
    let byte_bounds = match byte_reads {
        ByteReads::ReuseGuard | ByteReads::BoundedWords { reuse_guard: true } => {
            Some(byte_bounds::BoundsReuse::new(function))
        }
        ByteReads::CompactLoop => Some(byte_bounds::BoundsReuse::loop_prefix(function)),
        ByteReads::CheckEveryRead | ByteReads::BoundedWords { reuse_guard: false } => None,
    };
    let mut reloop = None;
    let dispatch = if cyclic {
        let entry = match links {
            Some(links) => links.entry.clone(),
            None => m.symbol("kernel")?,
        };
        if let Some(header) = structured::header(function) {
            decls.push(structured::lower(
                m,
                function,
                header,
                &helpers,
                &entry,
                byte_bounds,
                word_offsets,
            )?);
            return Ok(entry);
        }
        let parameters = ir
            .parameters
            .iter()
            .map(|_| m.symbol("argument"))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(shape) = reloop::Shape::new(ir) {
            reloop = Some((entry, parameters, shape));
            None
        } else {
            Some((
                entry,
                parameters,
                m.symbol("state")?,
                dispatch::Incoming::new(m, ir)?,
            ))
        }
    } else {
        // Compact control also structures forward-only graphs with joins or
        // payload matches, which would otherwise call block functions.
        if reloop::needs_structure(ir)
            && let Some(shape) = reloop::Shape::new(ir)
        {
            let entry = match links {
                Some(links) => links.entry.clone(),
                None => m.symbol("kernel")?,
            };
            let parameters = ir
                .parameters
                .iter()
                .map(|_| m.symbol("argument"))
                .collect::<Result<Vec<_>, _>>()?;
            reloop = Some((entry, parameters, shape));
        }
        None
    };
    let mut emitter = match &reloop {
        Some((_, _, shape)) => Some(reloop::Emitter::new(m, shape, ir)?),
        None => None,
    };
    let mut plan = forward::Plan::new(m, ir, cyclic, links.is_some_and(|l| l.inline_forward))?;
    let mut dispatch_body = vec![];
    let mut blocks = BTreeMap::new();
    let order: Vec<usize> = match &reloop {
        Some((_, _, shape)) => shape.order.clone(),
        None => (0..ir.blocks.len()).rev().collect(),
    };

    for index in order {
        let block = &ir.blocks[index];
        let name = match (index, links) {
            _ if emitter.is_some() => None,
            (0, Some(links)) => Some(links.entry.clone()),
            _ => Some(m.symbol("block")?),
        };
        let mut vars = BTreeMap::new();
        let mut params = vec![];
        let mut body = vec![];
        if let (Some(e), Some((_, parameters, _))) = (&mut emitter, &reloop) {
            let symbols: Vec<Symbol> = if e.shape.slotted(index) {
                e.slots[index].clone()
            } else if index == 0 {
                parameters.clone()
            } else {
                let mut symbols = vec![];
                for arg in e.take_arguments(index) {
                    symbols.push(match arg {
                        reloop::Arg::Local(s) => s,
                        reloop::Arg::Eval(x) => {
                            let s = m.symbol("argument")?;
                            body.push(Stmt::constant(&s, x));
                            s
                        }
                    });
                }
                symbols
            };
            for (ordinal, (&(v, _), s)) in block.parameters.iter().zip(symbols).enumerate() {
                // Checked wire operands must be immutable bindings.
                let s = if e.is_mutable(&s)
                    && dispatch::checked_operand(block, ordinal, host_symbols)
                {
                    let copy = m.symbol("argument")?;
                    body.push(Stmt::constant(&copy, Expr::local(&s)));
                    copy
                } else {
                    s
                };
                vars.insert(v, s);
            }
        }
        for (ordinal, &(v, _)) in block.parameters.iter().enumerate() {
            if emitter.is_some() {
                break;
            }
            let p = if let Some((_, _, _, incoming)) = &dispatch {
                incoming.parameter(m, block, ordinal, host_symbols, &mut body)?
            } else {
                let p = plan.symbol(m, index, v, "argument")?;
                params.push(p.clone());
                p
            };
            vars.insert(v, p);
        }
        for (instruction_index, i) in block.instructions.iter().enumerate() {
            // Only reuse previously evaluated immutable bindings. An incoming
            // loop slot can be overwritten on an edge, so keep its snapshot.
            // Forward plans preassign names, and dispatch has mutable inputs.
            if cfg!(feature = "compact-aliases")
                && host_symbols.external
                && let Operation::Copy(src)
                | Operation::StringFromStr(src)
                | Operation::StringAsStr(src) = i.operation
                && matches!(
                    function.value_type(BlockId(index), src),
                    Some(
                        Type::Bool
                            | Type::UInt(_)
                            | Type::I32
                            | Type::F64
                            | Type::String
                            | Type::Str
                    )
                )
                && (emitter.as_ref().is_some_and(|e| !e.is_mutable(&vars[&src]))
                    || (!cyclic && ir.blocks.len() == 1))
            {
                vars.insert(i.result, vars[&src].clone());
                continue;
            }
            let result_name = |m: &mut ModuleBuilder| plan.symbol(m, index, i.result, "value");
            if let Operation::ByteSliceGet { slice, index: at } = i.operation
                && (word_offsets
                    || (cfg!(feature = "compact-control")
                        && widened_literal(&block.instructions[..instruction_index], at).is_some()))
                && !byte_bounds.as_ref().is_some_and(|b| {
                    if word_offsets {
                        b.for_word_get(index, instruction_index, slice, at)
                    } else {
                        b.for_get(index, instruction_index, slice, at)
                    }
                })
            {
                // Preserve one live length observation followed by the
                // original element read. Never repeat a dominating guard.
                let result = result_name(m)?;
                if cyclic {
                    byte_offsets::capture_read(
                        m,
                        &mut body,
                        &result,
                        &vars[&slice],
                        Expr::local(&vars[&at]),
                    )?;
                } else {
                    body.push(Stmt::checked_array_read(&result, &vars[&slice], &vars[&at]));
                }
                vars.insert(i.result, result);
                continue;
            }
            let checked_index = match &i.operation {
                Operation::VectorIndex { vector, index }
                | Operation::WireVectorIndex { vector, index } => Some((*vector, *index)),
                Operation::HostCall {
                    capability,
                    arguments,
                } if matches!(
                    host_symbols.entries.get(&capability.0),
                    Some(host_imports::Target::ExternalIndexRecord)
                ) =>
                {
                    Some((arguments[0], arguments[1]))
                }
                _ => None,
            };
            if let Some((vector, index)) = checked_index {
                let result = result_name(m)?;
                body.push(if matches!(i.operation, Operation::VectorIndex { .. }) {
                    Stmt::checked_array_read(&result, &vars[&vector], &vars[&index])
                } else {
                    host_symbols
                        .lengths
                        .index(&result, &vars[&vector], &vars[&index])
                });
                vars.insert(i.result, result);
                continue;
            }
            if let Operation::HostCall {
                capability,
                ref arguments,
            } = i.operation
                && let Some(host_imports::Target::ExternalRemove { first }) =
                    host_symbols.entries.get(&capability.0)
            {
                let index = if *first {
                    let zero = m.symbol("firstIndex")?;
                    body.push(Stmt::constant(&zero, Expr::number(0)?));
                    zero
                } else {
                    vars[&arguments[1]].clone()
                };
                let result = result_name(m)?;
                body.push(
                    host_symbols
                        .lengths
                        .remove(&result, &vars[&arguments[0]], &index),
                );
                vars.insert(i.result, result);
                continue;
            }
            let record_layout = |value| {
                let Some(Type::Record(id)) = function.value_type(BlockId(index), value) else {
                    unreachable!("validated record fact");
                };
                &records[id.0]
            };
            let array_length = |value| {
                arrays::length(
                    function
                        .value_type(BlockId(index), value)
                        .expect("validated array fact"),
                )
            };
            let expr = match i.operation {
                ref op if record_storage::is_operation(op) => record_storage::lower(
                    op,
                    function,
                    BlockId(index),
                    &vars,
                    records,
                    copies.expect("storage admitted only in closed units"),
                    &mut body,
                )?,
                Operation::Array { ref values, .. } => {
                    Expr::record(values.iter().map(|v| Expr::local(&vars[v])).collect())
                }
                Operation::StaticByte { ref bytes, index } => {
                    let token = m.numeric_index("index")?;
                    body.push(Stmt::checked_index(
                        &token,
                        Expr::local(&vars[&index]),
                        u32::try_from(bytes.len()).expect("validated static byte length"),
                    ));
                    Expr::indexed_read(&static_bytes[bytes.as_ref()], &token)
                }
                Operation::ArrayLength(array) => Expr::number(u64::from(array_length(array)))?,
                Operation::ArrayGet { array, index } => {
                    if cfg!(feature = "compact-control")
                        && let Some(slot) =
                            fresh_word_slot(&block.instructions[..instruction_index], array, index)
                    {
                        Expr::record_field(Expr::local(&vars[&array]), slot)?
                    } else {
                        let token = m.numeric_index("index")?;
                        body.push(Stmt::checked_index(
                            &token,
                            Expr::local(&vars[&index]),
                            array_length(array),
                        ));
                        Expr::indexed_read(&vars[&array], &token)
                    }
                }
                Operation::ArraySetCopy {
                    array,
                    index,
                    value,
                } => {
                    let length = array_length(array);
                    let token = m.numeric_index("index")?;
                    // The bounds trap must precede copying/allocation, even for an unused result.
                    body.push(Stmt::checked_index(
                        &token,
                        Expr::local(&vars[&index]),
                        length,
                    ));
                    let fresh = m.symbol("arrayCopy")?;
                    body.push(Stmt::constant(
                        &fresh,
                        Expr::call(
                            Expr::local(&array_helpers[&length]),
                            vec![Expr::local(&vars[&array])],
                        ),
                    ));
                    body.push(Stmt::indexed_write(
                        &fresh,
                        &token,
                        Expr::local(&vars[&value]),
                    ));
                    Expr::local(&fresh)
                }
                Operation::Record { ref fields, .. } => {
                    Expr::record(fields.iter().map(|v| Expr::local(&vars[v])).collect())
                }
                Operation::RecordField { record, field } => {
                    Expr::record_field(Expr::local(&vars[&record]), field)?
                }
                Operation::RecordUpdate {
                    record,
                    field,
                    value,
                } => Expr::record(
                    record_layout(record)
                        .fields
                        .iter()
                        .enumerate()
                        .map(|(index, _)| {
                            if index == field {
                                Ok(Expr::local(&vars[&value]))
                            } else {
                                Expr::record_field(Expr::local(&vars[&record]), index)
                            }
                        })
                        .collect::<Result<Vec<_>, BuildError>>()?,
                ),
                Operation::Call {
                    function,
                    ref arguments,
                } => {
                    let links = links.expect("calls admitted only in a closed unit");
                    Expr::call(
                        Expr::local(&links.entries[function.0]),
                        arguments.iter().map(|v| Expr::local(&vars[v])).collect(),
                    )
                }
                Operation::HostCall {
                    capability,
                    ref arguments,
                } => match &host_symbols.entries[&capability.0] {
                    host_imports::Target::RegisterEvent {
                        host,
                        handler,
                        decode,
                        ..
                    } => Expr::call(
                        Expr::local(decode),
                        vec![Expr::call(Expr::local(host), vec![Expr::local(handler)])],
                    ),
                    host_imports::Target::Import(symbol)
                    | host_imports::Target::LivePayload(symbol)
                    | host_imports::Target::WordVector(symbol, _) => Expr::call(
                        Expr::local(symbol),
                        arguments
                            .iter()
                            .map(|value| Expr::local(&vars[value]))
                            .collect(),
                    ),
                    host_imports::Target::CheckedResultImport { host, decode } => Expr::call(
                        Expr::local(decode),
                        vec![Expr::call(
                            Expr::local(host),
                            arguments
                                .iter()
                                .map(|value| Expr::local(&vars[value]))
                                .collect(),
                        )],
                    ),
                    host_imports::Target::OwnedRecordImport(symbol) => Expr::call(
                        Expr::local(symbol),
                        arguments
                            .iter()
                            .map(|value| {
                                let local = Expr::local(&vars[value]);
                                match function.value_type(BlockId(index), *value) {
                                    Some(Type::Record(record)) => Expr::call(
                                        Expr::local(&record_objects[record.0]),
                                        vec![local],
                                    ),
                                    _ => local,
                                }
                            })
                            .collect(),
                    ),
                    host_imports::Target::Field(field) => {
                        Expr::schema_field_read(&vars[&arguments[0]], field)
                    }
                    host_imports::Target::GuardedField(field, ty) => {
                        // Read once, then validate that local before using it as
                        // typed data. Never reread a getter during this check.
                        let input = m.symbol("observed")?;
                        body.push(Stmt::constant(
                            &input,
                            Expr::schema_field_read(&vars[&arguments[0]], field),
                        ));
                        if matches!(
                            ty,
                            Type::WireVector(_) | Type::External(ExternalType::Vector { .. })
                        ) {
                            body.push(Stmt::check_rust_value(Expr::is_array(Expr::local(&input))));
                            Expr::local(&input)
                        } else if matches!(ty, Type::I32 | Type::F64) {
                            let guard = if *ty == Type::I32 {
                                js_tooling::SchemaType::I32
                            } else {
                                js_tooling::SchemaType::F64
                            };
                            body.push(Stmt::check_rust_value(guard.predicate(&input)));
                            Expr::local(&input)
                        } else {
                            detached::scalar(&mut body, &input, *ty)?
                        }
                    }
                    host_imports::Target::ObserveOwnedState(record) => Expr::call(
                        Expr::local(&record_objects[record.0]),
                        vec![Expr::local(&vars[&arguments[0]])],
                    ),
                    host_imports::Target::ExternalShareRecord => Expr::local(&vars[&arguments[0]]),
                    host_imports::Target::ExternalLengthPositive(length) => Expr::binary(
                        Binary::Less,
                        Expr::number(0)?,
                        host_symbols
                            .lengths
                            .check(Expr::schema_field_read(&vars[&arguments[0]], length)),
                    ),
                    host_imports::Target::ExternalIndexBelowLength(length) => Expr::binary(
                        Binary::Less,
                        Expr::local(&vars[&arguments[1]]),
                        host_symbols
                            .lengths
                            .check(Expr::schema_field_read(&vars[&arguments[0]], length)),
                    ),
                    host_imports::Target::ExternalCheckedField { field, host } => Expr::call(
                        Expr::local(host),
                        vec![Expr::schema_field_read(&vars[&arguments[0]], field)],
                    ),
                    host_imports::Target::ExternalOptionalIsNull => Expr::binary(
                        Binary::Equal,
                        Expr::local(&vars[&arguments[0]]),
                        Expr::null(),
                    ),
                    host_imports::Target::ExternalStrictEqual => Expr::binary(
                        Binary::Equal,
                        Expr::local(&vars[&arguments[0]]),
                        Expr::local(&vars[&arguments[1]]),
                    ),
                    host_imports::Target::ExternalCompareObserved(op) => Expr::binary(
                        comparison(*op),
                        Expr::local(&vars[&arguments[0]]),
                        Expr::local(&vars[&arguments[1]]),
                    ),
                    host_imports::Target::ExternalTruthy => {
                        Expr::logical_not(Expr::logical_not(Expr::local(&vars[&arguments[0]])))
                    }
                    host_imports::Target::ExternalU32CheckedAdd => {
                        // This reproduces the existing JavaScript scalar
                        // helper on a late external value. It cannot grant a
                        // typed u32 fact about the observed value or result.
                        let sum = m.symbol("checkedSum")?;
                        body.push(Stmt::constant(
                            &sum,
                            Expr::binary(
                                Binary::Add,
                                Expr::local(&vars[&arguments[0]]),
                                Expr::local(&vars[&arguments[1]]),
                            ),
                        ));
                        body.push(Stmt::if_else(
                            Expr::binary(
                                Binary::Greater,
                                Expr::local(&sum),
                                Expr::number(u64::from(u32::MAX))?,
                            ),
                            vec![Stmt::rust_panic()],
                            vec![],
                        ));
                        Expr::local(&sum)
                    }
                    host_imports::Target::ExternalU32Write(field) => {
                        body.push(Stmt::schema_field_write(
                            &vars[&arguments[0]],
                            field,
                            Expr::local(&vars[&arguments[1]]),
                        ));
                        Expr::unit()
                    }
                    host_imports::Target::ExternalDataWrite { field, optional } => {
                        let record = &vars[&arguments[0]];
                        let value = Expr::local(&vars[&arguments[1]]);
                        if *optional {
                            let absent = Expr::binary(Binary::Equal, value, Expr::null());
                            let payload = m.admit_schema_field("value");
                            body.push(Stmt::if_else(
                                absent,
                                vec![Stmt::schema_field_write(record, field, Expr::null())],
                                vec![Stmt::schema_field_write(
                                    record,
                                    field,
                                    Expr::object(vec![(
                                        "value".into(),
                                        Expr::schema_field_read(&vars[&arguments[1]], &payload),
                                    )])?,
                                )],
                            ));
                        } else {
                            body.push(Stmt::schema_field_write(record, field, value));
                        }
                        Expr::unit()
                    }
                    host_imports::Target::ExternalAppendRecord(fields) => {
                        let element = m.symbol("appendElement")?;
                        let properties = fields
                            .iter()
                            .zip(&arguments[1..])
                            .map(|(name, value)| (name.clone(), Expr::local(&vars[value])))
                            .collect();
                        body.push(Stmt::constant(&element, Expr::object(properties)?));
                        body.push(Stmt::expression(Expr::array_push_one(
                            &vars[&arguments[0]],
                            Expr::local(&element),
                        )));
                        Expr::unit()
                    }
                    host_imports::Target::ExternalEmptyDetachedVector => Expr::record(vec![]),
                    host_imports::Target::OwnDetachedRecord(record) => detached::own(
                        m,
                        &mut body,
                        records,
                        enums,
                        *record,
                        arguments.iter().map(|id| &vars[id]),
                    )?,
                    host_imports::Target::ExternalCheckedRecord { fields, host } => {
                        let properties = fields
                            .iter()
                            .zip(&arguments[1..])
                            .map(|(name, value)| (name.clone(), Expr::local(&vars[value])))
                            .collect();
                        Expr::call(
                            Expr::local(host),
                            vec![Expr::local(&vars[&arguments[0]]), Expr::object(properties)?],
                        )
                    }
                    host_imports::Target::ExternalRemove { .. }
                    | host_imports::Target::ExternalIndexRecord => {
                        unreachable!(
                            "checked external indexing emits an ordered statement sequence"
                        )
                    }
                },
                Operation::EnumConstruct { discriminant, .. } => {
                    Expr::number(u64::from(discriminant))?
                }
                Operation::EnumDiscriminant(value) => Expr::local(&vars[&value]),
                Operation::TextVectorLiteral(ref values) => {
                    Expr::record(values.iter().map(|s| Expr::string(s.as_ref())).collect())
                }
                Operation::VectorEmpty(_) => Expr::record(vec![]),
                Operation::VectorLiteral { ref values, .. } => {
                    Expr::record(values.iter().map(|v| Expr::local(&vars[v])).collect())
                }
                Operation::VectorRepeat { value, count, .. } => {
                    Expr::array_repeat(m, Expr::local(&vars[&value]), Expr::local(&vars[&count]))?
                }
                // A private record is always a dense array. `void 0` is
                // disjoint from that representation and requires no global.
                Operation::OptionalRecordNone(_) => Expr::unit(),
                Operation::OptionalRecordSome(value) => Expr::local(&vars[&value]),
                // A private Result is [isOk, payload]. Only its selected edge
                // receives the payload, with the Core type for that branch.
                Operation::Result { arm, payload, .. } => Expr::record(vec![
                    Expr::boolean(arm == core_ir::ResultArm::Ok),
                    Expr::local(&vars[&payload]),
                ]),
                // The default emitter's Option layout: exact null, or a fresh
                // wrapper whose own `value` is the payload.
                Operation::ScalarOptionIsSome(id) => Expr::logical_not(Expr::is_null(&vars[&id])),
                Operation::OptionNone(_) => Expr::null(),
                Operation::OptionSome(value) => {
                    Expr::object(vec![("value".into(), Expr::local(&vars[&value]))])?
                }
                Operation::Literal(Value::Unit) => Expr::unit(),
                Operation::Literal(Value::UInt { ty, value }) => unsigned::literal(ty, value)?,
                Operation::Literal(Value::F64(bits)) => Expr::f64_bits(bits),
                Operation::Literal(Value::I32(n)) => Expr::i32(n),
                Operation::Numeric(op) => numeric::lower(
                    m,
                    op,
                    function
                        .value_type(BlockId(index), i.result)
                        .expect("validated numeric result"),
                    &vars,
                    &mut body,
                )?,
                Operation::Literal(Value::Bool(b)) => Expr::boolean(b),
                Operation::Literal(Value::Str(ref value)) => Expr::string(value.as_ref()),
                Operation::Copy(v) | Operation::StringFromStr(v) | Operation::StringAsStr(v) => {
                    Expr::local(&vars[&v])
                }
                // Both admitted widths display as exact decimal integers;
                // neither can trigger JS exponential notation.
                Operation::IntegerToString(value) => {
                    Expr::binary(Binary::Add, Expr::string(""), Expr::local(&vars[&value]))
                }
                Operation::FormatDisplay(ref parts) => {
                    // Ensure even adjacent numeric placeholders start a string.
                    // Every later operand is an evaluated, checked primitive.
                    let mut rest = parts.as_slice();
                    let first = if let [core_ir::DisplayPart::Text(text), tail @ ..] = rest {
                        rest = tail;
                        Expr::string(text)
                    } else {
                        Expr::string("")
                    };
                    rest.iter().fold(first, |prefix, part| {
                        let next = match part {
                            core_ir::DisplayPart::Text(text) => Expr::string(text),
                            core_ir::DisplayPart::Argument(id) => Expr::local(&vars[id]),
                        };
                        Expr::binary(Binary::Add, prefix, next)
                    })
                }
                Operation::ParseIntegerOr { text, fallback } => {
                    let [parse, parsed_or] = decimal_parser.expect("checked decimal parser");
                    let signed = function.value_type(BlockId(index), fallback) == Some(Type::I32);
                    let parsed = m.symbol("parsed")?;
                    body.push(Stmt::constant(
                        &parsed,
                        Expr::call(
                            Expr::local(parse),
                            vec![Expr::local(&vars[&text]), Expr::boolean(signed)],
                        ),
                    ));
                    Expr::call(
                        Expr::local(parsed_or),
                        vec![Expr::local(&parsed), Expr::local(&vars[&fallback])],
                    )
                }
                Operation::StrTrim(value) => Expr::call(
                    Expr::local(trim_helper.as_ref().expect("trim helper required")),
                    vec![Expr::local(&vars[&value])],
                ),
                Operation::StrReplace {
                    text,
                    pattern,
                    replacement,
                } => Expr::call(
                    Expr::local(
                        replace_helper
                            .as_ref()
                            .expect("admitted literal replacement"),
                    ),
                    vec![
                        Expr::local(&vars[&text]),
                        Expr::local(&vars[&pattern]),
                        Expr::local(&vars[&replacement]),
                    ],
                ),
                Operation::StringAppendStr { owned, view } => Expr::binary(
                    Binary::Add,
                    Expr::local(&vars[&owned]),
                    Expr::local(&vars[&view]),
                ),
                Operation::StrSplitOnce {
                    text, delimiter, ..
                } => {
                    let text = &vars[&text];
                    let delimiter = &vars[&delimiter];
                    let found = m.symbol("firstMatch")?;
                    body.push(Stmt::constant(&found, Expr::text_index_of(text, delimiter)));
                    Expr::conditional(
                        Expr::binary(Binary::Less, Expr::local(&found), Expr::number(0)?),
                        Expr::unit(),
                        Expr::record(vec![
                            Expr::text_before_match(text, &found),
                            Expr::text_after_match(text, &found, delimiter),
                        ]),
                    )
                }
                Operation::StrStripSuffix { text, suffix } => {
                    let text = &vars[&text];
                    let suffix = &vars[&suffix];
                    Expr::conditional(
                        Expr::text_ends_with(text, suffix),
                        Expr::object(vec![(
                            "value".into(),
                            Expr::text_before_suffix(text, suffix),
                        )])?,
                        Expr::null(),
                    )
                }
                Operation::StrStripPrefix { text, prefix } => {
                    // Both strings are admitted scalar sequences. A literal
                    // match therefore ends on a code point boundary. Measure
                    // and slice the matching prefix in UTF-16 units.
                    let text = &vars[&text];
                    let prefix = &vars[&prefix];
                    Expr::conditional(
                        Expr::text_starts_with(text, prefix),
                        Expr::object(vec![(
                            "value".into(),
                            Expr::text_after_prefix(text, prefix),
                        )])?,
                        Expr::null(),
                    )
                }
                Operation::StrSearch { kind, text, needle } => {
                    // A well-formed pattern cannot start inside the UTF-16
                    // encoding of another scalar. No byte index escapes.
                    let (text, needle) = (&vars[&text], &vars[&needle]);
                    match kind {
                        core_ir::TextSearch::Contains => Expr::binary(
                            Binary::GreaterEqual,
                            Expr::text_index_of(text, needle),
                            Expr::i32(0),
                        ),
                        core_ir::TextSearch::StartsWith => Expr::text_starts_with(text, needle),
                        core_ir::TextSearch::EndsWith => Expr::text_ends_with(text, needle),
                    }
                }
                Operation::StrIsEmpty(value) => {
                    Expr::binary(Binary::Equal, Expr::local(&vars[&value]), Expr::string(""))
                }
                Operation::StrAsBytes(value) => Expr::str_as_bytes(&vars[&value]),
                Operation::StrChar { view, part } => match part {
                    core_ir::CharPart::CodePoint => Expr::text_first_point(&vars[&view]),
                    core_ir::CharPart::Only => {
                        let text = &vars[&view];
                        let one = Expr::logical_and(
                            Expr::binary(Binary::NotEqual, Expr::local(text), Expr::string("")),
                            Expr::binary(
                                Binary::Equal,
                                Expr::text_scalar_slice(text, false),
                                Expr::local(text),
                            ),
                        );
                        body.push(Stmt::check_rust_value(one));
                        Expr::text_first_point(text)
                    }
                    core_ir::CharPart::First => Expr::text_scalar_slice(&vars[&view], false),
                    core_ir::CharPart::Rest => Expr::text_scalar_slice(&vars[&view], true),
                },
                Operation::VectorLength(vector) => Expr::byte_slice_length(&vars[&vector]),
                Operation::WireVectorLength(vector) => host_symbols.lengths.read(&vars[&vector]),
                Operation::VectorAppend { vector, value } => Expr::call(
                    Expr::local(vector_append.as_ref().expect("admitted vector append")),
                    vec![Expr::local(&vars[&vector]), Expr::local(&vars[&value])],
                ),
                Operation::VectorAppendWithCapacityTrap { vector, value } => Expr::call(
                    Expr::local(
                        vector_append_capacity
                            .as_ref()
                            .expect("admitted capacity append"),
                    ),
                    vec![Expr::local(&vars[&vector]), Expr::local(&vars[&value])],
                ),
                Operation::ByteSliceLength(slice) => Expr::byte_slice_length(&vars[&slice]),
                Operation::ByteSliceGet {
                    slice,
                    index: byte_index,
                } => {
                    let checked = m.numeric_index("byteIndex")?;
                    // SSA symbols are not rebound between this full-width check
                    // and its adjacent read. NumericIndex proves no view shape.
                    if byte_bounds
                        .as_ref()
                        .is_some_and(|b| b.for_get(index, instruction_index, slice, byte_index))
                    {
                        // Proven true index<len, len<=u32::MAX. The existing
                        // opaque token still checks the full input before any
                        // BigInt conversion. No additional .length observation.
                        body.push(Stmt::checked_index(
                            &checked,
                            Expr::local(&vars[&byte_index]),
                            u32::MAX,
                        ));
                    } else {
                        body.push(Stmt::checked_byte_index(
                            &checked,
                            &vars[&slice],
                            Expr::local(&vars[&byte_index]),
                        ));
                    }
                    Expr::indexed_read(&vars[&slice], &checked)
                }

                Operation::Cast { value, target } => {
                    let Some(Type::UInt(source)) = function.value_type(BlockId(index), value)
                    else {
                        unreachable!("validated unsigned cast fact");
                    };
                    match unsigned::cast_kind(source, target, function.profile()) {
                        None => Expr::local(&vars[&value]),
                        Some(kind) => Expr::call(
                            Expr::local(&cast_helpers[&kind]),
                            vec![Expr::local(&vars[&value])],
                        ),
                    }
                }
                Operation::Not(v) => {
                    Expr::binary(Binary::Equal, Expr::local(&vars[&v]), Expr::boolean(false))
                }
                Operation::Compare {
                    op, left, right, ..
                } => Expr::binary(
                    comparison(op),
                    Expr::local(&vars[&left]),
                    Expr::local(&vars[&right]),
                ),
                Operation::Binary {
                    ty: UInt::U64,
                    op,
                    left,
                    right,
                    overflow: Overflow::Checked,
                } => {
                    let op = match op {
                        Arithmetic::Add => longs::Op::Add,
                        Arithmetic::Sub => longs::Op::Sub,
                        Arithmetic::Mul => longs::Op::Mul,
                        _ => unreachable!("unsupported u64 arithmetic rejected in preflight"),
                    };
                    op.call(m, decls, &mut long_helpers, &vars[&left], &vars[&right])?
                }
                Operation::Binary {
                    ty: UInt::U64,
                    op: Arithmetic::Mul,
                    overflow: Overflow::Wrapping,
                    left,
                    right,
                } => Expr::binary(
                    Binary::Rem,
                    Expr::binary(
                        Binary::Mul,
                        Expr::local(&vars[&left]),
                        Expr::local(&vars[&right]),
                    ),
                    Expr::bigint(1u128 << 64),
                ),
                Operation::Xor64 { left, right } => Expr::binary(
                    Binary::BitXor,
                    Expr::local(&vars[&left]),
                    Expr::local(&vars[&right]),
                ),
                Operation::Shift64 {
                    direction,
                    left,
                    right,
                } => longs::Op::Shift(direction).call(
                    m,
                    decls,
                    &mut long_helpers,
                    &vars[&left],
                    &vars[&right],
                )?,
                Operation::CheckedU32 { op, left, right } => {
                    words::checked(m, op, &vars[&left], &vars[&right], &mut body)?
                }
                Operation::Binary {
                    ty: UInt::U32,
                    overflow: Overflow::Wrapping,
                    op,
                    left,
                    right,
                } => words::wrapping(op, &vars[&left], &vars[&right])?,
                Operation::Word32 { op, left, right } => {
                    words::bitwise(op, &vars[&left], &vars[&right], &mut body)?
                }
                Operation::Binary {
                    ty: UInt::Usize,
                    op,
                    left,
                    right,
                    ..
                } if function.profile() == core_ir::PointerWidth::Bits64 => {
                    usize64_helpers.call(m, decls, op, &vars[&left], &vars[&right])?
                }
                Operation::Binary {
                    op: op @ (Arithmetic::Mul | Arithmetic::Div | Arithmetic::Rem),
                    left,
                    right,
                    ..
                } => arithmetic_helpers.call(m, decls, op, &vars[&left], &vars[&right])?,
                Operation::Binary {
                    ty,
                    op: op @ (Arithmetic::Add | Arithmetic::Sub),
                    left,
                    right,
                    ..
                } => Expr::call(
                    Expr::local(&helpers[&word_kind(ty, op)]),
                    vec![Expr::local(&vars[&left]), Expr::local(&vars[&right])],
                ),
                _ => unreachable!("admitted scalar operation"),
            };
            let v = result_name(m)?;
            body.push(Stmt::constant(&v, expr));
            // A byte product fits u32. Check its narrower bound immediately
            // after the shared checked word helper and before any use.
            if matches!(
                i.operation,
                Operation::Binary {
                    ty: UInt::U8,
                    op: Arithmetic::Mul,
                    ..
                }
            ) {
                words::check_byte(&v, &mut body)?;
            }
            vars.insert(i.result, v);
        }
        let arguments = |edge: &core_ir::Edge, payload: Option<ValueId>| {
            payload
                .into_iter()
                .map(|value| {
                    let local = &vars[&value];
                    match function.value_type(BlockId(index), value) {
                        Some(ty @ (Type::OptionalWireRecord(_) | Type::Option(_))) => {
                            let field = m.admit_schema_field("value");
                            let read = Expr::schema_field_read(local, &field);
                            match live_checks.iter().find(|(p, _)| ty == Type::Option(*p)) {
                                Some((_, check)) => Expr::call(Expr::local(check), vec![read]),
                                None => read,
                            }
                        }
                        Some(Type::Result(_)) => Expr::record_field(Expr::local(local), 1)
                            .expect("fixed Result payload index"),
                        _ => Expr::local(local),
                    }
                })
                .chain(edge.arguments.iter().map(|value| Expr::local(&vars[value])))
                .collect()
        };
        let has_payload = |option| {
            Expr::binary(
                Binary::NotEqual,
                Expr::local(&vars[&option]),
                if matches!(
                    function.value_type(BlockId(index), option),
                    Some(Type::OptionalWireRecord(_) | Type::Option(_))
                ) {
                    Expr::null()
                } else {
                    Expr::unit()
                },
            )
        };
        if let Some(e) = &mut emitter {
            let out = |edge: &core_ir::Edge, payload: Option<ValueId>| {
                let lead = usize::from(payload.is_some());
                let evaluated: Vec<Expr> = arguments(edge, payload);
                let mut args: Vec<reloop::Arg> = evaluated
                    .into_iter()
                    .take(lead)
                    .map(reloop::Arg::Eval)
                    .collect();
                args.extend(
                    edge.arguments
                        .iter()
                        .map(|v| reloop::Arg::Local(vars[v].clone())),
                );
                reloop::Out {
                    target: edge.target.0,
                    args,
                }
            };
            let exit = match &block.terminator {
                Terminator::Return(v) => reloop::Exit::Done(Stmt::return_(Expr::local(&vars[v]))),
                Terminator::Jump(edge) => reloop::Exit::Jump(out(edge, None)),
                Terminator::Branch { condition, yes, no } => reloop::Exit::Branch(
                    Expr::local(&vars[condition]),
                    out(yes, None),
                    out(no, None),
                ),
                Terminator::MatchOptionalRecord { option, some, none } => reloop::Exit::Branch(
                    has_payload(*option),
                    out(some, Some(*option)),
                    out(none, None),
                ),
                Terminator::MatchResult { result, ok, err } => reloop::Exit::Branch(
                    Expr::record_field(Expr::local(&vars[result]), 0)?,
                    out(ok, Some(*result)),
                    out(err, Some(*result)),
                ),
                Terminator::Trap(core_ir::Trap::Explicit | core_ir::Trap::IndexOutOfBounds) => {
                    reloop::Exit::Done(Stmt::rust_panic())
                }
                _ => unreachable!("unsupported trap refused"),
            };
            e.bodies[index] = Some(body);
            e.exits[index] = Some(exit);
            continue;
        }
        if let Some((_, _, state, incoming)) = &dispatch {
            let transfer = |edge: &core_ir::Edge, payload| -> Result<Vec<Stmt>, BuildError> {
                let mut moves = incoming.transfer(block, edge, arguments(edge, payload));
                moves.push(Stmt::assign(state, Expr::number(edge.target.0 as u64)?));
                moves.push(Stmt::continue_());
                Ok(moves)
            };
            match &block.terminator {
                Terminator::Return(value) => body.push(Stmt::return_(Expr::local(&vars[value]))),
                Terminator::Jump(edge) => body.extend(transfer(edge, None)?),
                Terminator::Branch { condition, yes, no } => body.push(Stmt::if_else(
                    Expr::local(&vars[condition]),
                    transfer(yes, None)?,
                    transfer(no, None)?,
                )),
                Terminator::MatchOptionalRecord { option, some, none } => body.push(Stmt::if_else(
                    has_payload(*option),
                    transfer(some, Some(*option))?,
                    transfer(none, None)?,
                )),
                Terminator::MatchResult { result, ok, err } => body.push(Stmt::if_else(
                    Expr::record_field(Expr::local(&vars[result]), 0)?,
                    transfer(ok, Some(*result))?,
                    transfer(err, Some(*result))?,
                )),
                Terminator::Trap(core_ir::Trap::Explicit | core_ir::Trap::IndexOutOfBounds) => {
                    body.push(Stmt::rust_panic())
                }
                _ => unreachable!("unsupported trap refused"),
            }
            dispatch_body.push(Stmt::if_else(
                Expr::binary(
                    Binary::Equal,
                    Expr::local(state),
                    Expr::number(index as u64)?,
                ),
                body,
                vec![],
            ));
            continue;
        }
        let mut edge = |edge: &core_ir::Edge, payload: Option<ValueId>| {
            if let Some(body) = plan.bodies.remove(&edge.target.0) {
                debug_assert!(payload.is_none());
                return body;
            }
            vec![Stmt::return_(Expr::call(
                Expr::local(&blocks[&edge.target.0]),
                arguments(edge, payload),
            ))]
        };
        match &block.terminator {
            Terminator::Return(v) => body.push(Stmt::return_(Expr::local(&vars[v]))),
            Terminator::Jump(e) => body.extend(edge(e, None)),
            Terminator::Branch { condition, yes, no } => body.push(Stmt::if_else(
                Expr::local(&vars[condition]),
                edge(yes, None),
                edge(no, None),
            )),
            Terminator::MatchOptionalRecord { option, some, none } => body.push(Stmt::if_else(
                has_payload(*option),
                edge(some, Some(*option)),
                edge(none, None),
            )),
            Terminator::MatchResult { result, ok, err } => body.push(Stmt::if_else(
                Expr::record_field(Expr::local(&vars[result]), 0)?,
                edge(ok, Some(*result)),
                edge(err, Some(*result)),
            )),
            Terminator::Trap(core_ir::Trap::Explicit | core_ir::Trap::IndexOutOfBounds) => {
                body.push(Stmt::rust_panic())
            }
            _ => unreachable!("unsupported trap refused"),
        }
        if plan.inline(index) {
            plan.bodies.insert(index, body);
            continue;
        }
        let name = name.expect("named block function");
        decls.push(Stmt::function(&name, params, body));
        blocks.insert(index, name);
    }
    if let (Some(mut e), Some((entry, parameters, _))) = (emitter, &reloop) {
        let body = e.function_body(m, parameters)?;
        decls.push(Stmt::function(entry, parameters.clone(), body));
        return Ok(entry.clone());
    }
    if let Some((entry, parameters, state, incoming)) = dispatch {
        dispatch_body.push(Stmt::rust_panic());
        let mut body = vec![Stmt::mutable(&state, Expr::number(0)?)];
        incoming.initialize(&parameters, &mut body);
        body.push(Stmt::while_(Expr::boolean(true), dispatch_body));
        decls.push(Stmt::function(&entry, parameters, body));
        Ok(entry)
    } else {
        Ok(blocks.remove(&0).expect("validated entry block"))
    }
}

/// Option payloads with a JS representation here. Nominal IDs must exist.
fn option_payload(payload: OptionPayload, records: usize, enums: usize) -> bool {
    match payload {
        OptionPayload::UInt(UInt::U64) => false,
        OptionPayload::Record(id) => id.0 < records,
        OptionPayload::Enum(id) => id.0 < enums,
        OptionPayload::Unit
        | OptionPayload::I32
        | OptionPayload::F64
        | OptionPayload::Bool
        | OptionPayload::UInt(_)
        | OptionPayload::Str
        | OptionPayload::String
        | OptionPayload::OptionalString => true,
    }
}

// Validated private values only: primitive/enum representations are already
// canonical. This is output conversion, never public-input admission.
fn return_expression(
    ty: Type,
    value: Expr,
    records: &[Symbol],
    vectors: &[(VectorElement, Symbol)],
    options: &[(OptionPayload, Symbol)],
) -> Expr {
    let converter = match ty {
        Type::Record(id) => Some(&records[id.0]),
        Type::Option(payload) => Some(
            &options
                .iter()
                .find(|(kind, _)| *kind == payload)
                .expect("collected option return codec")
                .1,
        ),
        Type::Vector(element) => Some(
            &vectors
                .iter()
                .find(|(kind, _)| *kind == element)
                .expect("collected vector return codec")
                .1,
        ),
        _ => None,
    };
    match converter {
        Some(converter) => Expr::call(Expr::local(converter), vec![value]),
        None => value,
    }
}

/// Build an entire scalar ES module in one owned AST/symbol context.
/// Frontends supply only validated Core functions, exports and boundary policy.
pub fn lower_unit(unit: &core_ir::CompilationUnit) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_host_imports(unit, &[])
}

/// Lower primitive calls to authorized ESM exports that already enforce their
/// declared boundary. Calls occur in Core order and propagate host exceptions.
/// Structural wire adapters require a separate lowering.
pub fn lower_unit_with_host_imports(
    unit: &core_ir::CompilationUnit,
    imports: &[HostImport<'_>],
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_checked_host_targets(unit, imports, &[], None)
}

#[derive(Clone, Copy)]
pub enum ByteReads {
    /// The existing Core interface discharges provable index bounds.
    ReuseGuard,
    /// The compact bindings mode only omits a separate check in a simple loop prefix.
    CompactLoop,
    /// Public indexing observes length regardless of a previous comparison.
    CheckEveryRead,
    /// Prove each index comes from a u32. Ordinary reads still observe
    /// length. Only reuse_guard permits suppressing a redundant getter.
    BoundedWords { reuse_guard: bool },
}

fn checked_byte_offsets(unit: &core_ir::CompilationUnit) -> bool {
    unit.boundary() == core_ir::Boundary::CheckedRustScalars
        && unit.host_capabilities().is_empty()
        && unit.external_abi().is_none()
        && unit.functions().iter().all(byte_offsets::checked)
}

/// Select the direct array guard only when every offset has a checked u32
/// origin. Keep the length observation at each read, even after a prior test.
pub fn bounded_byte_reads(unit: &core_ir::CompilationUnit) -> Option<ByteReads> {
    let reads_bytes = unit.functions().iter().any(|f| {
        f.ir().blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|i| matches!(i.operation, Operation::ByteSliceGet { .. }))
        })
    });
    (reads_bytes && checked_byte_offsets(unit))
        .then_some(ByteReads::BoundedWords { reuse_guard: false })
}

/// Set the byte observation policy of a checked unhosted scalar unit.
/// The guard may have proved the bound, but its getter can change or throw.
pub fn lower_unit_with_byte_reads(
    unit: &core_ir::CompilationUnit,
    reads: ByteReads,
) -> Result<GeneratedModule, LoweringError> {
    if unit.boundary() != core_ir::Boundary::CheckedRustScalars
        || !unit.host_capabilities().is_empty()
    {
        return Err(LoweringError::UnsupportedSignature);
    }
    lower_unit_with_targets(
        unit,
        host_imports::PrimitiveImports::CheckText(&[]),
        &[],
        None,
        None,
        reads,
    )
}

/// As for lower_unit_with_host_imports, but validate each returned Str
/// before its first use. Other primitive results retain the trusted host ABI.
pub fn lower_unit_with_checked_text_imports(
    unit: &core_ir::CompilationUnit,
    imports: &[HostImport<'_>],
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_targets(
        unit,
        host_imports::PrimitiveImports::CheckText(imports),
        &[],
        None,
        None,
        ByteReads::ReuseGuard,
    )
}

/// Explicit private lazy-wire target mode. Producer modules are authorized by
/// the caller. The ABI is `null | { value: payload }`; field observations are
/// ordinary property reads in Core HostCall order, without copying or validation.
/// This does not admit wire values at public boundaries or in source frontends.
pub fn lower_unit_with_wire_targets(
    unit: &core_ir::CompilationUnit,
    imports: &[HostImport<'_>],
    wire_imports: &[CheckedWireImport<'_>],
    fields: &[WireFieldTarget],
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_checked_host_targets(
        unit,
        imports,
        &[],
        Some(CheckedWireTargets {
            imports: wire_imports,
            fields,
        }),
    )
}

/// Lower calls to explicitly authorized checked exports. Owned record imports
/// receive fresh public objects and arrays, never the compiler's private
/// storage. Structural results still require their own boundary contract.
pub fn lower_unit_with_checked_host_targets(
    unit: &core_ir::CompilationUnit,
    imports: &[HostImport<'_>],
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_targets(
        unit,
        host_imports::PrimitiveImports::Trusted(imports),
        owned_imports,
        wire,
        None,
        ByteReads::ReuseGuard,
    )
}

/// Lower explicitly authorized live public external references without copying
/// them. The selected roots are guarded against their ordered nominal schemas.
/// Checked scalar sinks still require their ordinary authorized host imports.
pub fn lower_unit_with_external_targets(
    unit: &core_ir::CompilationUnit,
    imports: &[HostImport<'_>],
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
    external: CheckedExternalTargets<'_>,
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_targets(
        unit,
        host_imports::PrimitiveImports::Trusted(imports),
        owned_imports,
        wire,
        Some(external),
        ByteReads::ReuseGuard,
    )
}

fn lower_unit_with_targets(
    unit: &core_ir::CompilationUnit,
    imports: host_imports::PrimitiveImports<'_>,
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
    external: Option<CheckedExternalTargets<'_>>,
    byte_reads: ByteReads,
) -> Result<GeneratedModule, LoweringError> {
    unit_section(
        None,
        unit,
        imports,
        owned_imports,
        wire,
        external,
        SectionPolicy::Standard(byte_reads),
    )?
    .finish()
}

enum SectionPolicy {
    Standard(ByteReads),
    InlineClosedCalls,
}

/// Lower a host-free scalar module with single-use forward continuations
/// inlined. This keeps a recursive kernel call from retaining a JS frame
/// per preceding bind. The call itself and its argument order are unchanged.
pub fn lower_closed_calls(
    unit: &core_ir::CompilationUnit,
) -> Result<GeneratedModule, LoweringError> {
    if unit.boundary() != core_ir::Boundary::CheckedRustScalars
        || !unit.host_capabilities().is_empty()
    {
        return Err(LoweringError::UnsupportedSignature);
    }
    unit_section(
        None,
        unit,
        host_imports::PrimitiveImports::CheckText(&[]),
        &[],
        None,
        None,
        SectionPolicy::InlineClosedCalls,
    )?
    .finish()
}

fn unit_section(
    builder: Option<ModuleBuilder>,
    unit: &core_ir::CompilationUnit,
    imports: host_imports::PrimitiveImports<'_>,
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
    external: Option<CheckedExternalTargets<'_>>,
    policy: SectionPolicy,
) -> Result<Section, LoweringError> {
    let (byte_reads, inline_forward) = match policy {
        SectionPolicy::Standard(reads) => (reads, false),
        SectionPolicy::InlineClosedCalls => (ByteReads::CheckEveryRead, true),
    };
    if matches!(byte_reads, ByteReads::BoundedWords { .. }) && !checked_byte_offsets(unit) {
        return Err(LoweringError::UnsupportedSignature);
    }
    let external = external::authorize(unit, external)?;
    let accepts_text = unit.boundary() == core_ir::Boundary::CheckedRustText;
    let accepts_options = unit.boundary() == core_ir::Boundary::CheckedRustOptions;
    if unit.exports().iter().any(|export| {
        let ir = unit.functions()[export.function.0].ir();
        record_storage::is_reference(ir.result)
            || ir
                .parameters
                .iter()
                .any(|ty| record_storage::is_reference(*ty))
    }) {
        return Err(LoweringError::UnsupportedSignature);
    }
    let storage = unit.functions().iter().any(|f| {
        let ir = f.ir();
        record_storage::is_reference(ir.result)
            || ir
                .parameters
                .iter()
                .any(|t| record_storage::is_reference(*t))
            || ir.blocks.iter().any(|b| {
                b.parameters
                    .iter()
                    .any(|(_, t)| record_storage::is_reference(*t))
                    || b.instructions
                        .iter()
                        .any(|i| record_storage::is_operation(&i.operation))
            })
    });
    // Private arrays have no public boundary or declaration policy in this stage.
    for export in unit.exports() {
        let ir = unit.functions()[export.function.0].ir();
        if matches!(ir.result, Type::Array { .. })
            || ir
                .parameters
                .iter()
                .any(|ty| matches!(ty, Type::Array { .. }))
        {
            return Err(LoweringError::UnsupportedSignature);
        }
    }
    let structured = unit
        .functions()
        .iter()
        .any(|f| structured::header(f).is_some());
    let mut m = builder.unwrap_or_else(|| {
        if structured {
            ModuleBuilder::with_short_names()
        } else {
            ModuleBuilder::new()
        }
    });
    let mut decls = vec![];
    let host_symbols = host_imports::bind(
        &mut m,
        &mut decls,
        unit,
        imports,
        owned_imports,
        wire,
        external,
    )?;
    let check_u32 = m.symbol("checkU32")?;
    let u = m.symbol("value")?;
    decls.push(Stmt::function(
        &check_u32,
        vec![u.clone()],
        vec![Stmt::check_u32(&u)],
    ));
    let check_bool = m.symbol("checkBool")?;
    if !structured
        || unit.exports().iter().any(|e| {
            unit.functions()[e.function.0]
                .ir()
                .parameters
                .contains(&Type::Bool)
        })
    {
        let b = m.symbol("value")?;
        decls.push(Stmt::function(
            &check_bool,
            vec![b.clone()],
            vec![Stmt::check_bool(&b)],
        ));
    }
    let mut check_u64 = None;
    let mut check_f64 = None;
    let mut check_i32 = None;
    let mut unsigned_guards = BTreeMap::new();
    for export in unit.exports() {
        let function = &unit.functions()[export.function.0];
        for ty in &function.ir().parameters {
            let Type::UInt(ty @ (UInt::U8 | UInt::Usize)) = *ty else {
                continue;
            };
            let kind = unsigned::guard_kind(ty, unit.profile());
            if let std::collections::btree_map::Entry::Vacant(entry) = unsigned_guards.entry(kind) {
                let symbol = m.symbol("checkUnsigned")?;
                decls.push(unsigned::guard_helper(&mut m, &symbol, kind)?);
                entry.insert(symbol);
            }
        }
    }
    let has_calls = unit.functions().iter().any(|f| {
        f.ir().blocks.iter().any(|b| {
            b.instructions
                .iter()
                .any(|i| matches!(i.operation, Operation::Call { .. }))
        })
    });
    let accepted = |ty: Type| {
        if matches!(ty, Type::Vector(VectorElement::UInt(UInt::U64))) {
            return false;
        }
        matches!(
            ty,
            Type::Unit
                | Type::Bool
                | Type::UInt(_)
                | Type::I32
                | Type::F64
                | Type::String
                | Type::Vector(_)
        ) || matches!(ty,Type::Record(id) if id.0<unit.records().len())
            || matches!(ty,Type::Enum(id) if id.0<unit.enums().len())
            || matches!(ty, Type::Option(payload) if !matches!(payload,OptionPayload::Str|OptionPayload::I32|OptionPayload::F64|OptionPayload::OptionalString)
                && option_payload(payload, unit.records().len(), unit.enums().len()))
    };
    if unit.records().iter().any(|record| {
        record
            .fields
            .iter()
            .any(|field| !accepted(field.ty) || field.ty == Type::UInt(UInt::U64))
    }) {
        return Err(LoweringError::UnsupportedSignature);
    }
    let conversions = unit
        .records()
        .iter()
        .map(|_| m.symbol("recordObject"))
        .collect::<Result<Vec<_>, _>>()?;
    let vectors = text::vector_exports(unit);
    let mut transfer_guard: Option<js_tooling::SchemaType> = None;
    let mut vector_types = vec![];
    for ty in unit
        .records()
        .iter()
        .flat_map(|record| record.fields.iter().map(|field| field.ty))
        .chain(
            unit.exports()
                .iter()
                .filter(|e| !vectors.contains_key(&e.function.0))
                .map(|export| unit.functions()[export.function.0].ir().result),
        )
    {
        if let Type::Vector(element) = ty
            && !vector_types.contains(&element)
        {
            vector_types.push(element);
        }
    }
    let vector_codecs = vector_types
        .into_iter()
        .map(|element| Ok((element, m.symbol("vectorArray")?)))
        .collect::<Result<Vec<_>, BuildError>>()?;
    let mut option_types = vec![];
    for ty in unit
        .records()
        .iter()
        .flat_map(|record| record.fields.iter().map(|field| field.ty))
        .chain(
            unit.exports()
                .iter()
                .map(|export| unit.functions()[export.function.0].ir().result),
        )
    {
        if let Type::Option(payload) = ty
            && !option_types.contains(&payload)
        {
            option_types.push(payload);
        }
    }
    let option_codecs = option_types
        .into_iter()
        .map(|payload| Ok((payload, m.symbol("optionObject")?)))
        .collect::<Result<Vec<_>, BuildError>>()?;
    for (index, layout) in unit.records().iter().enumerate() {
        let argument = m.symbol("record")?;
        if let Some(view) = unit.payload_view(core_ir::RecordId(index)) {
            // A payload enum: `{ $tag: "Variant", key: slot, … }` for the
            // variant field 0 names. The last variant needs no test.
            let mut chain: Vec<Stmt> = vec![];
            for (k, (variant, keys)) in view.variants.iter().enumerate().rev() {
                let mut fields = vec![("$tag".to_owned(), Expr::string(variant.clone()))];
                for (key, slot) in keys {
                    let read = Expr::record_field(Expr::local(&argument), *slot)?;
                    fields.push((key.clone(), read));
                }
                let ret = vec![Stmt::return_(Expr::object(fields)?)];
                chain = if chain.is_empty() {
                    ret
                } else {
                    let tag = Expr::record_field(Expr::local(&argument), 0)?;
                    let test = Expr::binary(Binary::Equal, tag, Expr::number(k as u64)?);
                    vec![Stmt::if_else(test, ret, chain)]
                };
            }
            decls.push(Stmt::function(&conversions[index], vec![argument], chain));
            continue;
        }
        let fields = layout
            .fields
            .iter()
            .enumerate()
            .map(|(field, shape)| {
                let read = Expr::record_field(Expr::local(&argument), field)?;
                let value =
                    return_expression(shape.ty, read, &conversions, &vector_codecs, &option_codecs);
                Ok((shape.name.clone(), value))
            })
            .collect::<Result<Vec<_>, BuildError>>()?;
        decls.push(Stmt::function(
            &conversions[index],
            vec![argument],
            vec![Stmt::return_(Expr::object(fields)?)],
        ));
    }
    for (element, converter) in &vector_codecs {
        let input = m.symbol("vector")?;
        let output = m.symbol("array")?;
        let index = m.numeric_index("index")?;
        let value = return_expression(
            element.ty(),
            Expr::indexed_read(&input, &index),
            &conversions,
            &vector_codecs,
            &option_codecs,
        );
        decls.push(Stmt::function(
            converter,
            vec![input.clone()],
            vec![
                Stmt::constant(&output, Expr::record(vec![])),
                Stmt::for_each_index(
                    &input,
                    &index,
                    vec![Stmt::indexed_write(&output, &index, value)],
                ),
                Stmt::return_(Expr::local(&output)),
            ],
        ));
    }
    // Every public Option is a fresh `null | { value }`, never a private
    // wrapper that Core or record storage may still hold.
    for (payload, converter) in &option_codecs {
        let input = m.symbol("option")?;
        let field = m.admit_schema_field("value");
        let inner = Expr::schema_field_read(&input, &field);
        // The outer wrapper is fresh. The checked host's inner Option is
        // already public and must retain its identity and getter schedule.
        let value = if *payload == OptionPayload::OptionalString {
            inner
        } else {
            return_expression(
                payload.ty(),
                inner,
                &conversions,
                &vector_codecs,
                &option_codecs,
            )
        };
        decls.push(Stmt::function(
            converter,
            vec![input.clone()],
            vec![
                Stmt::if_else(
                    Expr::is_null(&input),
                    vec![Stmt::return_(Expr::null())],
                    vec![],
                ),
                Stmt::return_(Expr::object(vec![("value".into(), value)])?),
            ],
        ));
    }
    let copies = if storage {
        Some(record_storage::copy_helpers(
            &mut m,
            unit.records(),
            &mut decls,
        )?)
    } else {
        None
    };
    let live_checks = if accepts_options {
        option_boundary::live_checks(&mut m, &mut decls, unit)?
    } else {
        vec![]
    };
    let has_operation = |test: fn(&Operation) -> bool| {
        unit.functions().iter().any(|function| {
            function
                .ir()
                .blocks
                .iter()
                .any(|block| block.instructions.iter().any(|i| test(&i.operation)))
        })
    };
    let decimal_parser = has_operation(|op| matches!(op, Operation::ParseIntegerOr { .. }))
        .then(|| m.decimal_parser(&mut decls))
        .transpose()?;
    let text_guard = (unit.boundary() == core_ir::Boundary::CheckedRustStrings
        && (decimal_parser.is_some()
            || has_operation(|op| matches!(op, Operation::FormatDisplay(_)))))
    .then(|| text::argument_guard(&mut m, &mut decls))
    .transpose()?;
    // Constants must precede a recursive group, which admits functions only.
    let mut body = vec![];
    let static_bytes = arrays::static_bytes(&mut m, unit, &host_symbols, &mut body)?;
    let tables = ScalarTables {
        static_bytes: &static_bytes,
        decimal_parser: decimal_parser.as_ref(),
        live_checks: &live_checks,
        records: unit.records(),
        enums: unit.enums(),
        host_symbols: &host_symbols,
        record_objects: &conversions,
        copies: copies.as_deref(),
        complete_unit: true,
        byte_reads,
    };
    let mut shared = UnitHelpers::default();
    let entries = if has_calls {
        // A call to a forward block would otherwise retain an extra JS
        // frame at each recursive step. Keep the original checked call.
        let recursive = forward::recursive_paths(unit);
        let entries = unit
            .functions()
            .iter()
            .map(|_| m.symbol("kernel"))
            .collect::<Result<Vec<_>, _>>()?;
        for (index, function) in unit.functions().iter().enumerate() {
            if let Some(producer) = vectors.get(&index) {
                decls.extend(text::vector_return(&mut m, &entries[index], producer)?);
                continue;
            }
            scalar_with_helpers(
                &mut m,
                function,
                &mut decls,
                Some(FunctionLinks {
                    inline_forward: inline_forward || recursive[index],
                    entries: &entries,
                    entry: &entries[index],
                }),
                tables,
                &mut shared,
            )?;
        }
        entries
    } else {
        let mut entries = vec![];
        for (index, function) in unit.functions().iter().enumerate() {
            if let Some(producer) = vectors.get(&index) {
                let kernel = m.symbol("kernel")?;
                decls.extend(text::vector_return(&mut m, &kernel, producer)?);
                entries.push(kernel);
            } else {
                entries.push(scalar_with_helpers(
                    &mut m,
                    function,
                    &mut decls,
                    None,
                    tables,
                    &mut shared,
                )?);
            }
        }
        entries
    };
    let external_schemas =
        external::schemas(&mut m, unit, external, &mut decls, &host_symbols.lengths)?;
    callbacks::link(
        &mut m,
        &mut decls,
        unit,
        &host_symbols,
        &entries,
        &external_schemas,
    )?;
    let mut exports = vec![];
    for export in unit.exports() {
        let ir = unit.functions()[export.function.0].ir();
        if matches!(
            ir.result,
            Type::ByteSlice
                | Type::Str
                | Type::OptionalRecord(_)
                | Type::Option(OptionPayload::Str)
                | Type::Result(_)
        ) || (!accepts_options
            && matches!(
                ir.result,
                Type::Option(
                    OptionPayload::I32 | OptionPayload::F64 | OptionPayload::OptionalString
                )
            ))
        {
            return Err(LoweringError::UnsupportedSignature);
        }
        let entry = m.symbol("entry")?;
        let mut params = vec![];
        let mut body = vec![];
        let mut arguments = vec![];
        // Payload enum parameters, dispatched on their `$tag` after the guards.
        let mut dispatch: Vec<PayloadParam> = vec![];
        for ty in &ir.parameters {
            let p = m.symbol("argument")?;
            let guard = match ty {
                core_ir::Type::UInt(UInt::U32) => &check_u32,
                core_ir::Type::Bool => &check_bool,
                Type::UInt(UInt::U64) => numeric::guard(
                    &mut m,
                    &mut decls,
                    &mut check_u64,
                    "checkU64",
                    Stmt::check_u64,
                )?,
                Type::F64 => numeric::guard(
                    &mut m,
                    &mut decls,
                    &mut check_f64,
                    "checkF64",
                    Stmt::check_f64,
                )?,
                Type::I32 => numeric::guard(
                    &mut m,
                    &mut decls,
                    &mut check_i32,
                    "checkI32",
                    Stmt::check_i32,
                )?,
                Type::Vector(VectorElement::String)
                    if matches!(
                        vectors.get(&export.function.0),
                        Some(text::VectorReturn::Transfer)
                    ) =>
                {
                    let schema = match &transfer_guard {
                        Some(check) => check,
                        None => transfer_guard.insert(text::vector_guard(
                            &mut m,
                            &mut decls,
                            unit.profile(),
                        )?),
                    };
                    body.push(Stmt::check_rust_value(schema.predicate(&p)));
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                core_ir::Type::Vector(_) | core_ir::Type::Enum(_) => {
                    return Err(LoweringError::UnsupportedSignature);
                }
                // A payload enum crosses the boundary as the default emitter's
                // `{ $tag: "Variant", key: value }` (proved in
                // `AeneasJsCoreCheck.export_sound_k`): the export tests the tag
                // against each variant, guards that variant's fields, and passes
                // the private record whose unused slots hold their defaults.
                Type::Record(id)
                    if COMPACT_CONTROL
                        && unit.boundary() == core_ir::Boundary::CheckedRustScalars
                        && unit.payload_view(*id).is_some() =>
                {
                    let view = unit.payload_view(*id).expect("payload view");
                    let layout = &unit.records()[id.0];
                    let mut variants = vec![];
                    for (variant, keys) in &view.variants {
                        let mut names = std::collections::BTreeSet::new();
                        let mut fields = vec![];
                        for (key, slot) in keys {
                            let guard = match layout.fields.get(*slot).map(|field| field.ty) {
                                Some(core_ir::Type::UInt(UInt::U32)) => check_u32.clone(),
                                Some(core_ir::Type::Bool) => check_bool.clone(),
                                _ => return Err(LoweringError::UnsupportedSignature),
                            };
                            if key == "$tag" || *slot == 0 || !names.insert(key.as_str()) {
                                return Err(LoweringError::UnsupportedSignature);
                            }
                            fields.push((m.admit_schema_field(key.clone()), *slot, guard));
                        }
                        variants.push((variant.clone(), fields));
                    }
                    let mut defaults = vec![Expr::number(0)?];
                    for field in layout.fields.iter().skip(1) {
                        defaults.push(match field.ty {
                            core_ir::Type::UInt(UInt::U32) => Expr::number(0)?,
                            core_ir::Type::Bool => Expr::boolean(false),
                            _ => return Err(LoweringError::UnsupportedSignature),
                        });
                    }
                    dispatch.push(PayloadParam {
                        position: arguments.len(),
                        argument: p.clone(),
                        tag: m.admit_schema_field("$tag"),
                        variants,
                        defaults,
                    });
                    arguments.push(Expr::unit());
                    params.push(p);
                    continue;
                }
                // A plain record of `u32`/`bool` fields crosses the boundary as an
                // object of its named fields (the compact checker's ABI, proved in
                // `AeneasJsCoreCheck.export_sound_rec`): each field is guarded as
                // `checkU32(argument["w"])`, then copied into the private record.
                Type::Record(id)
                    if COMPACT_CONTROL
                        && unit.boundary() == core_ir::Boundary::CheckedRustScalars
                        && unit.payload_view(*id).is_none() =>
                {
                    let layout = &unit.records()[id.0];
                    let mut names = std::collections::BTreeSet::new();
                    if layout.fields.is_empty()
                        || !layout
                            .fields
                            .iter()
                            .all(|field| names.insert(field.name.as_str()))
                    {
                        return Err(LoweringError::UnsupportedSignature);
                    }
                    let mut copies = vec![];
                    for field in &layout.fields {
                        let guard = match field.ty {
                            core_ir::Type::UInt(UInt::U32) => &check_u32,
                            core_ir::Type::Bool => &check_bool,
                            _ => return Err(LoweringError::UnsupportedSignature),
                        };
                        let key = m.admit_schema_field(field.name.clone());
                        body.push(Stmt::expression(Expr::call(
                            Expr::local(guard),
                            vec![Expr::schema_field_read(&p, &key)],
                        )));
                        copies.push(Expr::schema_field_read(&p, &key));
                    }
                    arguments.push(Expr::record(copies));
                    params.push(p);
                    continue;
                }
                Type::Str if external.is_some_and(|abi| abi.roots.contains(&export.function)) => {
                    // An external text argument uses the same guard and diagnostic
                    // as borrowed text in the receiver's structural schema.
                    body.push(Stmt::check_rust_value(Expr::well_formed_text(&p)));
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                Type::Option(payload) if accepts_options && option_boundary::scalar(*payload) => {
                    body.push(option_boundary::validate_live(
                        &mut m,
                        &p,
                        *payload,
                        &live_checks,
                    )?);
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                Type::Option(OptionPayload::String) if accepts_options => {
                    let value = m.symbol("checked")?;
                    let checked = option_boundary::text_input(&mut m, &mut decls, &p)?;
                    body.push(Stmt::constant(&value, checked));
                    arguments.push(Expr::local(&value));
                    params.push(p);
                    continue;
                }
                Type::Str | Type::String
                    if unit.boundary() == core_ir::Boundary::CheckedRustStrings
                        && external.is_none()
                        && unit.host_capabilities().is_empty() =>
                {
                    body.push(match &text_guard {
                        Some(guard) => Stmt::check_text_argument(guard, &p),
                        None => Stmt::check_rust_value(Expr::well_formed_text(&p)),
                    });
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                Type::Str if accepts_text => {
                    body.push(Stmt::check_borrowed_text(&p));
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                Type::External(ExternalType::Record { .. }) => {
                    let schema = external_schemas
                        .get(&export.function.0)
                        .ok_or(LoweringError::InvalidExternalTargets)?;
                    body.push(Stmt::check_rust_value(schema.predicate(&p)));
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                core_ir::Type::ByteSlice => {
                    body.push(Stmt::check_byte_slice(&p));
                    arguments.push(Expr::local(&p));
                    params.push(p);
                    continue;
                }
                core_ir::Type::UInt(ty @ (UInt::U8 | UInt::Usize)) => {
                    let kind = unsigned::guard_kind(*ty, unit.profile());
                    let normalized = m.symbol("normalized")?;
                    body.push(Stmt::constant(
                        &normalized,
                        Expr::call(Expr::local(&unsigned_guards[&kind]), vec![Expr::local(&p)]),
                    ));
                    arguments.push(Expr::local(&normalized));
                    params.push(p);
                    continue;
                }
                _ => return Err(LoweringError::UnsupportedSignature),
            };
            body.push(Stmt::expression(Expr::call(
                Expr::local(guard),
                vec![Expr::local(&p)],
            )));
            arguments.push(Expr::local(&p));
            params.push(p);
        }
        let finish = |arguments: Vec<Expr>| {
            let result = Expr::call(Expr::local(&entries[export.function.0]), arguments);
            let result = if vectors.contains_key(&export.function.0) {
                result
            } else {
                return_expression(
                    ir.result,
                    result,
                    &conversions,
                    &vector_codecs,
                    &option_codecs,
                )
            };
            vec![Stmt::return_(result)]
        };
        if let Some(text::VectorReturn::Literal(constructor)) = vectors.get(&export.function.0) {
            body.extend(constructor.emit(&mut m, &arguments)?);
        } else {
            body.extend(payload_dispatch(&dispatch, arguments, &finish)?);
        }
        decls.push(Stmt::function(&entry, params, body));
        exports.push((export.name.clone(), entry));
    }
    if has_calls || !unit.records().is_empty() {
        body.push(Stmt::function_group(decls));
    } else {
        body.extend(decls);
    }
    Ok(Section {
        builder: m,
        body,
        exports,
    })
}

/// A variant's field: its key, the record slot it fills and the field's guard.
type PayloadField = (SchemaField, usize, Symbol);

/// A payload enum parameter of an export: where its private record goes in the
/// call, the variants' keys with their record slots and guards, and each slot's
/// default.
struct PayloadParam {
    position: usize,
    argument: Symbol,
    tag: SchemaField,
    variants: Vec<(String, Vec<PayloadField>)>,
    defaults: Vec<Expr>,
}

/// `if (argument["$tag"] === "V") { guards; … } else if … else panic`, one
/// parameter inside another's arms, with `finish` making the call.
fn payload_dispatch(
    params: &[PayloadParam],
    arguments: Vec<Expr>,
    finish: &dyn Fn(Vec<Expr>) -> Vec<Stmt>,
) -> Result<Vec<Stmt>, BuildError> {
    let Some((param, rest)) = params.split_first() else {
        return Ok(finish(arguments));
    };
    let mut chain = vec![Stmt::rust_panic()];
    for (index, (variant, fields)) in param.variants.iter().enumerate().rev() {
        let mut arm = vec![];
        let mut record = param.defaults.clone();
        record[0] = Expr::number(index as u64)?;
        for (key, slot, guard) in fields {
            arm.push(Stmt::expression(Expr::call(
                Expr::local(guard),
                vec![Expr::schema_field_read(&param.argument, key)],
            )));
            record[*slot] = Expr::schema_field_read(&param.argument, key);
        }
        let mut arguments = arguments.clone();
        arguments[param.position] = Expr::record(record);
        arm.extend(payload_dispatch(rest, arguments, finish)?);
        let test = Expr::binary(
            Binary::Equal,
            Expr::schema_field_read(&param.argument, &param.tag),
            Expr::string(variant.clone()),
        );
        chain = vec![Stmt::if_else(test, arm, chain)];
    }
    Ok(chain)
}
