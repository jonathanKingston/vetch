//! Target mapping for Core calls to already checked ESM exports.
use crate::{LoweringError, host_result};
use core_ir::{
    Comparison, CompilationUnit, ExternalAbi, ExternalEffect, HostCapability, HostCapabilityId,
    Operation, OptionPayload, Type, UInt, VectorElement,
};
use js_tooling::{ModuleBuilder, SchemaField, Stmt, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Bind a validated semantic capability to an authorized checked export.
/// The caller supplies the target authority and its boundary contract.
pub struct HostImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// Authorize an already checked export to consume detached owned record
/// values. The caller authenticates the target and its public value schema.
pub struct CheckedOwnedRecordImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// Explicit caller authorization for an already checked optional wire producer.
/// Its fixed target ABI is exact null, or a wrapper whose `value` is the payload.
/// The caller authenticates the module and its boundary contract; this is not a
/// signature inferred from arbitrary JavaScript or a runtime structural check.
pub struct CheckedWireImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// One ordered ordinary property observation, selected from the nominal layout.
/// The target caller asserts the producer/field relationship. Labels cannot be
/// supplied independently from the checked Core layout.
pub struct WireFieldTarget {
    pub capability: HostCapabilityId,
    pub field: usize,
}

/// Explicit lazy-wire authority for a unit that also uses owned host inputs.
pub struct CheckedWireTargets<'a> {
    pub imports: &'a [CheckedWireImport<'a>],
    pub fields: &'a [WireFieldTarget],
}

pub(crate) enum Target {
    RegisterEvent {
        host: Symbol,
        handler: Symbol,
        decode: Symbol,
        target: core_ir::FunctionId,
        event: core_ir::RecordId,
        guard_event: bool,
    },
    Import(Symbol),
    /// Module-private checked operation on a borrowed payload identity.
    LivePayload(Symbol),
    /// Per-invocation closure over one guarded word vector.
    WordVector(Symbol, core_ir::word_vectors::Effect),
    CheckedResultImport {
        host: Symbol,
        decode: Symbol,
    },
    OwnedRecordImport(Symbol),
    Field(SchemaField),
    GuardedField(SchemaField, Type),
    ExternalShareRecord,
    ObserveOwnedState(core_ir::RecordId),
    ExternalLengthPositive(SchemaField),
    ExternalIndexBelowLength(SchemaField),
    ExternalIndexRecord,
    ExternalRemove {
        first: bool,
    },
    ExternalStrictEqual,
    ExternalCompareObserved(Comparison),
    ExternalTruthy,
    ExternalOptionalIsNull,
    ExternalU32CheckedAdd,
    ExternalU32Write(SchemaField),
    ExternalDataWrite {
        field: SchemaField,
        optional: bool,
    },
    ExternalAppendRecord(Vec<String>),
    ExternalEmptyDetachedVector,
    OwnDetachedRecord(core_ir::RecordId),
    ExternalCheckedRecord {
        fields: Vec<String>,
        host: Symbol,
    },
    ExternalCheckedField {
        field: SchemaField,
        host: Symbol,
    },
}

pub(crate) struct Targets {
    pub entries: BTreeMap<usize, Target>,
    pub wire: bool,
    pub external: bool,
    pub lengths: js_tooling::ArrayLength,
}

/// The checked export enforces its own contract. A `?T` contract has the
/// default emitter's exact `null | { value }` layout, which Core shares.
fn primitive(ty: Type) -> bool {
    matches!(
        ty,
        Type::Unit
            | Type::Bool
            | Type::UInt(UInt::U32)
            | Type::Str
            | Type::String
            | Type::Option(
                OptionPayload::Bool | OptionPayload::UInt(UInt::U32) | OptionPayload::String
            )
    )
}

fn checked_owned_signature(unit: &CompilationUnit, capability: &HostCapability) -> bool {
    let mut pending = vec![];
    for &ty in &capability.parameters {
        match ty {
            Type::Record(record) => pending.push(Type::Record(record)),
            ty if primitive(ty) => {}
            _ => return false,
        }
    }
    if pending.is_empty() || !primitive(capability.result) {
        return false;
    }
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        match ty {
            Type::Record(record) => {
                if seen.insert(record) {
                    let Some(layout) = unit.records().get(record.0) else {
                        return false;
                    };
                    pending.extend(layout.fields.iter().map(|field| field.ty));
                }
            }
            Type::Vector(element) => pending.push(element.ty()),
            Type::Bool | Type::UInt(UInt::U32) | Type::String => {}
            _ => return false,
        }
    }
    true
}

pub(crate) enum PrimitiveImports<'a> {
    Trusted(&'a [HostImport<'a>]),
    CheckText(&'a [HostImport<'a>]),
}

pub(crate) fn bind(
    module: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
    unit: &CompilationUnit,
    imports: PrimitiveImports<'_>,
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
    external: Option<&ExternalAbi>,
) -> Result<Targets, LoweringError> {
    let (imports, check_text) = match imports {
        PrimitiveImports::Trusted(imports) => (imports, false),
        PrimitiveImports::CheckText(imports) => (imports, true),
    };
    let declared = unit.host_capabilities();
    let mut mappings = BTreeMap::new();
    for import in imports {
        let id = import.capability;
        if id.0 >= declared.len() || mappings.insert(id.0, import).is_some() {
            return Err(LoweringError::InvalidHostImport(id));
        }
    }
    let mut used: BTreeSet<_> = unit
        .functions()
        .iter()
        .flat_map(|function| &function.ir().blocks)
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction.operation {
            Operation::HostCall { capability, .. } => Some(capability.0),
            _ => None,
        })
        .collect();
    if let Some(external) = external {
        for entry in &external.capabilities {
            if used.contains(&entry.id.0)
                && let ExternalEffect::CallU32Field { checked_host, .. }
                | ExternalEffect::CallDetachedRecord { checked_host, .. }
                | ExternalEffect::CallObservedPrimitive { checked_host } = entry.effect
            {
                used.insert(checked_host.0);
            }
        }
    }
    let mut symbols = BTreeMap::new();
    // Only used after validation. The error contract is fixed by supports().
    let mut decoders: Vec<(Type, Symbol)> = vec![];
    let mut callbacks = crate::callbacks::Bindings::default();
    for &index in &used {
        let Some(import) = mappings.get(&index) else {
            continue;
        };
        // Registration imports require both an explicit target mapping and
        // the matching external effect. Bind them together below.
        if matches!(
            external.and_then(|abi| abi.effect(import.capability)),
            Some(ExternalEffect::RegisterEvent { .. })
        ) {
            continue;
        }
        let capability = &declared[index];
        if capability.parameters.iter().any(|&ty| !primitive(ty)) {
            return Err(LoweringError::UnsupportedHostSignature(import.capability));
        }
        let host = module.import_named(import.specifier, import.exported_name, "host")?;
        let target = match capability.result {
            Type::Str if check_text => {
                let decode = module.symbol("checkedHostText")?;
                let text = module.symbol("text")?;
                declarations.push(Stmt::function(
                    &decode,
                    vec![text.clone()],
                    vec![
                        Stmt::check_borrowed_text(&text),
                        Stmt::return_(js_tooling::Expr::local(&text)),
                    ],
                ));
                Target::CheckedResultImport { host, decode }
            }
            ty if primitive(ty) => Target::Import(host),
            Type::Result(layout) if host_result::supports(layout, unit.records()) => {
                let ok = layout.payload(core_ir::ResultArm::Ok);
                let decode = if let Some((_, code)) = decoders.iter().find(|(ty, _)| *ty == ok) {
                    code.clone()
                } else {
                    let code = module.symbol("checkedResult")?;
                    declarations.push(host_result::decoder(module, &code, ok)?);
                    if cfg!(feature = "compact-control") {
                        decoders.push((ok, code.clone()));
                    }
                    code
                };
                Target::CheckedResultImport { host, decode }
            }
            _ => return Err(LoweringError::UnsupportedHostSignature(import.capability)),
        };
        symbols.insert(index, target);
    }
    let mut assigned: BTreeSet<_> = mappings.keys().copied().collect();
    for import in owned_imports {
        let id = import.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        if !checked_owned_signature(unit, capability) {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
            symbols.insert(id.0, Target::OwnedRecordImport(symbol));
        }
    }
    let wire_enabled = wire.is_some();
    let CheckedWireTargets {
        imports: wire_imports,
        fields,
    } = wire.unwrap_or(CheckedWireTargets {
        imports: &[],
        fields: &[],
    });
    for import in wire_imports {
        let id = import.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        if !matches!(capability.result, Type::OptionalWireRecord(record) if record.0 < unit.records().len())
            || capability.parameters.iter().any(|&ty| !primitive(ty))
        {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
            symbols.insert(id.0, Target::Import(symbol));
        }
    }
    // Standalone shared inputs have no host contract for late getter
    // results. The imported wire protocol retains its original behavior.
    let guarded = external.is_some_and(|abi| {
        abi.capabilities
            .iter()
            .any(|entry| matches!(entry.effect, ExternalEffect::BorrowWireRecord { .. }))
    });
    if guarded && !wire_imports.is_empty() {
        return Err(LoweringError::InvalidExternalTargets);
    }
    for target in fields {
        let id = target.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        let [Type::WireRecord(record)] = capability.parameters.as_slice() else {
            return Err(LoweringError::UnsupportedHostSignature(id));
        };
        let Some(field) = unit
            .records()
            .get(record.0)
            .and_then(|r| r.fields.get(target.field))
        else {
            return Err(LoweringError::InvalidWireField(id));
        };
        let observation_type = match field.ty {
            Type::Vector(VectorElement::Record(element)) => Type::WireVector(element),
            ty if primitive(ty) => ty,
            _ => return Err(LoweringError::UnsupportedHostSignature(id)),
        };
        if observation_type != capability.result {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            let key = module.admit_schema_field(&field.name);
            let target = if guarded {
                Target::GuardedField(key, observation_type)
            } else {
                Target::Field(key)
            };
            symbols.insert(id.0, target);
        }
    }
    let mut lengths = js_tooling::ArrayLength::default();
    if let Some(external) = external {
        let standalone = imports.is_empty()
            && wire_imports.is_empty()
            && owned_imports.is_empty()
            && !external.roots.is_empty()
            && external.roots.iter().all(|&id| {
                matches!(
                    unit.signature(id),
                    Some((
                        _,
                        Type::Bool | Type::String | Type::Record(_) | Type::Option(_)
                    ))
                )
            });
        let counters = if standalone {
            if !fields.is_empty()
                || external.capabilities.iter().any(|entry| {
                    used.contains(&entry.id.0)
                        && matches!(entry.effect, ExternalEffect::CaptureVector { .. })
                })
            {
                let (checked, helper) = match unit.profile() {
                    core_ir::PointerWidth::Bits32 => js_tooling::ArrayLength::checked32(module)?,
                    core_ir::PointerWidth::Bits64 => js_tooling::ArrayLength::checked(module)?,
                };
                lengths = checked;
                declarations.push(helper);
            }
            crate::external::standalone_counters(unit, external, &used)
        } else {
            BTreeSet::new()
        };
        for entry in &external.capabilities {
            let id = entry.id;
            if let ExternalEffect::RegisterEvent {
                target,
                event,
                guard_event,
                handle,
                ..
            } = entry.effect
            {
                let import = mappings
                    .get(&id.0)
                    .ok_or(LoweringError::InvalidHostImport(id))?;
                let host =
                    module.import_named(import.specifier, import.exported_name, "eventHost")?;
                let (handler, decode) =
                    callbacks.bind(module, declarations, unit, target, handle)?;
                symbols.insert(
                    id.0,
                    Target::RegisterEvent {
                        host,
                        handler,
                        decode,
                        target,
                        guard_event,
                        event,
                    },
                );
                continue;
            }
            if !assigned.insert(id.0) {
                return Err(LoweringError::InvalidHostImport(id));
            }
            if !used.contains(&id.0) {
                continue;
            }
            let target = match entry.effect {
                ExternalEffect::RegisterEvent { .. } => {
                    return Err(LoweringError::InvalidHostImport(id));
                }
                ExternalEffect::LoadCopySource { record, field }
                | ExternalEffect::LoadNumeric { record, field } => Target::GuardedField(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                    declared[id.0].result,
                ),
                ExternalEffect::LoadBool { record, field } => Target::GuardedField(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                    Type::Bool,
                ),
                ExternalEffect::FinishU32 { record, field }
                | ExternalEffect::LoadTransferSource { record, field }
                | ExternalEffect::LoadWord { record, field } => Target::GuardedField(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                    Type::UInt(UInt::U32),
                ),
                ExternalEffect::ReadU32Field {
                    record,
                    field,
                    access: core_ir::RecordAccess::ReadWrite,
                } if counters.contains(&(record, field)) => Target::GuardedField(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                    Type::UInt(UInt::U32),
                ),
                ExternalEffect::CaptureVector { record, field, .. } if standalone => {
                    // A later capture can return a different identity, even
                    // an array-like object with user-defined push or splice.
                    Target::GuardedField(
                        module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                        declared[id.0].result,
                    )
                }
                ExternalEffect::CaptureVector { record, field, .. }
                | ExternalEffect::CaptureRecord { record, field, .. }
                | ExternalEffect::ReadU32Field { record, field, .. }
                | ExternalEffect::ReadDataField { record, field, .. }
                | ExternalEffect::ReadOptionalU32Field { record, field, .. } => Target::Field(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                ),
                ExternalEffect::ObserveOwnedState { state, .. } => Target::ObserveOwnedState(state),
                ExternalEffect::BorrowWireRecord { .. } => {
                    if !wire_enabled {
                        return Err(LoweringError::UnsupportedHostSignature(id));
                    }
                    Target::ExternalShareRecord
                }
                ExternalEffect::ShareRecord { .. } => Target::ExternalShareRecord,
                ExternalEffect::IsNullOptionalU32 { .. } => Target::ExternalOptionalIsNull,
                ExternalEffect::ReadOptionalU32Payload { .. } => {
                    Target::Field(module.admit_schema_field("value"))
                }
                ExternalEffect::EqualsU32 { .. }
                | ExternalEffect::EqualsBool { .. }
                | ExternalEffect::MatchesEnum { .. } => Target::ExternalStrictEqual,
                ExternalEffect::CompareObservedU32 { op } => Target::ExternalCompareObserved(op),
                ExternalEffect::TruthyBool { .. } => Target::ExternalTruthy,
                ExternalEffect::CheckedAddU32 { .. } => Target::ExternalU32CheckedAdd,
                ExternalEffect::WriteU32Field { record, field } => Target::ExternalU32Write(
                    module.admit_schema_field(&unit.records()[record.0].fields[field].name),
                ),
                ExternalEffect::StoreNumeric { record, field }
                | ExternalEffect::WriteDataField { record, field } => {
                    let field = &unit.records()[record.0].fields[field];
                    Target::ExternalDataWrite {
                        field: module.admit_schema_field(&field.name),
                        optional: field.ty
                            == Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
                    }
                }
                ExternalEffect::AppendRecord { element } => Target::ExternalAppendRecord(
                    unit.records()[element.0]
                        .fields
                        .iter()
                        .map(|field| field.name.clone())
                        .collect(),
                ),
                ExternalEffect::EmptyDetachedVector { .. } => Target::ExternalEmptyDetachedVector,
                ExternalEffect::OwnDetachedRecord { record } => Target::OwnDetachedRecord(record),
                ExternalEffect::CallDetachedRecord {
                    record,
                    checked_host,
                } => {
                    let Some(Target::OwnedRecordImport(host)) = symbols.get(&checked_host.0) else {
                        return Err(LoweringError::InvalidHostImport(checked_host));
                    };
                    Target::ExternalCheckedRecord {
                        fields: unit.records()[record.0]
                            .fields
                            .iter()
                            .map(|field| field.name.clone())
                            .collect(),
                        host: host.clone(),
                    }
                }
                ExternalEffect::LengthPositive { .. } => {
                    Target::ExternalLengthPositive(module.admit_schema_field("length"))
                }
                ExternalEffect::IndexBelowLength { .. }
                | ExternalEffect::IndexU32BelowLength { .. }
                | ExternalEffect::DetachedU32BelowLength { .. } => {
                    Target::ExternalIndexBelowLength(module.admit_schema_field("length"))
                }
                ExternalEffect::IndexRecord { .. }
                | ExternalEffect::IndexU32Record { .. }
                | ExternalEffect::DetachedU32Record { .. } => Target::ExternalIndexRecord,
                ExternalEffect::RemoveFirst { .. } => Target::ExternalRemove { first: true },
                ExternalEffect::RemoveU32At { .. } => Target::ExternalRemove { first: false },
                ExternalEffect::CallObservedPrimitive { checked_host } => {
                    match symbols.get(&checked_host.0) {
                        Some(Target::Import(host)) => Target::Import(host.clone()),
                        Some(Target::CheckedResultImport { host, decode }) => {
                            Target::CheckedResultImport {
                                host: host.clone(),
                                decode: decode.clone(),
                            }
                        }
                        _ => return Err(LoweringError::InvalidHostImport(checked_host)),
                    }
                }
                ExternalEffect::CallU32Field {
                    record,
                    field,
                    checked_host,
                } => {
                    let Some(Target::Import(host)) = symbols.get(&checked_host.0) else {
                        return Err(LoweringError::InvalidHostImport(checked_host));
                    };
                    Target::ExternalCheckedField {
                        field: module
                            .admit_schema_field(&unit.records()[record.0].fields[field].name),
                        host: host.clone(),
                    }
                }
            };
            symbols.insert(id.0, target);
        }
    }
    Ok(Targets {
        entries: symbols,
        wire: wire_enabled,
        external: external.is_some(),
        lengths,
    })
}
