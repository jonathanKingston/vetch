//! Frontend-independent scalar module boundary. Backends own target admission.
use crate::{EnumError, EnumLayout, RecordError, RecordId, RecordLayout};
use crate::{
    ExecutionError, ExternalAbi, ExternalAbiError, Function, Host, HostCapability,
    HostCapabilityError, PointerWidth, Signature, Type, ValidatedFunction, ValidationError, Value,
    host,
};
use std::{collections::BTreeSet, sync::Arc};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionId(pub usize);
/// Primitive scalar arguments are checked without coercion; panics use the Rust
/// panic ABI. JS preserves admitted negative zero, matching the legacy boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    CheckedRustScalars,
    /// Opt-in scalar boundary with shared, well-formed UTF-8 text inputs.
    CheckedRustText,
    /// Opt-in checked Option arguments and owned return values.
    CheckedRustOptions,
    /// Unhosted text values with the production collection diagnostic.
    CheckedRustStrings,
}
#[derive(Debug, Clone)]
pub struct Export {
    pub name: String,
    pub function: FunctionId,
}
#[derive(Debug)]
pub struct CompilationUnit {
    functions: Vec<ValidatedFunction>,
    exports: Vec<Export>,
    boundary: Boundary,
    records: Arc<[RecordLayout]>,
    enums: Arc<[EnumLayout]>,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
    payload_views: Vec<(RecordId, PayloadView)>,
}
/// How a record that stands for a Rust payload enum is shown at the export
/// boundary: field 0 is the variant's index, and variant `k` is the object
/// `{ $tag: variants[k].0, key: record[slot], … }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PayloadView {
    pub variants: Vec<(String, Vec<(String, usize)>)>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnitError {
    Records(RecordError),
    Enums(EnumError),
    Host(HostCapabilityError),
    External(ExternalAbiError),
    RequiresRawValidation(FunctionId),
    Function {
        function: FunctionId,
        error: ValidationError,
    },
    MixedPointerProfile {
        function: FunctionId,
        expected: PointerWidth,
        actual: PointerWidth,
    },
    NoFunctions,
    NoExports,
    UnknownFunction(FunctionId),
    DuplicateExport(String),
    WireExport(FunctionId),
    ResultExport(FunctionId),
    EmptyExport,
}
impl std::fmt::Display for UnitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for UnitError {}
impl CompilationUnit {
    /// Validate a closed call graph against signatures derived from these exact
    /// raw functions. All members use one explicit pointer-width profile.
    pub fn validate(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
    ) -> Result<Self, UnitError> {
        Self::validate_with_records(functions, exports, boundary, profile, vec![])
    }
    pub fn validate_with_records(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
    ) -> Result<Self, UnitError> {
        Self::validate_with_layouts(functions, exports, boundary, profile, records, vec![])
    }
    pub fn validate_with_layouts(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
    ) -> Result<Self, UnitError> {
        Self::validate_with_hosts(
            functions,
            exports,
            boundary,
            profile,
            records,
            enums,
            vec![],
        )
    }
    pub fn validate_with_hosts(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
        capabilities: Vec<HostCapability>,
    ) -> Result<Self, UnitError> {
        Self::validate_configured(
            functions,
            exports,
            (boundary, None),
            profile,
            records,
            enums,
            capabilities,
        )
    }

    /// Admit external identities only at the selected public roots and their
    /// exact host effects. Target-specific schema guards are still required.
    pub fn validate_with_external_hosts(
        functions: Vec<Function>,
        exports: Vec<Export>,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
        capabilities: Vec<HostCapability>,
        external: ExternalAbi,
    ) -> Result<Self, UnitError> {
        Self::validate_configured(
            functions,
            exports,
            (Boundary::CheckedRustScalars, Some(external)),
            profile,
            records,
            enums,
            capabilities,
        )
    }

    fn validate_configured(
        functions: Vec<Function>,
        exports: Vec<Export>,
        (boundary, external): (Boundary, Option<ExternalAbi>),
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
        capabilities: Vec<HostCapability>,
    ) -> Result<Self, UnitError> {
        crate::enums::validate_layouts(&enums, &records).map_err(UnitError::Enums)?;
        let enums: Arc<[EnumLayout]> = enums.into();
        crate::records::validate_layouts(&records).map_err(UnitError::Records)?;
        let records: Arc<[RecordLayout]> = records.into();
        if let Some(abi) = &external {
            abi.validate(&functions, &exports, &records, &capabilities)
                .map_err(UnitError::External)?;
        }
        host::validate_capabilities(&capabilities, &records, &enums, external.as_ref())
            .map_err(UnitError::Host)?;
        let private_external = external
            .as_ref()
            .map(|abi| abi.private_functions(&functions, &exports))
            .unwrap_or_default();
        let signatures: Vec<_> = functions
            .iter()
            .enumerate()
            .map(|(index, f)| Signature {
                parameters: f.parameters.clone(),
                result: f.result,
                private_external: private_external.contains(&index),
            })
            .collect();
        let functions = functions
            .into_iter()
            .enumerate()
            .map(|(index, f)| {
                let external_root = external.as_ref().is_some_and(|abi| {
                    abi.roots.contains(&FunctionId(index))
                        || abi.observes_owned_state(FunctionId(index))
                });
                f.validate_in(
                    profile,
                    &signatures,
                    &records,
                    &enums,
                    &capabilities,
                    external_root || private_external.contains(&index),
                )
                .map_err(|error| UnitError::Function {
                    function: FunctionId(index),
                    error,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Self::assemble(functions, exports, boundary, capabilities, external)
    }
    /// An explicit reference-interpreter budget, not an emitted JavaScript limit.
    /// Each instruction (including calls) and terminator consumes one step.
    pub fn execute(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
    ) -> Result<Value, ExecutionError> {
        let mut storage = self.record_storage();
        self.execute_in_storage(function, arguments, fuel, &mut storage)
    }
    /// Ordered writes remain in this caller-owned context after any execution error.
    pub fn execute_in_storage(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
    ) -> Result<Value, ExecutionError> {
        self.execute_in_context(function, arguments, fuel, storage, None)
    }
    /// Invoke a typed reference host. Earlier storage writes remain committed
    /// if the host call or its result check fails.
    pub fn execute_with_host(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
        host: &mut dyn Host,
    ) -> Result<Value, ExecutionError> {
        let context = host::HostContext {
            external: self.external.as_ref(),
            capabilities: &self.capabilities,
            host,
        };
        self.execute_in_context(function, arguments, fuel, storage, Some(context))
    }
    fn execute_in_context(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
        host: Option<host::HostContext<'_>>,
    ) -> Result<Value, ExecutionError> {
        if !storage.is_for(&self.records, &self.enums, self.profile()) {
            return Err(ExecutionError::StorageContextMismatch);
        }
        self.functions
            .get(function.0)
            .ok_or(ExecutionError::UnknownFunction(function))?
            .execute_in(
                arguments,
                Some(&self.functions),
                Some(fuel),
                Some(storage),
                host,
            )
    }
    pub fn new(
        functions: Vec<ValidatedFunction>,
        exports: Vec<Export>,
        boundary: Boundary,
    ) -> Result<Self, UnitError> {
        if let Some(index) = functions.iter().position(|f| {
            if !f.records.is_empty() || !f.enums.is_empty() {
                return true;
            }
            f.ir().blocks.iter().any(|b| {
                b.instructions.iter().any(|i| {
                    matches!(
                        i.operation,
                        crate::Operation::Call { .. } | crate::Operation::HostCall { .. }
                    )
                })
            })
        }) {
            return Err(UnitError::RequiresRawValidation(FunctionId(index)));
        }
        Self::assemble(functions, exports, boundary, vec![], None)
    }
    fn assemble(
        functions: Vec<ValidatedFunction>,
        exports: Vec<Export>,
        boundary: Boundary,
        capabilities: Vec<HostCapability>,
        external: Option<ExternalAbi>,
    ) -> Result<Self, UnitError> {
        if functions.is_empty() {
            return Err(UnitError::NoFunctions);
        }
        if exports.is_empty() {
            return Err(UnitError::NoExports);
        }
        let mut names = BTreeSet::new();
        for e in &exports {
            let function = functions
                .get(e.function.0)
                .ok_or(UnitError::UnknownFunction(e.function))?;
            if function
                .function
                .parameters
                .iter()
                .copied()
                .chain(std::iter::once(function.function.result))
                .any(|ty| {
                    matches!(
                        ty,
                        Type::WireRecord(_) | Type::OptionalWireRecord(_) | Type::WireVector(_)
                    )
                })
            {
                return Err(UnitError::WireExport(e.function));
            }
            if function
                .function
                .parameters
                .iter()
                .copied()
                .chain(std::iter::once(function.function.result))
                .any(|ty| matches!(ty, Type::Result(_)))
            {
                return Err(UnitError::ResultExport(e.function));
            }
            if e.name.is_empty() {
                return Err(UnitError::EmptyExport);
            }
            if !names.insert(e.name.clone()) {
                return Err(UnitError::DuplicateExport(e.name.clone()));
            }
        }
        let profile = functions[0].profile();
        for (index, function) in functions.iter().enumerate().skip(1) {
            if function.profile() != profile {
                return Err(UnitError::MixedPointerProfile {
                    function: FunctionId(index),
                    expected: profile,
                    actual: function.profile(),
                });
            }
        }
        let records = Arc::clone(&functions[0].records);
        let enums = Arc::clone(&functions[0].enums);
        Ok(Self {
            functions,
            exports,
            boundary,
            records,
            enums,
            capabilities,
            external,
            payload_views: vec![],
        })
    }
    /// Show these records as payload enums at the export boundary. Each view
    /// must name a record whose field 0 is a `u32` tag and whose other fields
    /// are scalars, each read by exactly one variant.
    pub fn with_payload_views(
        mut self,
        views: Vec<(RecordId, PayloadView)>,
    ) -> Result<Self, String> {
        for (id, view) in &views {
            let layout = self
                .records
                .get(id.0)
                .ok_or("unknown payload view record")?;
            if layout.fields.first().map(|f| f.ty) != Some(Type::UInt(crate::UInt::U32))
                || view.variants.is_empty()
                || view.variants.len() > 256
            {
                return Err("payload view needs a u32 tag field and 1 to 256 variants".into());
            }
            let mut used = vec![false; layout.fields.len()];
            used[0] = true;
            for (_, fields) in &view.variants {
                for (_, slot) in fields {
                    let Some(seen) = used.get_mut(*slot) else {
                        return Err("payload view slot out of range".into());
                    };
                    if *seen
                        || !matches!(
                            layout.fields[*slot].ty,
                            Type::UInt(crate::UInt::U32 | crate::UInt::U8) | Type::Bool
                        )
                    {
                        return Err("payload view slots must be distinct scalars".into());
                    }
                    *seen = true;
                }
            }
            if used.iter().any(|seen| !seen) {
                return Err("payload view leaves a record slot unread".into());
            }
        }
        if views
            .iter()
            .enumerate()
            .any(|(i, (id, _))| views[..i].iter().any(|(j, _)| j == id))
        {
            return Err("duplicate payload view".into());
        }
        self.payload_views = views;
        Ok(self)
    }
    pub fn payload_view(&self, id: RecordId) -> Option<&PayloadView> {
        self.payload_views
            .iter()
            .find(|(r, _)| *r == id)
            .map(|(_, v)| v)
    }
    /// All admitted members use this one explicit target pointer width.
    pub fn profile(&self) -> PointerWidth {
        self.functions[0].profile()
    }
    /// Create a fresh typed storage context. Handles are internal interpreter
    /// identities, not a new public JavaScript boundary requirement.
    pub fn record_storage(&self) -> crate::RecordStorage {
        crate::RecordStorage::new(
            Arc::clone(&self.records),
            Arc::clone(&self.enums),
            self.profile(),
        )
    }
    pub fn records(&self) -> &[RecordLayout] {
        &self.records
    }
    pub fn enums(&self) -> &[EnumLayout] {
        &self.enums
    }
    pub fn host_capabilities(&self) -> &[HostCapability] {
        &self.capabilities
    }
    pub fn external_abi(&self) -> Option<&ExternalAbi> {
        self.external.as_ref()
    }
    pub fn functions(&self) -> &[ValidatedFunction] {
        &self.functions
    }
    pub fn exports(&self) -> &[Export] {
        &self.exports
    }
    pub fn boundary(&self) -> Boundary {
        self.boundary
    }
    pub fn signature(&self, id: FunctionId) -> Option<(&[Type], Type)> {
        self.functions
            .get(id.0)
            .map(|f| (f.ir().parameters.as_slice(), f.ir().result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn record_handles_cannot_be_repackaged_without_their_layout_context() {
        let raw = Function {
            parameters: vec![Type::Record(crate::RecordId(0))],
            result: Type::Record(crate::RecordId(0)),
            blocks: vec![crate::Block {
                parameters: vec![(crate::ValueId(0), Type::Record(crate::RecordId(0)))],
                instructions: vec![],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate_with_records(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![crate::RecordLayout { fields: vec![] }],
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
    #[test]
    fn called_handles_cannot_be_repackaged_under_a_different_context() {
        let raw = Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![crate::Block {
                parameters: vec![],
                instructions: vec![crate::Instruction {
                    result: crate::ValueId(0),
                    operation: crate::Operation::Call {
                        function: FunctionId(0),
                        arguments: vec![],
                    },
                }],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
    #[test]
    fn host_units_cannot_be_repackaged_without_their_capability_table() {
        let raw = Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![crate::Block {
                parameters: vec![],
                instructions: vec![crate::Instruction {
                    result: crate::ValueId(0),
                    operation: crate::Operation::HostCall {
                        capability: crate::HostCapabilityId(0),
                        arguments: vec![],
                    },
                }],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate_with_hosts(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![],
            vec![],
            vec![crate::HostCapability {
                name: "tick".into(),
                parameters: vec![],
                result: Type::Unit,
            }],
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
}
