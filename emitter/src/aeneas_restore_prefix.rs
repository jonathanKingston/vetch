//! Compiler-owned mount storage replay and an adapter for the original live
//! LLBC restore body. After this prefix, route receives an owned Model.
use crate::sha256_hex;
use crate::{
    aeneas_drain::{LayoutTables, SourceFiles},
    compilation::{HostTargets, aeneas_live::Registry},
    llbc_unit::aeneas_restore::{MountTarget, checked_mount},
};
use core_ir as c;
use serde::Deserialize;

mod owned;
mod relocate;
pub(crate) use owned::check_storage;
use relocate::Relocation;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    artifacts: Artifacts,
    mount: String,
    reader: String,
    restore: String,
    empty: String,
    model: String,
    snapshot: String,
    key: String,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(crate) struct Artifacts {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
    bindings: Stamp,
}

impl Artifacts {
    pub(crate) fn matches(&self, files: SourceFiles<'_>) -> bool {
        self.lean.matches(files.lean)
            && self.lean_object.matches(files.lean_object)
            && self.llbc.matches(files.llbc)
            && self.bindings.matches(files.bindings)
    }
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    pub(crate) fn matches(&self, data: &[u8]) -> bool {
        self.bytes == data.len() && self.sha256 == sha256_hex(data)
    }
}

pub struct CheckedRestorePrefix {
    declaration: String,
    source: MountTarget,
    reader: c::HostCapabilityId,
    restore: c::FunctionId,
    empty: c::FunctionId,
    snapshot: c::RecordId,
    model: c::RecordId,
    key: String,
}

/// Compare against bytes independently derived by the compiler-owned original
/// Lean replay. In particular, supplying two copies of an input witness does
/// not establish replay.
pub fn prepare(
    witness: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
) -> Result<CheckedRestorePrefix, String> {
    if witness != trusted_replay {
        return Err("Aeneas restore needs the exact trusted mount prefix replay".into());
    }
    let plan: Witness = serde_json::from_slice(witness).map_err(|err| err.to_string())?;
    if plan.format != "aeneas-live-restore-prefix-v1"
        || plan.key.is_empty()
        || !plan.artifacts.matches(files)
    {
        return Err("Aeneas restore prefix differs from its checked source or host bytes".into());
    }
    let llbc = serde_json::from_slice(files.llbc).map_err(|err| err.to_string())?;
    let source = checked_mount(&llbc, &plan.mount, files.bindings)?;
    let find_record = |name: &str| {
        let mut matches = source.records.iter().filter(|(_, value)| *value == name);
        match (matches.next(), matches.next()) {
            (Some((&id, _)), None) => Ok(id),
            _ => Err("Aeneas restore requires an original nominal record"),
        }
    };
    let snapshot = find_record(&plan.snapshot)?;
    let model = find_record(&plan.model)?;
    let restore = *source
        .functions
        .get(&plan.restore)
        .ok_or("missing original wire restore")?;
    let empty = *source
        .functions
        .get(&plan.empty)
        .ok_or("missing original empty model")?;
    let reader = *source
        .hosts
        .get(&plan.reader)
        .ok_or("missing original storage reader")?;
    if source.unit.signature(restore)
        != Some((&[c::Type::WireRecord(snapshot)], c::Type::Record(model)))
        || source.unit.signature(empty) != Some((&[], c::Type::Record(model)))
        || source
            .unit
            .host_capabilities()
            .get(reader.0)
            .is_none_or(|host| {
                host.parameters != [c::Type::Str]
                    || host.result != c::Type::OptionalWireRecord(snapshot)
            })
        || !source
            .bindings
            .wire_imports
            .iter()
            .any(|target| target.capability == reader)
        || !mount_edge(&source, reader, restore, empty, &plan.key)
    {
        return Err("approved LLBC mount differs at its storage read or restore dispatch".into());
    }
    Ok(CheckedRestorePrefix {
        declaration: plan.mount,
        source,
        reader,
        restore,
        empty,
        snapshot,
        model,
        key: plan.key,
    })
}

fn mount_edge(
    source: &MountTarget,
    read: c::HostCapabilityId,
    restore: c::FunctionId,
    empty: c::FunctionId,
    key: &str,
) -> bool {
    let blocks = &source.unit.functions()[0].ir().blocks;
    let Some(entry) = blocks.first() else {
        return false;
    };
    let c::Terminator::MatchOptionalRecord { option, some, none } = &entry.terminator else {
        return false;
    };
    let [
        c::Instruction {
            result: literal,
            operation: c::Operation::Literal(c::Value::Str(text)),
        },
        c::Instruction {
            result: moved_key,
            operation: c::Operation::Copy(from),
        },
        c::Instruction {
            result: loaded,
            operation:
                c::Operation::HostCall {
                    capability,
                    arguments,
                },
        },
    ] = entry.instructions.as_slice()
    else {
        return false;
    };
    if text.as_ref() != key
        || from != literal
        || loaded != option
        || *capability != read
        || arguments.as_slice() != [*moved_key]
    {
        return false;
    }
    let Some(yes) = blocks.get(some.target.0) else {
        return false;
    };
    let Some(no) = blocks.get(none.target.0) else {
        return false;
    };
    let Some((payload, _)) = yes.parameters.first() else {
        return false;
    };
    matches!(yes.instructions.as_slice(),
        [c::Instruction { operation: c::Operation::Call { function, arguments }, .. }, ..]
        if *function == restore && arguments.as_slice() == [*payload])
        && matches!(no.instructions.first(),
            Some(c::Instruction { operation: c::Operation::Call { function, arguments }, .. })
            if *function == empty && arguments.is_empty())
}

/// A validated fragment can be appended to the caller's registry with its
/// existing nominal IDs and checked host mappings. No output borrows the wire.
impl CheckedRestorePrefix {
    pub(crate) fn declaration(&self) -> &str {
        &self.declaration
    }

    /// Enroll the private storage prefix before mounting the caller's route.
    /// The returned ID takes no arguments and returns the original owned Model.
    pub fn append_to(&self, registry: &mut Registry<'_>) -> Result<c::FunctionId, String> {
        if registry.profile != c::PointerWidth::Bits64 {
            return Err("Aeneas restore prefix requires the original 64-bit profile".into());
        }
        let first = c::FunctionId(registry.program.functions.len());
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let bodies = self.lower(&layouts, &registry.capabilities, &registry.targets, first)?;
        registry.program.functions.extend(bodies);
        Ok(first)
    }

    fn lower(
        &self,
        layouts: &LayoutTables<'_>,
        capabilities: &[c::HostCapability],
        targets: &HostTargets,
        first: c::FunctionId,
    ) -> Result<Vec<c::Function>, String> {
        let mut relocation = Relocation::new(&self.source, layouts, capabilities, targets, first);
        let model = relocation.record(self.model)?;
        let snapshot = relocation.record(self.snapshot)?;
        let reader = relocation.host(self.reader)?;
        let restore = relocation.function(self.restore)?;
        let empty = relocation.function(self.empty)?;
        let mut bodies = relocation.lower()?;
        bodies.insert(
            0,
            prefix(reader, restore, empty, snapshot, model, &self.key),
        );
        check_storage(&bodies, capabilities, layouts.records, first, model)?;
        Ok(bodies)
    }
}

fn prefix(
    reader: c::HostCapabilityId,
    restore: c::FunctionId,
    empty: c::FunctionId,
    snapshot: c::RecordId,
    model: c::RecordId,
    key: &str,
) -> c::Function {
    let local = c::ValueId;
    let edge = |target| c::Edge {
        target: c::BlockId(target),
        arguments: vec![],
    };
    let instruction = |result, operation| c::Instruction {
        result: local(result),
        operation,
    };
    let returned = |result, function, arguments: Vec<c::ValueId>| c::Block {
        parameters: if arguments.is_empty() {
            vec![]
        } else {
            vec![(local(2), c::Type::WireRecord(snapshot))]
        },
        instructions: vec![instruction(
            result,
            c::Operation::Call {
                function,
                arguments,
            },
        )],
        terminator: c::Terminator::Return(local(result)),
    };
    c::Function {
        parameters: vec![],
        result: c::Type::Record(model),
        blocks: vec![
            c::Block {
                parameters: vec![],
                instructions: vec![
                    instruction(0, c::Operation::Literal(c::Value::Str(key.into()))),
                    instruction(
                        1,
                        c::Operation::HostCall {
                            capability: reader,
                            arguments: vec![local(0)],
                        },
                    ),
                ],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: local(1),
                    some: edge(1),
                    none: edge(2),
                },
            },
            returned(3, restore, vec![local(2)]),
            returned(4, empty, vec![]),
        ],
    }
}

#[cfg(test)]
mod tests;
