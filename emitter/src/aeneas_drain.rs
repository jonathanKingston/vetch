//! A checked functional drain can opt in to the existing live external ABI.
use crate::sha256_hex;
use crate::{
    compilation::{HostMapping, HostTargets},
    external_core::{DrainLayout, lower_drain_root},
};
use core_ir as c;
use serde::Deserialize;
use serde_json::Value;

pub(crate) mod layout;
mod live;
pub use layout::LayoutTables;

#[derive(Clone, Copy)]
pub struct SourceFiles<'a> {
    pub lean: &'a [u8],
    pub lean_object: &'a [u8],
    pub llbc: &'a [u8],
    pub bindings: &'a [u8],
}

pub struct DrainArtifacts<'a> {
    pub witness: &'a [u8],
    pub layout: &'a [u8],
    pub live_provenance: &'a [u8],
    pub source: SourceFiles<'a>,
}

/// Evidence from the caller's trusted Lean driver, which independently
/// elaborated the original imported declarations and derived these bytes.
/// Never populate this from untrusted artifact or manifest claims.
pub struct FunctionalReplay<'a> {
    pub witness: &'a [u8],
    pub layout: &'a [u8],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    target: String,
    artifacts: Stamps,
    root: String,
    #[serde(rename = "loop")]
    loop_decl: String,
    body: String,
    record: String,
    fields: Vec<String>,
    vector_field: usize,
    element: String,
    element_fields: Vec<String>,
    raw_field: usize,
    remove: String,
    consume: String,
    host: String,
    index: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Stamps {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
    bindings: Stamp,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    fn check(&self, data: &[u8], label: &str) -> Result<(), String> {
        if data.len() != self.bytes || sha256_hex(data) != self.sha256 {
            return Err(format!(
                "drain {label} bytes differ from the source witness"
            ));
        }
        Ok(())
    }
}

fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

impl Witness {
    fn decode(bytes: &[u8], files: SourceFiles<'_>) -> Result<Self, String> {
        let witness: Self = serde_json::from_slice(bytes).map_err(|err| err.to_string())?;
        witness.artifacts.lean.check(files.lean, "Lean source")?;
        witness
            .artifacts
            .lean_object
            .check(files.lean_object, "Lean object")?;
        witness.artifacts.llbc.check(files.llbc, "LLBC")?;
        witness
            .artifacts
            .bindings
            .check(files.bindings, "host binding")?;
        if witness.format != "aeneas-external-drain-v1"
            || witness.target != "live-drain-unit"
            || witness.index != 0
            || !witness.remove.ends_with(".alloc.vec.Vec.remove")
            || witness.loop_decl == witness.root
            || witness.body == witness.loop_decl
            || witness.consume == witness.host
        {
            return Err("invalid Aeneas drain witness envelope".into());
        }
        Ok(witness)
    }
}

/// Recompute just the auxiliary LLBC evidence. This does not authenticate
/// functional declarations and cannot grant public Aeneas admission.
pub fn verify_live_provenance(witness: &[u8], files: SourceFiles<'_>) -> Result<Value, String> {
    let decoded = Witness::decode(witness, files)?;
    let evidence = live::verify(&decoded, files)?;
    Ok(live::receipt(&decoded, witness, &evidence.binding))
}

pub struct CheckedDrain {
    witness: Witness,
    guard: layout::Shape,
    authorized: c::HostCapability,
    binding: HostMapping,
}

/// Join the trusted functional replay to exact source/host bytes and freshly
/// validate its independently supplied live-effect evidence. The latter
/// supplies observation and failure order omitted by functional Result.
pub fn prepare_drain(
    input: DrainArtifacts<'_>,
    replay: FunctionalReplay<'_>,
) -> Result<CheckedDrain, String> {
    if input.witness != replay.witness || input.layout != replay.layout {
        return Err(
            "Aeneas drain requires exact trusted functional witness and layout replay".into(),
        );
    }
    let witness = Witness::decode(input.witness, input.source)?;
    let evidence = live::verify(&witness, input.source)?;
    let supplied: Value =
        serde_json::from_slice(input.live_provenance).map_err(|err| err.to_string())?;
    if supplied != live::receipt(&witness, input.witness, &evidence.binding) {
        return Err(
            "Aeneas drain live provenance receipt differs from the independently checked source"
                .into(),
        );
    }
    let layout: layout::Document =
        serde_json::from_slice(input.layout).map_err(|err| err.to_string())?;
    if layout.format != "aeneas-live-drain-layout-v1"
        || layout.root != witness.root
        || layout
            .record
            .drain_element(witness.vector_field, witness.raw_field)
            != Some((witness.record.as_str(), witness.element.as_str()))
    {
        return Err("Aeneas drain layout is not the proven functional root and removed row".into());
    }
    if !layout.record.matches(
        c::Type::Record(evidence.root),
        &layout::Compare {
            records: evidence.unit.records(),
            enums: evidence.unit.enums(),
            nominal: None,
        },
    ) {
        return Err("Aeneas drain declaration and checked LLBC public guard differ".into());
    }
    Ok(CheckedDrain {
        witness,
        guard: layout.record,
        authorized: evidence.host,
        binding: evidence.binding,
    })
}

impl CheckedDrain {
    pub fn declaration(&self) -> &str {
        &self.witness.root
    }

    pub fn app_nominal(&self) -> &str {
        &self.witness.record
    }

    pub(crate) fn checked_host(&self) -> (&HostMapping, &c::HostCapability) {
        (&self.binding, &self.authorized)
    }

    /// Append one checked live root to the caller's combined Aeneas layout
    /// and host registry. The exact qualified App name is necessary to share
    /// the public guard with other roots. A similar layout does not suffice.
    pub fn lower(
        &self,
        layouts: &LayoutTables<'_>,
        host: &HostMapping,
        function: c::FunctionId,
        capabilities: &mut Vec<c::HostCapability>,
        abi: &mut c::ExternalAbi,
    ) -> Result<c::Function, String> {
        let root = *layouts
            .record_ids
            .get(&self.witness.record)
            .ok_or("Aeneas drain is missing its original App declaration layout")?;
        let element = *layouts
            .record_ids
            .get(&self.witness.element)
            .ok_or("Aeneas drain is missing its original removed-row declaration layout")?;
        if root == element
            || !self.guard.matches(
                c::Type::Record(root),
                &layout::Compare {
                    records: layouts.records,
                    enums: layouts.enums,
                    nominal: Some(layouts),
                },
            )
        {
            return Err(
                "Aeneas drain combined nominal layout differs from the functional declaration"
                    .into(),
            );
        }
        if host.specifier != self.binding.specifier
            || host.exported_name != self.binding.exported_name
            || capabilities.get(host.capability.0) != Some(&self.authorized)
            || abi
                .capabilities
                .iter()
                .any(|effect| effect.id == host.capability)
        {
            return Err("Aeneas drain requires its original authorized ordinary host".into());
        }
        if abi.roots.contains(&function) {
            return Err("Aeneas drain root is already registered".into());
        }
        Ok(lower_drain_root(
            DrainLayout {
                root,
                vector_field: self.witness.vector_field,
                element,
                host_field: self.witness.raw_field,
            },
            host.capability,
            function,
            capabilities,
            abi,
        ))
    }

    /// Verify the one-root unit independently of combined manifest admission.
    /// Layout IDs and the function are allocated from Aeneas data here.
    pub fn compile(&self, export: &str) -> Result<(c::CompilationUnit, HostTargets), String> {
        let layouts = layout::Owned::new(&self.guard)?;
        let mut caps = vec![self.authorized.clone()];
        let binding = HostMapping {
            capability: c::HostCapabilityId(0),
            specifier: self.binding.specifier.clone(),
            exported_name: self.binding.exported_name.clone(),
        };
        let mut abi = c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        };
        let id = c::FunctionId(0);
        let function = self.lower(&layouts.tables(), &binding, id, &mut caps, &mut abi)?;
        let unit = c::CompilationUnit::validate_with_external_hosts(
            vec![function],
            vec![c::Export {
                name: export.to_owned(),
                function: id,
            }],
            c::PointerWidth::Bits64,
            layouts.records,
            layouts.enums,
            caps,
            abi.clone(),
        )
        .map_err(|error| error.to_string())?;
        Ok((
            unit,
            HostTargets {
                imports: vec![binding],
                external: Some(abi),
                ..HostTargets::default()
            },
        ))
    }
}

#[cfg(test)]
mod tests;
