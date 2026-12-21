//! The independently checked LLBC source evidence for external effects.
use super::{SourceFiles, Witness, short};
use crate::compilation::{HostMapping, compile_hosted_llbc_external};
use crate::sha256_hex;
use core_ir::{
    CompilationUnit, ExternalEffect, ExternalType, FunctionId, HostCapability, PointerWidth,
    RecordAccess, RecordId, Type, UInt,
};
use serde_json::{Value, json};

pub(super) struct Evidence {
    pub(super) unit: CompilationUnit,
    pub(super) root: RecordId,
    pub(super) host: HostCapability,
    pub(super) binding: HostMapping,
}
fn source_nominals(
    input: &[u8],
    root: &str,
    vector_field: usize,
) -> Result<(String, String), String> {
    let source: crate::llbc::wire::File =
        serde_json::from_slice(input).map_err(|error| error.to_string())?;
    let definitions = &source.translated;
    let decls = definitions["fun_decls"]
        .as_array()
        .ok_or("drain supplemental source has no declarations")?;
    let name = |entry: &Value| {
        entry["item_meta"]["name"]
            .as_array()
            .and_then(|parts| parts.last())
            .and_then(|last| last["Ident"][0].as_str().map(str::to_owned))
    };
    let mut roots = decls
        .iter()
        .filter(|decl| name(decl).as_deref() == Some(root));
    let source_root = roots
        .next()
        .ok_or("drain supplemental source has no matching root")?;
    if roots.next().is_some() {
        return Err("drain supplemental source has multiple matching roots".into());
    }
    let declared = |id: &Value| -> Result<&Value, String> {
        let id = id
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("drain supplemental record lacks its nominal ID")?;
        definitions["type_decls"]
            .get(id)
            .filter(|entry| entry["def_id"] == id)
            .ok_or_else(|| "drain supplemental record lacks its exact declaration".into())
    };
    let outer = declared(
        &source_root["signature"]["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"],
    )?;
    let entry = declared(
        &outer["kind"]["Struct"][vector_field]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]
            ["Adt"]["id"],
    )?;
    Ok((
        name(outer).ok_or("drain supplemental record lacks its source name")?,
        name(entry).ok_or("drain supplemental element lacks its source name")?,
    ))
}

pub(super) fn verify(witness: &Witness, files: SourceFiles<'_>) -> Result<Evidence, String> {
    let input = files.llbc;
    let table = files.bindings;
    let name = short(&witness.root);
    let manifest = serde_json::to_vec(&json!({
        "roots":[name], "exports":[{"name":name,"function":0}], "boundary":"checked_rust_scalars"
    }))
    .map_err(|err| err.to_string())?;
    let (unit, targets) = compile_hosted_llbc_external(input, &manifest, table)?;
    let abi = targets
        .external
        .ok_or("drain supplemental source lacks the checked live ABI")?;
    let [function] = abi.roots.as_slice() else {
        return Err("drain supplemental source must have one checked root".into());
    };
    if unit.profile() != PointerWidth::Bits64
        || *function != FunctionId(0)
        || unit.exports().len() != 1
        || unit.external_abi() != Some(&abi)
    {
        return Err("drain supplemental source has the wrong checked root or target".into());
    }
    let Some((
        [
            Type::External(ExternalType::Record {
                record: root,
                access: RecordAccess::ReadWrite,
            }),
        ],
        Type::Unit,
    )) = unit.signature(*function)
    else {
        return Err("drain supplemental source lacks the original writable Unit schedule".into());
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.effect).collect();
    use ExternalEffect::{CallU32Field, CaptureVector, LengthPositive, RemoveFirst};
    use RecordAccess::{ReadOnly, ReadWrite};
    let [
        CaptureVector {
            record: read,
            field: read_field,
            access: ReadOnly,
        },
        LengthPositive { element },
        CaptureVector {
            record: write,
            field: write_field,
            access: ReadWrite,
        },
        RemoveFirst { element: removed },
        CallU32Field {
            record: consumed,
            field: host_field,
            checked_host,
        },
    ] = effects.as_slice()
    else {
        return Err("drain supplemental source lacks the ordered live effects".into());
    };
    if read != root
        || write != root
        || read_field != write_field
        || *read_field != witness.vector_field
        || removed != element
        || consumed != element
        || *host_field != witness.raw_field
    {
        return Err("Aeneas drain fields disagree with the checked LLBC live provenance".into());
    }
    let layout_fields = |record: core_ir::RecordId| {
        unit.records()[record.0]
            .fields
            .iter()
            .map(|field| field.name.clone())
            .collect::<Vec<_>>()
    };
    let (root_name, item_name) = source_nominals(input, name, *read_field)?;
    if layout_fields(*root) != witness.fields
        || layout_fields(*element) != witness.element_fields
        || root_name != short(&witness.record)
        || item_name != short(&witness.element)
    {
        return Err("Aeneas drain nominal layout disagrees with the checked LLBC source".into());
    }
    let binding = targets
        .imports
        .iter()
        .find(|binding| binding.capability == *checked_host)
        .ok_or("drain target has no authorized unary host binding")?;
    let host = unit
        .host_capabilities()
        .get(checked_host.0)
        .ok_or("drain target lacks its host")?;
    if host.name != short(&witness.host)
        || binding.exported_name != short(&witness.host)
        || host.parameters != [Type::UInt(UInt::U32)]
        || host.result != Type::Unit
    {
        return Err("Aeneas drain host disagrees with the original authorized binding".into());
    }
    let root = *root;
    let host = host.clone();
    let binding = HostMapping {
        capability: binding.capability,
        specifier: binding.specifier.clone(),
        exported_name: binding.exported_name.clone(),
    };
    Ok(Evidence {
        unit,
        root,
        host,
        binding,
    })
}

pub(super) fn receipt(witness: &Witness, witness_bytes: &[u8], binding: &HostMapping) -> Value {
    json!({
        "kind": "checked-llbc-live-drain-provenance-v1",
        "witness_sha256": sha256_hex(witness_bytes),
        "root": witness.root, "record": witness.record, "element": witness.element,
        "vector_field": witness.vector_field, "raw_field": witness.raw_field,
        "host": witness.host, "host_module": binding.specifier, "host_export": binding.exported_name,
        "effects": ["capture_length_vector", "read_length", "capture_removal_vector",
            "checked_remove_zero", "read_removed_u32_and_call_authorized_host"],
    })
}
