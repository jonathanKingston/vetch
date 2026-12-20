//! Link Aeneas's typed opaque inputs against the original checked Rust host ABI.
use super::{Document, Result, Scalar};
use crate::{
    compilation::{HostMapping, HostTargets},
    llbc as l, llbc_host_capabilities,
    scalar_core::{owned_text, promoted_str, vectors},
};
use core_ir as c;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

mod provenance;
mod sequence;
pub(super) mod static_text;
pub(super) mod values;

pub(super) fn check_dependency_sources(
    doc: &Document,
    source: &l::Source,
    authorized: &[u8],
    namespace: &str,
    lean: &str,
) -> Result<()> {
    let approved = llbc_host_capabilities::resolve(source, authorized)?;
    for host in &doc.hosts {
        let witness = approved
            .iter()
            .find(|item| item.symbol == host.symbol)
            .ok_or(HOST)?;
        let original = source
            .translated
            .fun_decls
            .get(witness.declaration)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == witness.declaration)
            .ok_or(HOST)?;
        if !provenance::matches(host, namespace, source, original, lean) {
            return Err(HOST.into());
        }
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Declaration {
    name: String,
    symbol: String,
    parameters: Vec<Scalar>,
    result: Scalar,
}

pub(super) struct Binding {
    pub(super) capability: c::HostCapabilityId,
    pub(super) result: c::Type,
}

#[derive(Default)]
pub(super) struct Linked {
    pub(super) calls: BTreeMap<String, Binding>,
    pub(super) capabilities: Vec<c::HostCapability>,
    pub(super) targets: HostTargets,
    pub(super) wire_roots: Vec<c::RecordId>,
}

const HOST: &str = "Aeneas host call requires the original authorized declaration and signature";

struct Source<'a> {
    namespace: &'a str,
    source_crate: &'a str,
    document: &'a Document,
    records: BTreeMap<l::Id, &'a l::TypeDeclaration>,
    text: owned_text::Intrinsics,
    vectors: vectors::Intrinsics,
}

fn name_matches(
    qualified: &str,
    namespace: &str,
    source_crate: &str,
    rust: &[l::PathPart],
) -> bool {
    super::qualified_rust_path(namespace, source_crate, rust).as_deref() == Some(qualified)
}

impl Source<'_> {
    fn check_result(
        &self,
        functional: c::Type,
        rust: &l::Type,
        witness: &llbc_host_capabilities::SchemaWitness,
    ) -> Result<c::Type> {
        match functional {
            c::Type::Option(c::OptionPayload::String) if witness.contract == "?text" => {
                let l::Type::Adt(option) = rust else {
                    return Err(HOST.into());
                };
                let declaration = self.records.get(&option.id).ok_or(HOST)?;
                let payload = l::option_schema::payload(declaration, option)?.ok_or(HOST)?;
                self.check_type(c::Type::String, payload.get(), 8)?;
                Ok(functional)
            }
            c::Type::OptionalRecord(record) if witness.contract.starts_with("?{") => {
                let l::Type::Adt(option) = rust else {
                    return Err(HOST.into());
                };
                let declaration = self.records.get(&option.id).ok_or(HOST)?;
                let payload = l::option_schema::payload(declaration, option)?.ok_or(HOST)?;
                self.check_type(c::Type::Record(record), payload.get(), 8)?;
                Ok(c::Type::OptionalWireRecord(record))
            }
            c::Type::Unit | c::Type::Bool | c::Type::UInt(c::UInt::U32) | c::Type::String => {
                self.check_type(functional, rust, 8)?;
                Ok(functional)
            }
            _ => Err(HOST.into()),
        }
    }

    fn check_type(&self, functional: c::Type, rust: &l::Type, depth: usize) -> Result<()> {
        let next = depth.checked_sub(1).ok_or(HOST)?;
        let exact = match (functional, rust) {
            (
                c::Type::UInt(c::UInt::U32),
                l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))),
            ) => width == "U32",
            (c::Type::Bool, l::Type::Scalar(l::Scalar::Bool)) => true,
            (c::Type::Unit, l::Type::Adt(adt)) => adt.builtin.as_deref() == Some("Tuple"),
            (c::Type::Str, rust) => promoted_str::is_str(rust),
            (c::Type::String, rust) => self.text.is_string(rust),
            (c::Type::Vector(element), rust) => {
                let rust = self.vectors.element(rust)?.ok_or(HOST)?;
                self.check_type(element.ty(), rust.get(), next)?;
                true
            }
            (c::Type::Record(id), l::Type::Adt(adt)) => {
                let rust = self.records.get(&adt.id).ok_or(HOST)?;
                let record = self.document.records.get(id.0).ok_or(HOST)?;
                let l::RecordKind::Struct(fields) =
                    serde_json::from_value(rust.kind.clone()).map_err(|_| HOST)?;
                if !name_matches(
                    &record.name,
                    self.namespace,
                    self.source_crate,
                    &rust.item_meta.name,
                ) || record.fields.len() != fields.len()
                {
                    return Err(HOST.into());
                }
                for (actual, expected) in record.fields.iter().zip(fields) {
                    if actual.name != expected.name {
                        return Err(HOST.into());
                    }
                    self.check_type(actual.ty.core(), expected.ty.get(), next)?;
                }
                true
            }
            _ => false,
        };
        exact.then_some(()).ok_or_else(|| HOST.into())
    }
}

pub(super) fn link(
    doc: &Document,
    source: &l::Source,
    authorized: &[u8],
    roots: &[String],
) -> Result<Linked> {
    let namespace = roots
        .first()
        .and_then(|root| root.split_once('.'))
        .ok_or(HOST)?
        .0;
    if source.translated.crate_name.is_empty() {
        return Err(HOST.into());
    }
    if doc.hosts.is_empty() || doc.hosts.len() > 256 {
        return Err("hosted Aeneas requires a bounded nonempty host inventory".into());
    }
    let approved = llbc_host_capabilities::resolve(source, authorized)?;
    let metadata = Source {
        namespace,
        source_crate: &source.translated.crate_name,
        document: doc,
        records: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        text: owned_text::Intrinsics::identify(source)?,
        vectors: vectors::Intrinsics::identify(source)?,
    };
    let mut linked = Linked::default();
    let mut used_symbols = BTreeSet::new();
    for spec in &doc.hosts {
        let witness = approved
            .iter()
            .find(|entry| entry.symbol == spec.symbol)
            .ok_or(HOST)?;
        let declaration = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == witness.declaration)
            .ok_or(HOST)?;
        if !name_matches(
            &spec.name,
            namespace,
            metadata.source_crate,
            &declaration.item_meta.name,
        ) || !used_symbols.insert(&spec.symbol)
            || linked.calls.contains_key(&spec.name)
            || doc
                .functions
                .iter()
                .any(|function| function.name == spec.name)
        {
            return Err(HOST.into());
        }
        let signature: l::Signature =
            serde_json::from_value(declaration.signature.clone()).map_err(|_| HOST)?;
        if spec.parameters.len() != signature.inputs.len() {
            return Err(HOST.into());
        }
        let result =
            metadata.check_result(spec.result.core(), signature.output.get(), &witness.result)?;
        let mut owned = false;
        let mut parameters = Vec::with_capacity(spec.parameters.len());
        for (functional, original) in spec.parameters.iter().zip(signature.inputs) {
            let ty = functional.core();
            let original = match original.get() {
                l::Type::Ref(_, inner, l::Mutability::Shared) => {
                    if !matches!(ty, c::Type::Str | c::Type::Record(_)) {
                        return Err(HOST.into());
                    }
                    owned |= matches!(ty, c::Type::Record(_));
                    inner.get()
                }
                original
                    if matches!(
                        ty,
                        c::Type::Bool | c::Type::UInt(c::UInt::U32) | c::Type::String
                    ) =>
                {
                    original
                }
                _ => return Err(HOST.into()),
            };
            metadata.check_type(ty, original, 8)?;
            parameters.push(ty);
        }
        let capability = c::HostCapabilityId(linked.capabilities.len());
        linked.capabilities.push(c::HostCapability {
            name: witness.symbol.clone(),
            parameters,
            result,
        });
        linked
            .calls
            .insert(spec.name.clone(), Binding { capability, result });
        let targets = if let c::Type::OptionalWireRecord(record) = result {
            if owned {
                return Err(HOST.into());
            }
            if !linked.wire_roots.contains(&record) {
                linked.wire_roots.push(record);
            }
            &mut linked.targets.wire_imports
        } else if owned {
            &mut linked.targets.owned_imports
        } else {
            &mut linked.targets.imports
        };
        targets.push(HostMapping {
            capability,
            specifier: witness.target_module.clone(),
            exported_name: witness.target_export.clone(),
        });
    }
    Ok(linked)
}
