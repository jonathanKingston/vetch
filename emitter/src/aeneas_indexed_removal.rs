//! Bind exact functional indexed-removal roles to checked live Core removal.
use crate::sha256_hex;
use crate::{
    aeneas_core::qualified_rust_path,
    aeneas_drain::{
        LayoutTables,
        layout::{Compare, Shape},
    },
    compilation::aeneas_live::Registry,
    external_core::{Effects, U32, indexed_removal},
    llbc as l,
    scalar_core::vectors::bounded_map::indexed_removal::{
        Clear,
        change::{Change, Wrapper, change, wrapper},
        clear,
    },
};
use core_ir as c;
use serde::Deserialize;
use std::collections::BTreeMap;

const SOURCE: &str = "Aeneas indexed removal differs from its exact source and live roles";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    fn matches(&self, bytes: &[u8]) -> bool {
        self.bytes == bytes.len() && self.sha256 == sha256_hex(bytes)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(crate) struct Artifacts {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
}

impl Artifacts {
    pub(crate) fn matches(&self, files: crate::aeneas_set_all::SourceFiles<'_>) -> bool {
        self.lean.matches(files.lean)
            && self.lean_object.matches(files.lean_object)
            && self.llbc.matches(files.llbc)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Role {
    declaration: String,
    #[serde(rename = "loop")]
    loop_name: String,
    body: String,
}

impl Role {
    fn worker(&self) -> Option<&str> {
        let worker = self.loop_name.strip_suffix("_loop")?;
        (self.body == format!("{}.body", self.loop_name)).then_some(worker)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    artifacts: Artifacts,
    layout: Shape,
    vector_field: usize,
    id_field: usize,
    done_field: usize,
    cursor_bits: u8,
    index_bits: u8,
    remove: Role,
    clear: Role,
    vec_remove: String,
}

impl Witness {
    fn records(&self) -> Option<(&str, &str)> {
        let Shape::Record {
            nominal: model,
            fields,
        } = &self.layout
        else {
            return None;
        };
        let Shape::Vector { element } = &fields.get(self.vector_field)?.kind else {
            return None;
        };
        let Shape::Record {
            nominal: row,
            fields,
        } = element.as_ref()
        else {
            return None;
        };
        (model != row
            && matches!(fields.get(self.id_field)?.kind, Shape::U32)
            && matches!(fields.get(self.done_field)?.kind, Shape::Bool))
        .then_some((model, row))
    }
}

pub struct CheckedIndexedRemoval {
    witness: Witness,
    clear: Clear,
    change: Change,
    remove: Wrapper,
}

/// Match the compiler-owned Lean replay against the same exact source artifacts
/// and independently certify the Rust bounds, captures, and drop schedule.
pub fn prepare(
    witness: &[u8],
    trusted_replay: &[u8],
    files: crate::aeneas_set_all::SourceFiles<'_>,
) -> Result<CheckedIndexedRemoval, String> {
    if witness != trusted_replay {
        return Err("Aeneas indexed removal requires the exact independent replay".into());
    }
    let witness: Witness = serde_json::from_slice(witness).map_err(|error| error.to_string())?;
    let (module, _) = witness.remove.declaration.split_once('.').ok_or(SOURCE)?;
    if witness.format != "aeneas-live-indexed-removal-v1"
        || !witness.artifacts.matches(files)
        || witness.cursor_bits != 32
        || witness.index_bits != 64
        || witness.vec_remove != format!("{module}.alloc.vec.Vec.remove")
        || witness.clear.worker() != Some(witness.clear.declaration.as_str())
    {
        return Err(SOURCE.into());
    }
    let source: l::Source =
        serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.translated.pointer_width()? != c::PointerWidth::Bits64
    {
        return Err(SOURCE.into());
    }
    let name =
        |meta: &l::ItemMeta| qualified_rust_path(module, &source.translated.crate_name, &meta.name);
    let find = |expected: &str| {
        let mut found = source.translated.fun_decls.iter().flatten().filter(|decl| {
            decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && name(&decl.item_meta).as_deref() == Some(expected)
        });
        match (found.next(), found.next()) {
            (Some(decl), None) => Ok(decl.def_id),
            _ => Err(SOURCE),
        }
    };
    let change = change(&source, find(witness.remove.worker().ok_or(SOURCE)?)?)?;
    let clear = clear(&source, find(&witness.clear.declaration)?)?;
    let remove = wrapper(&source, find(&witness.remove.declaration)?, &change, true)?;
    let type_name = |id| {
        source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::TypeDeclaration| decl.def_id == id && decl.item_meta.is_local)
            .and_then(|decl| name(&decl.item_meta))
    };
    let (model, row) = witness.records().ok_or(SOURCE)?;
    if type_name(change.model).as_deref() != Some(model)
        || type_name(change.task).as_deref() != Some(row)
        || clear.model != change.model
        || clear.task != change.task
        || clear.vector_field != witness.vector_field
        || change.vector_field != witness.vector_field
        || change.search.field != witness.id_field
        || clear.search.field != witness.done_field
    {
        return Err(SOURCE.into());
    }
    Ok(CheckedIndexedRemoval {
        witness,
        clear,
        change,
        remove,
    })
}

pub struct LinkedRemoval {
    pub remove: c::FunctionId,
    pub clear: c::FunctionId,
}

impl CheckedIndexedRemoval {
    pub fn declaration(&self) -> &str {
        &self.witness.remove.declaration
    }

    pub(crate) fn clear_declaration(&self) -> &str {
        &self.witness.clear.declaration
    }

    pub(crate) fn source_change(
        &self,
        files: crate::aeneas_set_all::SourceFiles<'_>,
    ) -> Result<&Change, String> {
        self.witness
            .artifacts
            .matches(files)
            .then_some(&self.change)
            .ok_or_else(|| SOURCE.into())
    }

    fn target_records(
        &self,
        registry: &Registry<'_>,
    ) -> Result<(c::RecordId, BTreeMap<l::Id, c::RecordId>), String> {
        if registry.profile != c::PointerWidth::Bits64 {
            return Err(SOURCE.into());
        }
        let (model, row) = self.witness.records().ok_or(SOURCE)?;
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let lookup = |name: &str| {
            let id = *layouts.record_ids.get(name).ok_or(SOURCE)?;
            if layouts
                .record_ids
                .values()
                .filter(|other| **other == id)
                .count()
                != 1
            {
                return Err(SOURCE);
            }
            Ok(id)
        };
        let model = lookup(model)?;
        let row = lookup(row)?;
        if !self.witness.layout.matches(
            c::Type::Record(model),
            &Compare {
                records: layouts.records,
                enums: layouts.enums,
                nominal: Some(&layouts),
            },
        ) {
            return Err(SOURCE.into());
        }
        let registry_ids = BTreeMap::from([(self.change.model, model), (self.change.task, row)]);
        Ok((model, registry_ids))
    }

    /// The mixed-mode search helper remains private; only the checked true
    /// specialization and clear traversal are returned to the event linker.
    pub fn append_to(&self, registry: &mut Registry<'_>) -> Result<LinkedRemoval, String> {
        let (model, registry_ids) = self.target_records(registry)?;
        let change_id = c::FunctionId(registry.program.functions.len());
        let remove = c::FunctionId(change_id.0 + 1);
        let clear = c::FunctionId(change_id.0 + 2);
        let mut abi = registry.targets.external.clone().unwrap_or(c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        });
        let first_capability = registry.capabilities.len();
        let bodies = (|| {
            let mut effects = Effects {
                function: change_id,
                capabilities: &mut registry.capabilities,
                abi: &mut abi,
            };
            let searching =
                indexed_removal::lower_change(&self.change, &registry_ids, U32, &mut effects)?;
            let deleting = indexed_removal::lower_wrapper(&self.remove, model, change_id, U32);
            effects.function = clear;
            let clearing = indexed_removal::lower_clear(&self.clear, &registry_ids, &mut effects)?;
            Ok::<_, String>([searching, deleting, clearing])
        })();
        let bodies = bodies.inspect_err(|_| registry.capabilities.truncate(first_capability))?;
        registry.targets.external = Some(abi);
        registry.program.functions.extend(bodies);
        Ok(LinkedRemoval { remove, clear })
    }

    /// The title editor passes the original captured editing value. Keep it
    /// as an observation, since a public accessor may have changed it.
    pub(crate) fn append_for_observed_id(
        &self,
        registry: &mut Registry<'_>,
        id_type: c::Type,
    ) -> Result<c::FunctionId, String> {
        let (model, registry_ids) = self.target_records(registry)?;
        let change_id = c::FunctionId(registry.program.functions.len());
        let remove = c::FunctionId(change_id.0 + 1);
        let mut abi = registry.targets.external.clone().unwrap_or(c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        });
        let first = registry.capabilities.len();
        let change = indexed_removal::lower_change(
            &self.change,
            &registry_ids,
            id_type,
            &mut Effects {
                function: change_id,
                capabilities: &mut registry.capabilities,
                abi: &mut abi,
            },
        )
        .inspect_err(|_| registry.capabilities.truncate(first))?;
        let wrapper = indexed_removal::lower_wrapper(&self.remove, model, change_id, id_type);
        registry.targets.external = Some(abi);
        registry.program.functions.extend([change, wrapper]);
        Ok(remove)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{aeneas_drain::layout::Owned, aeneas_set_all::SourceFiles, compilation::Program};
    use serde_json::Value;

    #[test]
    #[ignore = "requires unchanged TodoMVC and the exact indexed removal Lean witness"]
    fn unchanged_aeneas_indexed_removal_enrolls_only_checked_callees() {
        let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
        let (lean, lean_object, llbc, replay) = (
            read("AENEAS_APPLY_LEAN"),
            read("AENEAS_APPLY_OLEAN"),
            read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
            read("AENEAS_INDEXED_REMOVAL_WITNESS"),
        );
        let files = SourceFiles {
            lean: &lean,
            lean_object: &lean_object,
            llbc: &llbc,
        };
        let removal = prepare(&replay, &replay, files).unwrap();
        let witness: Value = serde_json::from_slice(&replay).unwrap();
        for (path, value) in [
            ("/indexBits", serde_json::json!(32)),
            ("/idField", serde_json::json!(1)),
            (
                "/remove/loop",
                serde_json::json!("TodoMvcModel.todo.edit_loop"),
            ),
            (
                "/vecRemove",
                serde_json::json!("TodoMvcModel.todo.fake_remove"),
            ),
        ] {
            let mut forged = witness.clone();
            *forged.pointer_mut(path).unwrap() = value;
            let forged = serde_json::to_vec(&forged).unwrap();
            assert!(prepare(&forged, &replay, files).is_err());
            assert!(prepare(&forged, &forged, files).is_err());
        }
        let layouts = Owned::new(&removal.witness.layout).unwrap();
        let table = layouts.tables();
        let mut registry = Registry {
            program: Program {
                functions: vec![],
                records: table.records.to_vec(),
                enums: table.enums.to_vec(),
            },
            profile: c::PointerWidth::Bits64,
            record_ids: table.record_ids,
            enum_ids: table.enum_ids,
            declarations: Default::default(),
            capabilities: vec![],
            targets: Default::default(),
        };
        let filter = registry.program.enums[0].discriminants[0];
        registry.program.enums[0].discriminants[0] = 9;
        assert!(removal.append_to(&mut registry).is_err());
        assert!(registry.program.functions.is_empty() && registry.targets.external.is_none());
        registry.program.enums[0].discriminants[0] = filter;
        let linked = removal.append_to(&mut registry).unwrap();
        assert_eq!(
            registry.program.functions[linked.remove.0].parameters.len(),
            2
        );
        assert_eq!(
            registry.program.functions[linked.clear.0].parameters.len(),
            1
        );
        assert!(
            registry
                .program
                .functions
                .iter()
                .all(|body| body.result == c::Type::Bool)
        );
        assert!(registry.declarations.is_empty());
        assert!(registry.targets.external.unwrap().roots.is_empty());
    }
}
