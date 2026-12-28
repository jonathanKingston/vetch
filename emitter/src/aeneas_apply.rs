//! Join the checked functional Apply caller to the shared live Core schedule.
use crate::{
    aeneas_core::qualified_rust_path,
    aeneas_drain::SourceFiles,
    aeneas_restore_prefix::Artifacts,
    compilation::aeneas_live::Registry,
    external_core::{ApplyLayout, Effects, lower_live_apply, snapshot},
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    scalar_core::{
        RecordContext, optional_drops, owned_text,
        vectors::{self, bounded_map::live_snapshot},
    },
};
use core_ir as c;
use serde::Deserialize;

const SOURCE: &str = "Aeneas Apply differs from the checked source or live call schedule";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    format: String,
    artifacts: Artifacts,
    apply: String,
    snapshot: String,
    render: String,
    app: String,
    model: String,
    write: String,
    key: String,
}

pub struct CheckedApply {
    declaration: String,
    app: String,
    model: String,
    model_field: usize,
    editing_field: usize,
    save: LiveSave,
    render: String,
    artifacts: Artifacts,
}

struct LiveSave {
    task: String,
    saved_task: String,
    snapshot: String,
    vector_field: usize,
    id_field: usize,
    done_field: usize,
    title_field: usize,
    next_id_field: usize,
    version: u32,
    key: String,
    write: ResolvedCapability,
}

fn nominal_record(registry: &Registry<'_>, nominal: &str) -> Result<c::RecordId, String> {
    let id = *registry.record_ids.get(nominal).ok_or(SOURCE)?;
    if id.0 >= registry.program.records.len()
        || registry
            .record_ids
            .values()
            .filter(|other| **other == id)
            .count()
            != 1
    {
        return Err(SOURCE.into());
    }
    Ok(id)
}

/// The replay comes from checking the original functional Apply equation in
/// Lean. The original LLBC separately establishes observable projection order.
pub fn prepare(
    witness: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
) -> Result<CheckedApply, String> {
    if witness != trusted_replay {
        return Err("Aeneas Apply requires exact independently replayed source evidence".into());
    }
    let witness: Witness = serde_json::from_slice(witness).map_err(|error| error.to_string())?;
    if witness.format != "aeneas-live-apply-v1" || !witness.artifacts.matches(files) {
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
    let (namespace, _) = witness.apply.split_once('.').ok_or(SOURCE)?;
    let qualified = |meta: &l::ItemMeta| {
        qualified_rust_path(namespace, &source.translated.crate_name, &meta.name)
    };
    let declaration = |name: &str| {
        let mut matches = source.translated.fun_decls.iter().flatten().filter(|decl| {
            decl.item_meta.is_local && qualified(&decl.item_meta).as_deref() == Some(name)
        });
        match (matches.next(), matches.next()) {
            (Some(decl), None) => Ok(decl),
            _ => Err(SOURCE),
        }
    };
    let apply = declaration(&witness.apply)?;
    let snapshot = declaration(&witness.snapshot)?;
    let render = declaration(&witness.render)?;
    let write = declaration(&witness.write)?;
    let approved = llbc_host_capabilities::resolve(&source, files.bindings)?;
    let write = approved
        .iter()
        .find(|host| host.declaration == write.def_id)
        .ok_or(SOURCE)?;
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        owned_text: owned_text::Intrinsics::identify(&source)?,
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let sites = llbc_host_capabilities::apply::check(
        &source,
        apply.def_id,
        render.def_id,
        write,
        &records,
    )?;
    if sites.write.producer != snapshot.def_id
        || sites.key != witness.key
        || sites.save_model.field != sites.render_model.field
    {
        return Err(SOURCE.into());
    }
    let signature: l::Signature =
        serde_json::from_value(apply.signature.clone()).map_err(|error| error.to_string())?;
    let Some(l::Type::Ref(_, referent, _)) = signature.inputs.first().map(l::Untagged::get) else {
        return Err(SOURCE.into());
    };
    let l::Type::Adt(app) = referent.get() else {
        return Err(SOURCE.into());
    };
    let record = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == id)
            .ok_or(SOURCE)
    };
    let app = record(app.id)?;
    let l::RecordKind::Struct(fields) =
        serde_json::from_value(app.kind.clone()).map_err(|error| error.to_string())?;
    let Some(l::Type::Adt(model)) = fields
        .get(sites.render_model.field)
        .map(|field| field.ty.get())
    else {
        return Err(SOURCE.into());
    };
    if qualified(&app.item_meta).as_deref() != Some(witness.app.as_str())
        || qualified(&record(model.id)?.item_meta).as_deref() != Some(witness.model.as_str())
    {
        return Err(SOURCE.into());
    }
    let snapshot = live_snapshot::certify(&source, snapshot)?;
    let roles = snapshot.roles();
    if roles.model != model.id || roles.snapshot != sites.write.nominal {
        return Err(SOURCE.into());
    }
    let name = |id| qualified(&record(id)?.item_meta).ok_or(SOURCE);
    let save = LiveSave {
        task: name(roles.task)?,
        saved_task: name(roles.saved_task)?,
        snapshot: name(roles.snapshot)?,
        vector_field: roles.input.1,
        id_field: roles.row_fields[0].field,
        done_field: roles.row_fields[1].field,
        title_field: roles.row_fields[2].field,
        next_id_field: roles.next_id.field,
        version: roles.version_value,
        key: sites.key,
        write: approved
            .into_iter()
            .find(|host| host.declaration == sites.write.host)
            .ok_or(SOURCE)?,
    };
    Ok(CheckedApply {
        declaration: witness.apply,
        app: witness.app,
        model: witness.model,
        model_field: sites.render_model.field,
        editing_field: sites.render_editing.field,
        save,
        render: witness.render,
        artifacts: witness.artifacts,
    })
}

impl CheckedApply {
    pub(crate) fn declaration(&self) -> &str {
        &self.declaration
    }

    pub(crate) fn live_layout(&self, registry: &Registry<'_>) -> Result<ApplyLayout, String> {
        if registry.profile != c::PointerWidth::Bits64 {
            return Err(SOURCE.into());
        }
        let layout = ApplyLayout {
            app: nominal_record(registry, &self.app)?,
            model: nominal_record(registry, &self.model)?,
            model_field: self.model_field,
            editing_field: self.editing_field,
        };
        let app = registry.program.records.get(layout.app.0).ok_or(SOURCE)?;
        if app.fields.get(layout.model_field).map(|field| field.ty)
            != Some(c::Type::Record(layout.model))
            || app.fields.get(layout.editing_field).map(|field| field.ty)
                != Some(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
        {
            return Err(SOURCE.into());
        }
        Ok(layout)
    }

    pub(crate) fn matches_source(&self, files: SourceFiles<'_>) -> bool {
        self.artifacts.matches(files)
    }

    /// Lower the independently checked live snapshot against its authorized
    /// structural write import. The pure snapshot remains available separately.
    pub fn append_save_to(&self, registry: &mut Registry<'_>) -> Result<c::FunctionId, String> {
        if registry.profile != c::PointerWidth::Bits64 {
            return Err(SOURCE.into());
        }
        let save = &self.save;
        let layout = snapshot::Layout {
            model: nominal_record(registry, &self.model)?,
            row: nominal_record(registry, &save.task)?,
            saved_row: nominal_record(registry, &save.saved_task)?,
            snapshot: nominal_record(registry, &save.snapshot)?,
            vector_field: save.vector_field,
            id_field: save.id_field,
            done_field: save.done_field,
            title_field: save.title_field,
            next_id_field: save.next_id_field,
        };
        let expected = c::HostCapability {
            name: save.write.symbol.clone(),
            parameters: vec![c::Type::Str, c::Type::Record(layout.snapshot)],
            result: c::Type::Unit,
        };
        let same_import = |binding: &&crate::compilation::HostMapping| {
            (binding.specifier == save.write.target_module
                && binding.exported_name == save.write.target_export)
                || registry
                    .capabilities
                    .get(binding.capability.0)
                    .is_some_and(|cap| cap.name == expected.name)
        };
        let mut bindings = registry.targets.owned_imports.iter().filter(same_import);
        let binding = bindings.next().ok_or(SOURCE)?;
        let cap = binding.capability;
        if bindings.next().is_some()
            || registry
                .targets
                .imports
                .iter()
                .chain(&registry.targets.wire_imports)
                .any(|binding| same_import(&binding))
            || registry
                .targets
                .wire_fields
                .iter()
                .any(|field| field.capability == cap)
            || registry
                .targets
                .external
                .as_ref()
                .is_some_and(|abi| abi.effect(cap).is_some())
            || binding.specifier != save.write.target_module
            || binding.exported_name != save.write.target_export
            || registry.capabilities.get(cap.0) != Some(&expected)
        {
            return Err(SOURCE.into());
        }
        let id = c::FunctionId(registry.program.functions.len());
        let abi = registry
            .targets
            .external
            .get_or_insert_with(|| c::ExternalAbi {
                roots: vec![],
                capabilities: vec![],
            });
        let body = snapshot::lower(
            layout,
            &save.key,
            save.version,
            cap,
            &mut Effects {
                function: id,
                capabilities: &mut registry.capabilities,
                abi,
            },
        );
        registry.program.functions.push(body);
        Ok(id)
    }

    /// Bind the checked renderer to the caller's own admitted functional
    /// DOM helpers and authorized host imports.
    pub fn append_renderer_to(
        &self,
        registry: &mut Registry<'_>,
        files: SourceFiles<'_>,
    ) -> Result<c::FunctionId, String> {
        if registry.profile != c::PointerWidth::Bits64 || !self.artifacts.matches(files) {
            return Err(SOURCE.into());
        }
        let app = nominal_record(registry, &self.app)?;
        let source: l::Source =
            serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
        crate::llbc_unit::append_aeneas_renderer(
            registry,
            &source,
            files.bindings,
            &self.render,
            c::Type::External(c::ExternalType::OptionalU32Observation {
                record: app,
                field: self.editing_field,
            }),
        )
    }

    /// The compiler caller supplies the independently checked live save and
    /// renderer bodies, including the storage key and authorized hosts. The
    /// owned Aeneas versions cannot satisfy these external signatures.
    /// The resulting private function has no source declaration or export.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        save: c::FunctionId,
        render: c::FunctionId,
    ) -> Result<c::FunctionId, String> {
        if registry.profile != c::PointerWidth::Bits64 || save == render {
            return Err(SOURCE.into());
        }
        let layout = self.live_layout(registry)?;
        let has_signature = |id: c::FunctionId, inputs: &[c::Type]| {
            registry
                .program
                .functions
                .get(id.0)
                .is_some_and(|body| body.parameters == inputs && body.result == c::Type::Unit)
        };
        if !has_signature(save, &[layout.model_type()])
            || !has_signature(render, &[layout.model_type(), layout.editing_type()])
        {
            return Err("Aeneas Apply requires checked live save and renderer signatures".into());
        }
        let id = c::FunctionId(registry.program.functions.len());
        let abi = registry
            .targets
            .external
            .get_or_insert_with(|| c::ExternalAbi {
                roots: vec![],
                capabilities: vec![],
            });
        let body = lower_live_apply(
            &layout,
            save,
            render,
            &mut Effects {
                function: id,
                capabilities: &mut registry.capabilities,
                abi,
            },
        );
        registry.program.functions.push(body);
        Ok(id)
    }
}

#[cfg(test)]
mod tests;
