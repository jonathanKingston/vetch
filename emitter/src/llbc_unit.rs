//! Closed LLBC dependency discovery; the legacy single-function CLI stays separate.
mod aeneas_app;
pub(crate) mod aeneas_callbacks;
pub(crate) mod aeneas_change_apply;
mod aeneas_ordered;
pub(crate) mod aeneas_restore;
mod external;
pub(crate) use external::Actions;
pub(crate) use external::scalar_writes::lower as lower_scalar_dispatch;
pub(crate) use external::{witness_owned_projection, witness_record_update};
mod byte_tables;
pub(crate) use byte_tables::text::lower as static_text_table;
mod fixed_array;
#[cfg(test)]
mod revised_todo_leaves_fixture;
#[cfg(test)]
mod revised_todo_read_fixture;
#[cfg(test)]
mod string_patterns_fixture;
pub(crate) use external::{
    ChangeSetAllSite, LiveClickSite, append_change, append_double_click, append_finish_keyboard,
    append_submit, check_change_set_all_site, check_click_site,
};
pub(crate) use external::{
    LinkedHashChange, LiveHashChangeSite, append_aeneas_renderer, check_hash_change_site,
};
mod private_vector_domain;
mod record_traits;
mod registration;
#[cfg(test)]
mod wire_cleanup_fixture;
#[cfg(test)]
mod wire_index_fixture;
#[cfg(test)]
mod wire_vector_fixture;
use crate::{
    compilation::{HostMapping, HostTargets, Program},
    llbc as l,
    llbc_host_capabilities::{ResolvedCapability, fresh_record},
    scalar_core::{
        CallSignature, JoinPolicy, RecordContext, SourceSites, byte_slices, fieldless_enums,
        fresh_host_records, host_calls, lower_raw, optional_drops, owned_text, readonly_option,
        scan_with_sites, selected_call, ty, vector_appends, vectors, wire_views,
    },
};
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
fn call_sites<'a>(block: &'a l::Block, sites: &mut Vec<&'a l::CallStatement>) {
    for statement in &block.statements {
        match &statement.kind {
            l::StatementKind::Call(call) => sites.push(call),
            l::StatementKind::Loop(body) => call_sites(body, sites),
            l::StatementKind::Switch(switch) => {
                for branch in &switch.branches {
                    call_sites(branch, sites);
                }
            }
            _ => {}
        }
    }
}

fn calls_wire_producer(block: &l::Block, producers: &BTreeSet<l::Id>) -> bool {
    if producers.is_empty() {
        return false;
    }
    let mut sites = vec![];
    call_sites(block, &mut sites);
    sites.iter().any(|call| {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        producers.contains(&id)
    })
}

/// Only text operations directly called by a selected root can select the
/// scalar text boundary. The actual lowering checks declarations and borrows.
pub(crate) fn byte_view_root(source: &l::Source, d: &l::Declaration) -> bool {
    use owned_text::view::method::Method;
    let Ok(signature) = serde_json::from_value::<l::Signature>(d.signature.clone()) else {
        return false;
    };
    if !signature
        .inputs
        .iter()
        .any(|ty| crate::scalar_core::promoted_str::shared_ref(ty.get()))
    {
        return false;
    }
    let Ok(l::Body::Structured(body)) = serde_json::from_value(d.body.clone()) else {
        return false;
    };
    let mut sites = Vec::new();
    call_sites(&body.body, &mut sites);
    sites.into_iter().any(|site| {
        source
            .translated
            .fun_decls
            .get(byte_slices::function_id(site))
            .and_then(Option::as_ref)
            .is_some_and(|method| {
                byte_slices::text_view_candidate(method)
                    || owned_text::prefix::search::classify(method).is_some()
                    || matches!(Method::classify(method), Some(Method::Len))
                    || (signature.inputs.len() > 1
                        && matches!(Method::classify(method), Some(Method::IsEmpty)))
            })
    })
}

pub(crate) fn uses_byte_views(source: &l::Source, roots: &[String]) -> Result<bool> {
    Ok(source.translated.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| roots.iter().any(|root| name == root))
            && byte_view_root(source, d)
    }))
}

fn host_input_shapes<'a>(
    signature: &'a l::Signature,
    witness: &ResolvedCapability,
    owned: bool,
) -> Result<Vec<&'a l::Type>> {
    signature
        .inputs
        .iter()
        .zip(&witness.parameters)
        .map(|(input, contract)| {
            if owned && contract.borrowed && contract.contract.starts_with('{') {
                let l::Type::Ref(_, value, l::Mutability::Shared) = input.get() else {
                    return Err(
                        "checked structural host input requires the approved shared source type"
                            .into(),
                    );
                };
                Ok(value.get())
            } else {
                Ok(input.get())
            }
        })
        .collect()
}

/// Selected roots retain their manifest indices. Reachable dependencies are
/// appended once by declaration ID, including back-edges for recursive groups.
pub fn lower_unit(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
) -> Result<Program> {
    Ok(lower_hosted(source, roots, profile, &[], false)?.0)
}

/// Reuse unhosted LLBC lowering but also verify the declaration identity
/// at every public and private call index of an independent translation.
pub(crate) fn lower_with_declarations(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    declarations: &[l::Id],
) -> Result<Program> {
    let lowered = lower_configured(
        source,
        roots,
        profile,
        &[],
        false,
        None,
        PrivateDependencies::default(),
    )?;
    if lowered.calls.len() != declarations.len()
        || declarations.iter().enumerate().any(|(index, id)| {
            lowered.calls.get(id).map(|sig| sig.function) != Some(c::FunctionId(index))
        })
    {
        return Err("unexpected word method declaration or helper identity".into());
    }
    Ok(lowered.into_artifacts().0)
}

pub(crate) fn lower_hosted(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
    wire: bool,
) -> Result<(Program, Vec<c::HostCapability>, HostTargets)> {
    lower_configured(
        source,
        roots,
        profile,
        witnesses,
        wire,
        None,
        PrivateDependencies::default(),
    )
    .map(LoweredLlbc::into_artifacts)
}

pub(crate) fn lower_hosted_external(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
    exported: &BTreeSet<usize>,
    bindings: &[u8],
    mode: ExternalMode,
) -> Result<(Program, Vec<c::HostCapability>, HostTargets)> {
    let (mode, actions, functional) = match mode {
        ExternalMode::Hosted => (InputMode::Wire, None, None),
        ExternalMode::Standalone => (InputMode::Standalone, None, None),
        ExternalMode::Actions(actions) => (InputMode::Standalone, Some(actions), None),
        ExternalMode::Functional(pair) => (InputMode::Wire, None, Some(pair)),
    };
    lower_selected(
        source,
        roots,
        profile,
        witnesses,
        mode,
        Some(ExternalSelection {
            exported,
            bindings: Some(bindings),
            actions,
            ordered: functional.as_ref().map(|pair| &pair.ordered),
            mount: functional.as_ref().map(|pair| &pair.mount),
        }),
        PrivateDependencies::default(),
    )
    .map(LoweredLlbc::into_artifacts)
}

#[derive(Default)]
struct PrivateDependencies<'a> {
    callees: &'a [l::Id],
    hosts: &'a [l::Id],
}

struct LoweredLlbc<'source> {
    functions: Vec<c::Function>,
    records: RecordContext<'source>,
    // Private closures link using declaration identity before final assembly.
    calls: BTreeMap<l::Id, CallSignature>,
    capabilities: Vec<c::HostCapability>,
    targets: HostTargets,
}

impl LoweredLlbc<'_> {
    fn into_artifacts(self) -> (Program, Vec<c::HostCapability>, HostTargets) {
        let program = Program {
            functions: self.functions,
            records: self.records.layouts,
            enums: self.records.enums.layouts,
        };
        (program, self.capabilities, self.targets)
    }
}

pub(crate) fn source_records<'source>(
    source: &'source l::Source,
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
    wire: bool,
) -> Result<RecordContext<'source>> {
    let byte_intrinsics = byte_slices::identify(source)?;
    let mut promoted_globals = BTreeMap::new();
    for global in source.translated.global_decls.iter().flatten() {
        if promoted_globals.insert(global.def_id, global).is_some() {
            return Err("duplicate LLBC global identity".into());
        }
    }
    let option = l::option_schema::identify(source)?;
    let option_declaration = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|declaration| Some(declaration.def_id) == option);
    let result_declaration = l::result_schema::identify(source)?;
    let mut records = RecordContext {
        host_regions: witnesses
            .iter()
            .map(|witness| (witness.declaration, witness.readonly_regions))
            .collect(),
        shared_profile: Some(profile),
        word_source: Some(&source.translated),
        byte_intrinsics,
        owned_text: owned_text::Intrinsics::identify(source)?,
        pattern_source: Some(source),
        vectors: vectors::Intrinsics::identify(source)?,
        enums: fieldless_enums::Enums::identify(source),
        promoted_globals,
        option_declaration,
        result_declaration,
        result_drop_source: result_declaration.map(|_| source),
        option_drops: optional_drops::Intrinsics::identify(source, option)?,
        ..RecordContext::default()
    };
    if wire && !records.host_regions.is_empty() {
        records.readonly_host_leaves = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|declaration| {
                declaration.item_meta.is_local && declaration.src.get("InherentImpl").is_some()
            })
            .filter_map(|declaration| {
                crate::scalar_core::readonly_host_leaf::check(source, declaration, &records)
                    .ok()
                    .map(|leaf| (declaration.def_id, leaf))
            })
            .collect();
    }
    Ok(records)
}

pub(crate) fn check_record_traits<'a>(
    source: &l::Source,
    records: &RecordContext<'_>,
    declarations: impl Iterator<Item = &'a l::Declaration>,
) -> Result<()> {
    // A record destructor/trait implementation is not a plain product value.
    // Retain the existing record subset's trait refusal even if its method body
    // is not in the selected normal-function call graph. Ignore generated glue.
    if !records.ids.is_empty() {
        record_traits::validate_trait_table(source, records)?;
        fn uses_record(ty: &l::Type, records: &RecordContext) -> Result<bool> {
            Ok(match ty {
                l::Type::Adt(adt) => {
                    if records.ids.contains_key(&adt.id) {
                        true
                    } else {
                        let mut found = false;
                        for argument in adt.generics.get("types").into_iter().flatten() {
                            let ty: l::Untagged<l::Type> = serde_json::from_value(argument.clone())
                                .map_err(|e| e.to_string())?;
                            found |= uses_record(ty.get(), records)?;
                        }
                        found
                    }
                }
                l::Type::Ref(_, inner, _)
                | l::Type::Array(inner, ..)
                | l::Type::Slice(inner, _) => uses_record(inner.get(), records)?,
                _ => false,
            })
        }
        for declaration in declarations.filter(|d| d.item_meta.is_local) {
            if declaration
                .item_meta
                .name
                .last()
                .is_some_and(l::PathPart::drop_glue)
            {
                continue;
            }
            if let Some(method) = declaration.src.get("TraitImpl") {
                let method: l::TraitMethodSource =
                    serde_json::from_value(method.clone()).map_err(|e| e.to_string())?;
                let self_type = method
                    .trait_ref
                    .generics
                    .get("types")
                    .and_then(|types| types.first())
                    .ok_or("missing trait Self type")?;
                let self_type: l::Untagged<l::Type> =
                    serde_json::from_value(self_type.clone()).map_err(|e| e.to_string())?;
                if uses_record(self_type.get(), records)? {
                    return Err(
                        "trait implementations on admitted records require separate lowering"
                            .into(),
                    );
                }
            }
        }
    }
    Ok(())
}

fn select_storage_scope(
    records: &mut RecordContext<'_>,
    id: l::Id,
    wire_users: &BTreeSet<l::Id>,
    wire_writers: &BTreeSet<l::Id>,
) -> Result<()> {
    let plan = records.storage_plans.get(&id);
    records.wire_scope = wire_users.contains(&id);
    records.wire_writer = records.wire_scope && wire_writers.contains(&id);
    records.owned_traversal = plan.and_then(|p| p.owned_traversal);
    records.owned_reader = plan.is_some_and(|p| p.owned_reader);
    if records.wire_scope && (records.owned_traversal.is_some() || records.owned_reader) {
        return Err("private traversal refuses host wire storage".into());
    }
    Ok(())
}

fn lower_configured<'source>(
    source: &'source l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
    wire: bool,
    external_roots: Option<&BTreeSet<usize>>,
    private: PrivateDependencies<'_>,
) -> Result<LoweredLlbc<'source>> {
    lower_selected(
        source,
        roots,
        profile,
        witnesses,
        if wire {
            InputMode::Wire
        } else {
            InputMode::Primitive
        },
        external_roots.map(|exported| ExternalSelection {
            exported,
            bindings: None,
            actions: None,
            ordered: None,
            mount: None,
        }),
        private,
    )
}

// Both witnesses must be consumed by their own original declaration.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CheckedApplication {
    pub(crate) input: String,
    pub(crate) authority: String,
    pub(crate) plan: String,
    mount: aeneas_app::Mount,
    ordered: aeneas_ordered::Schedule,
}

pub(crate) enum ExternalMode {
    Functional(Box<CheckedApplication>),
    Hosted,
    Standalone,
    Actions(Box<Actions>),
}

struct ExternalSelection<'a> {
    actions: Option<Box<Actions>>,
    exported: &'a BTreeSet<usize>,
    bindings: Option<&'a [u8]>,
    ordered: Option<&'a aeneas_ordered::Schedule>,
    mount: Option<&'a aeneas_app::Mount>,
}

#[derive(PartialEq, Eq)]
enum InputMode {
    Standalone,
    Primitive,
    Joined(JoinPolicy),
    Wire,
    Options,
    ReturnedText,
}

pub(crate) fn lower_joined(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    policy: JoinPolicy,
) -> Result<Program> {
    Ok(lower_selected(
        source,
        roots,
        profile,
        &[],
        InputMode::Joined(policy),
        None,
        PrivateDependencies::default(),
    )?
    .into_artifacts()
    .0)
}

pub(crate) fn lower_returned_text(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
) -> Result<Program> {
    let lowered = lower_selected(
        source,
        roots,
        profile,
        &[],
        InputMode::ReturnedText,
        None,
        PrivateDependencies::default(),
    )?;
    let (program, capabilities, _) = lowered.into_artifacts();
    if !capabilities.is_empty() {
        return Err("returned text requires an unhosted unit".into());
    }
    Ok(program)
}

pub(crate) fn lower_options(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
) -> Result<(Program, Vec<c::HostCapability>, HostTargets)> {
    lower_selected(
        source,
        roots,
        profile,
        witnesses,
        InputMode::Options,
        None,
        PrivateDependencies::default(),
    )
    .map(LoweredLlbc::into_artifacts)
}

fn lower_selected<'source>(
    source: &'source l::Source,
    roots: &[String],
    profile: c::PointerWidth,
    witnesses: &[ResolvedCapability],
    mode: InputMode,
    external_roots: Option<ExternalSelection<'_>>,
    private: PrivateDependencies<'_>,
) -> Result<LoweredLlbc<'source>> {
    let mut declarations = BTreeMap::new();
    for declaration in source.translated.fun_decls.iter().flatten() {
        if declarations
            .insert(declaration.def_id, declaration)
            .is_some()
        {
            return Err("duplicate LLBC function identity".into());
        }
    }
    let hosts: BTreeMap<_, _> = witnesses
        .iter()
        .map(|witness| (witness.declaration, witness))
        .collect();
    let wire = matches!(mode, InputMode::Wire | InputMode::Standalone);
    let mut records = source_records(source, profile, witnesses, wire)?;
    let mode = if let InputMode::Joined(policy) = mode {
        records.joins = policy;
        InputMode::Primitive
    } else {
        mode
    };
    records.checked_options = mode == InputMode::Options;
    records.returned_text_fields = mode == InputMode::ReturnedText;
    let mut wire_producers = BTreeSet::new();
    if wire {
        for witness in witnesses
            .iter()
            .filter(|w| w.result.contract.starts_with("?{"))
        {
            let signature: l::Signature =
                serde_json::from_value(declarations[&witness.declaration].signature.clone())
                    .map_err(|err| err.to_string())?;
            let l::Type::Adt(option) = signature.output.get() else {
                return Err("wire producer requires an exact Option output".into());
            };
            let payload = records
                .optional_payload(option)?
                .ok_or("wire producer requires the standard Option identity")?;
            let l::Type::Adt(record) = payload.get() else {
                return Err("wire producer requires a nominal record payload".into());
            };
            if !witness.result.nominal_types.contains(&record.id) {
                return Err("wire record is not part of the checked host result".into());
            }
            records.wire_records.insert(record.id);
            wire_producers.insert(witness.declaration);
        }
    }
    let mut shared_inputs = BTreeSet::new();
    let mut wire_writers = BTreeSet::new();
    let mut text_inputs = BTreeSet::new();
    let mut order = vec![];
    for root in roots {
        let matches: Vec<_> = declarations
            .values()
            .filter(|d| {
                d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && d.src == "Normal"
                    && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root.as_str())
            })
            .collect();
        if matches.len() != 1 {
            return Err("LLBC root must resolve uniquely".into());
        }
        order.push(matches[0].def_id);
    }
    let mut projections = BTreeMap::new();
    let mut external = BTreeMap::new();
    let mut events = BTreeMap::new();
    let mut constructors = BTreeMap::new();
    let mut registered = BTreeMap::new();
    if let Some(ExternalSelection {
        actions,
        exported,
        bindings,
        ordered,
        mount,
    }) = external_roots
    {
        let mut pending = ordered;
        let mut constructor = mount;
        let table = bindings
            .map(serde_json::from_slice::<serde_json::Value>)
            .transpose()
            .map_err(|e| e.to_string())?;
        let callback_state = table
            .as_ref()
            .and_then(|value| value["callback_state"].as_str());
        for &index in exported {
            let id = order
                .get(index)
                .ok_or("export must refer to a selected root")?;
            let declaration = declarations[id];
            if callback_state == Some(roots[index].as_str()) {
                let plan = registration::check(
                    source,
                    declaration,
                    &records,
                    bindings.ok_or("missing callback bindings")?,
                )?;
                let plan = if let Some(checked) = constructor.take() {
                    checked.bind(source, declaration, plan)?
                } else {
                    plan
                };
                registered.insert(
                    *id,
                    external::Registered::check(source, &plan, &records, witnesses)?,
                );
                if constructors.insert(*id, plan).is_some() {
                    return Err("duplicate callback constructor".into());
                }
                continue;
            }
            let signature: l::Signature = serde_json::from_value(declaration.signature.clone())
                .map_err(|error| error.to_string())?;
            if mode == InputMode::Standalone
                && external::word_fields::candidate(source, declaration, &signature)
            {
                external::empty_policy(bindings)?;
                let words = external::word_fields::check(source, declaration)?;
                external.insert(*id, external::WritableRoot::Words(words));
                continue;
            }
            if mode == InputMode::Standalone
                && external::nested_store::candidate(declaration, &signature)
            {
                external::empty_policy(bindings)?;
                let plan = external::nested_store::check(source, declaration)?;
                external.insert(*id, external::WritableRoot::Nested(plan));
                continue;
            }
            if mode == InputMode::Standalone
                && external::replacement::candidate(declaration, &signature)
            {
                external::empty_policy(bindings)?;
                let plan = external::replacement::check(source, declaration, &records)?;
                external.insert(*id, external::WritableRoot::Text(plan));
                continue;
            }
            if witnesses.is_empty()
                && matches!(signature.inputs.as_slice(),
                [input] if matches!(input.get(),l::Type::Adt(adt) if adt.builtin.is_none()))
                && matches!(
                    ty(signature.output.get()),
                    Ok(c::Type::Unit | c::Type::UInt(c::UInt::U32))
                )
            {
                external::empty_policy(bindings)?;
                let plan = external::consumed_source::check(source, declaration, &records)?;
                projections.insert(*id, external::Projection::Consumed(plan));
                continue;
            }
            if external::shared_input::text_decoder(declaration, &signature, &records, bindings)? {
                text_inputs.insert(*id);
                continue;
            }
            if matches!(signature.inputs.as_slice(), [input] if matches!(input.get(),
                l::Type::Ref(_, inner, l::Mutability::Shared) if matches!(inner.get(),l::Type::Adt(adt) if adt.builtin.is_none())))
            {
                if let Some(record) =
                    external::shared_input::candidate(declaration, &signature, &records, bindings)?
                {
                    if records.owned_text.is_string(signature.output.get()) {
                        wire_writers.insert(*id);
                    }
                    shared_inputs.insert(*id);
                    records.wire_records.insert(record);
                    continue;
                }
                projections.insert(
                    *id,
                    external::Projection::check(source, declaration, bindings)?,
                );
                continue;
            }
            if signature.inputs.iter().any(|input| {
                matches!(input.get(), l::Type::Ref(_, inner, l::Mutability::Mut)
                    if matches!(inner.get(), l::Type::Adt(adt) if adt.builtin.is_none()))
            }) {
                if matches!(
                    signature.inputs.as_slice(),
                    [_, code, handle] if ty(code.get()) == Ok(external::U32)
                        && ty(handle.get()) == Ok(external::U32)
                ) {
                    // A closed scalar dispatcher has no imported event authority.
                    // Require an explicit empty policy and authenticate all
                    // successful stores before granting a writable root.
                    if bindings.is_some()
                        && witnesses.is_empty()
                        && !declarations.values().any(|d| d.item_meta.is_extern)
                    {
                        external::empty_policy(bindings)?;
                        let writes = crate::scalar_core::dispatch_prefix::writes::check(
                            source,
                            declaration,
                            &records,
                        )?;
                        external.insert(*id, external::WritableRoot::Writes(writes));
                        continue;
                    }
                    let event = external::check_event(source, declaration, &records, witnesses)?;
                    if events.insert(*id, event).is_some() {
                        return Err("duplicate external dispatch root".into());
                    }
                } else {
                    let witness = external::WritableRoot::check(
                        source,
                        declaration,
                        &records,
                        &signature,
                        bindings,
                    )?;
                    let witness = if let Some(checked) = pending.take() {
                        checked.join(source, declaration, witness)?
                    } else {
                        witness
                    };
                    external.insert(*id, witness);
                }
            }
        }
        if let Some(program) = actions {
            program.join(
                source,
                &order,
                &mut external,
                &projections,
                &records,
                (&shared_inputs, &text_inputs),
            )?;
        }
        if constructor.is_some() {
            return Err("missing functional constructor".into());
        }
        if pending.is_some() {
            return Err("missing functional removal root".into());
        }
        if text_inputs.is_empty()
            && shared_inputs.is_empty()
            && projections.is_empty()
            && external.is_empty()
            && events.is_empty()
            && constructors.is_empty()
        {
            return Err("external ABI requires an exported witnessed mutable record root".into());
        }
    }
    if !records.wire_records.is_empty() {
        records.wire_callees = wire_views::callees(&declarations, &records);
        records.wire_releases = crate::scalar_core::wire_drop::Releases::identify(source, &records);
    }
    for id in &shared_inputs {
        records
            .wire_callees
            .get(id)
            .ok_or("unrecognized shared receiver")?
            .as_ref()
            .map_err(Clone::clone)?;
    }
    // A source plan may need ordinary checked helpers that its custom Core
    // bodies call directly. Their indices follow the selected public roots,
    // and they still use normal declaration and transitive validation below.
    let mut private_dependencies = BTreeSet::new();
    for id in private
        .callees
        .iter()
        .copied()
        .chain(events.values().flat_map(|event| event.callees()))
        .chain(external.values().flat_map(external::WritableRoot::callees))
        .chain(constructors.values().flat_map(registration::callees))
        .chain(registered.values().flat_map(external::Registered::callees))
    {
        if !declarations.get(&id).is_some_and(|declaration| {
            declaration.item_meta.is_local && !declaration.item_meta.is_extern
        }) {
            return Err(
                "checked private dependency requires its original local declaration".into(),
            );
        }
        if !order.contains(&id) {
            private_dependencies.insert(id);
            order.push(id);
        }
    }
    let owned_consumers: BTreeMap<_, _> = hosts
        .iter()
        .filter_map(|(&id, &witness)| {
            (wire
                && witness
                    .parameters
                    .iter()
                    .any(|arg| arg.borrowed && arg.contract.starts_with('{')))
            .then_some((id, witness))
        })
        .collect();
    let mut reachable_direct_getter = false;
    if wire || !owned_consumers.is_empty() {
        // Storage planning needs each selected arm's exact source witness
        // before it walks the private source call graph.
        let mut todo = order.clone();
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if constructors.contains_key(&id)
                || projections.contains_key(&id)
                || external.contains_key(&id)
                || events.contains_key(&id)
                || !seen.insert(id)
            {
                continue;
            }
            if seen.len() > 256 {
                return Err("fresh host record source dependency budget exceeded".into());
            }
            let Some(declaration) = declarations
                .get(&id)
                .copied()
                .filter(|decl| decl.item_meta.is_local && !decl.item_meta.is_extern)
            else {
                continue;
            };
            reachable_direct_getter |= records
                .readonly_host_leaves
                .get(&id)
                .is_some_and(crate::scalar_core::readonly_host_leaf::Leaf::is_text_or_bool_getter);
            if !owned_consumers.is_empty() {
                let sites =
                    fresh_record::sites::discover(source, declaration, &owned_consumers, &records)?;
                records.fresh_host_records.insert(id, sites);
            }
            let Ok(l::Body::Structured(body)) =
                serde_json::from_value::<l::Body>(declaration.body.clone())
            else {
                continue;
            };
            if wire
                && body
                    .body
                    .statements
                    .iter()
                    .any(|s| matches!(s.kind, l::StatementKind::Loop(_)))
            {
                use vectors::bounded_map::observations::{ConditionalObservation, Observations};
                if let Ok(witness) = ConditionalObservation::certify(source, declaration, &records)
                {
                    records.conditional_vec_producers.insert(id, witness);
                } else if let Ok(witness) = Observations::certify(source, declaration, &records) {
                    records.private_vec_observations.insert(id, witness);
                } else if let Some(witness) =
                    private_vector_domain::discover(source, declaration, &body, &records)?
                {
                    records.private_field_observations.insert(id, witness);
                }
            }
            let mut calls = vec![];
            call_sites(&body.body, &mut calls);
            todo.extend(calls.into_iter().map(|call| {
                let l::Function::Regular(reference) = &call.call.func;
                let l::FunctionKind::Fun(target) = reference.kind;
                target
            }));
        }
    }
    // Only selected roots that contain nominal record references enter the
    // narrower capability planner. Ordinary scalar/slice/owned-text units keep
    // their unchanged discovery and admission path.
    let local_records: BTreeSet<_> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|declaration| {
            declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && declaration.src == "Normal"
                && declaration.kind.get("Struct").is_some()
                && !records.wire_records.contains(&declaration.def_id)
        })
        .map(|declaration| declaration.def_id)
        .collect();
    let record_reference = |ty: &l::Type| {
        matches!(ty, l::Type::Ref(_, inner, _)
            if matches!(inner.get(), l::Type::Adt(adt)
                if adt.builtin.is_none() && local_records.contains(&adt.id)))
    };
    let mut storage_roots = Vec::new();
    let mut scalar_roots = BTreeSet::new();
    let mut checked_lookup = false;
    let mut mixed = BTreeMap::new();
    for &id in &order {
        if shared_inputs.contains(&id)
            || constructors.contains_key(&id)
            || projections.contains_key(&id)
            || external.contains_key(&id)
            || events.contains_key(&id)
        {
            continue;
        }
        let declaration = declarations[&id];
        let Ok(l::Body::Structured(body)) =
            serde_json::from_value::<l::Body>(declaration.body.clone())
        else {
            continue;
        };
        // A scalar-only sibling may call a private scalar helper. Its
        // closed call graph belongs to the unit, not the single-body storage
        // preflight. Keep all non-scalar roots and every storage dependency.
        if body.locals.locals.iter().all(|local| {
            matches!(
                ty(local.ty.get()),
                Ok(c::Type::Bool | c::Type::UInt(c::UInt::U32) | c::Type::Unit)
            )
        }) {
            scalar_roots.insert(id);
        }
        if !body.locals.locals.iter().any(|local| {
            record_reference(local.ty.get())
                && !records.fresh_host_records.get(&id).is_some_and(|sites| {
                    sites
                        .iter()
                        .any(|site| local.index == site.loan || local.index == site.forwarded)
                })
        }) {
            continue;
        }
        if mode == InputMode::Primitive
            && hosts.is_empty()
            && let Some(witness) =
                private_vector_domain::discover(source, declaration, &body, &records)?
            && let Some(target) = private_vector_domain::producer(&body, &witness)
            && let Some(d) = declarations.get(&target)
            && d.item_meta.is_local
            && !d.item_meta.is_extern
            && !d.item_meta.attr_info.public
            && d.src == "Normal"
        {
            let shape = (
                witness.owner_type,
                witness.field.field,
                witness.consumer.element,
            );
            if records
                .private_row_producers
                .insert(std::ptr::from_ref(&d.body), shape)
                .is_some_and(|other| other != shape)
            {
                return Err("ambiguous private vector producer".into());
            }
            records.private_field_observations.insert(id, witness);
        }
        if calls_wire_producer(&body.body, &wire_producers) {
            let Some(offset) = crate::llbc_storage_plan::split::start(&body, &local_records)?
            else {
                continue;
            };
            mixed.insert(id, offset);
        }
        checked_lookup |= wire && crate::llbc_storage_plan::has_checked_lookup(&body, &records);
        storage_roots.push(id);
    }
    if !storage_roots.is_empty() {
        let planner_roots = if wire { &storage_roots } else { &order };
        let plan = if !checked_lookup
            && private_dependencies.is_empty()
            && mixed.is_empty()
            && records.private_field_observations.is_empty()
            && records.private_vec_observations.is_empty()
            && records.conditional_vec_producers.is_empty()
        {
            if reachable_direct_getter {
                crate::llbc_storage_plan::analyze_for_lowering_with_suffixes(
                    source,
                    planner_roots,
                    &mixed,
                    &records.wire_records,
                    crate::llbc_storage_plan::FieldTypes::for_direct_getters(&records),
                    &private_dependencies,
                )?
            } else {
                let planned: Vec<_> = planner_roots
                    .iter()
                    .copied()
                    .filter(|id| !scalar_roots.contains(id))
                    .collect();
                crate::llbc_storage_plan::analyze_for_lowering(source, &planned, &records)?
            }
        } else {
            crate::llbc_storage_plan::analyze_for_lowering_with_suffixes(
                source,
                planner_roots,
                &mixed,
                &records.wire_records,
                crate::llbc_storage_plan::FieldTypes::shared(&records),
                &private_dependencies,
            )?
        };
        records.storage_plans = plan
            .functions
            .into_iter()
            .map(|p| (p.declaration, p))
            .collect();
        for (id, witness) in &records.private_field_observations {
            if records.storage_plans.contains_key(id)
                && !records
                    .storage_plans
                    .get(&witness.consumer.callee)
                    .is_some_and(|plan| {
                        matches!(plan.parameters.get(witness.consumer.argument),
                        Some(crate::llbc_storage_plan::Shape::Reference {
                            record, access: crate::llbc_storage_plan::Access::Shared, ..
                        }) if *record == witness.consumer.element)
                    })
            {
                return Err(
                    "private Vec observation requires its checked readonly consumer plan".into(),
                );
            }
        }
        if records
            .storage_plans
            .values()
            .any(|plan| plan.owned_traversal.is_some())
            && records.wire_records.is_empty()
        {
            // Reuse generated product destructor witnesses, without authorizing
            // any browser projections or treating owned values as host data.
            records.wire_releases =
                crate::scalar_core::wire_drop::Releases::identify(source, &records);
        }
        let unwind_records = records
            .storage_plans
            .values()
            .flat_map(|plan| {
                plan.unwind_owners
                    .values()
                    .chain(plan.drop_owners.values())
                    .map(|owner| owner.record)
            })
            .collect();
        records.storage_releases = crate::scalar_core::wire_drop::Releases::identify_records(
            source,
            &records,
            &unwind_records,
        );
    }
    let hosted_results = wire
        && witnesses
            .iter()
            .any(|host| host.result.contract.starts_with("result("));
    if !mixed.is_empty()
        || !private_dependencies.is_empty()
        || hosted_results
        || !text_inputs.is_empty()
        || !wire_writers.is_empty()
    {
        records.text_callees = crate::scalar_core::text_calls::identify(source);
    }
    let mut ids: BTreeMap<_, _> = order
        .iter()
        .enumerate()
        .map(|(index, id)| (*id, c::FunctionId(index)))
        .collect();
    let mut used_hosts = BTreeSet::new();
    for id in private
        .hosts
        .iter()
        .copied()
        .chain(events.values().flat_map(|event| event.hosts()))
        .chain(
            registered
                .values()
                .flat_map(|group| group.hosts.iter().copied()),
        )
        .chain(constructors.values().flat_map(|plan| {
            plan.registrations
                .iter()
                .map(|r| r.attach.host)
                .chain(plan.update.hosts())
        }))
    {
        if !hosts.contains_key(&id) {
            return Err("checked private closure requires its original authorized host".into());
        }
        used_hosts.insert(id);
    }
    let mut wire_users = shared_inputs.clone();
    let mut literal_panic_plans = BTreeMap::new();
    let mut array_lookups = BTreeMap::new();
    let mut vector_literals = BTreeMap::new();
    let mut pattern_locals = BTreeMap::new();
    let mut strip_receivers = BTreeMap::new();
    let mut needs_pair = false;
    let mut ord_methods = crate::scalar_core::ord_methods::Methods::default();
    let mut wrapping = crate::scalar_core::wrapping::Methods::default();
    let private_words = mode == InputMode::Primitive && witnesses.is_empty();
    let mut extractions = crate::scalar_core::sum_methods::Methods::default();
    let mut index = 0;
    while index < order.len() {
        if order.len() > 256 {
            return Err("scalar function budget exceeded".into());
        }
        let declaration = declarations
            .get(&order[index])
            .ok_or("unknown LLBC callee")?;
        if projections.contains_key(&declaration.def_id)
            || events.contains_key(&declaration.def_id)
            || constructors.contains_key(&declaration.def_id)
        {
            index += 1;
            continue;
        }
        if let Some(witness) = external.get(&declaration.def_id) {
            for host in witness.hosts() {
                if !hosts.contains_key(&host) {
                    return Err("external ABI source host is not authorized".into());
                }
                used_hosts.insert(host);
            }
            index += 1;
            continue;
        }
        if let Some(leaf) = records.readonly_host_leaves.get(&declaration.def_id) {
            used_hosts.insert(leaf.host);
            if let Some(helper) = leaf.helper()
                && let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(helper)
            {
                entry.insert(c::FunctionId(order.len()));
                order.push(helper);
            }
            index += 1;
            continue;
        }
        let value_method = records.enums.value_method(declaration)?;
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || (declaration.src != "Normal"
                && !records.storage_plans.contains_key(&declaration.def_id)
                && value_method.is_none())
        {
            return Err("scalar Core requires local normal callees".into());
        }
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|e| {
                // The scalar decoder has no representation for trait objects.
                // Distinguish a real dynamic receiver from malformed LLBC.
                if declaration.body["Structured"]["locals"]["locals"]
                    .as_array()
                    .is_some_and(|locals| {
                        locals.iter().any(|local| {
                            local["ty"]["Untagged"]["Ref"][1]["Untagged"]["DynTrait"]["binder"]
                                .is_object()
                        })
                    })
                {
                    "dyn Trait dispatch is outside scalar Core".to_owned()
                } else {
                    format!("LLBC dependency body: {e}")
                }
            })?
        else {
            return Err("scalar Core requires structured body".into());
        };
        if mode == InputMode::Primitive
            && hosts.is_empty()
            && index < roots.len()
            && let Some(function) = records.vectors.constructor(source, declaration, &records)?
        {
            vector_literals.insert(declaration.def_id, function);
            index += 1;
            continue;
        }
        if private_words
            && hosts.is_empty()
            && index < roots.len()
            && let Some(bytes) = byte_tables::check(source, declaration, &records)?
        {
            array_lookups.insert(declaration.def_id, fixed_array::Lookup::Bytes(bytes));
            index += 1;
            continue;
        }
        if fixed_array::candidate(&body) {
            let lookup = fixed_array::check(source, declaration, &records.byte_intrinsics)?;
            array_lookups.insert(declaration.def_id, lookup);
            index += 1;
            continue;
        }
        if calls_wire_producer(&body.body, &wire_producers) {
            wire_users.insert(declaration.def_id);
        }
        select_storage_scope(&mut records, declaration.def_id, &wire_users, &wire_writers)?;
        if shared_inputs.contains(&declaration.def_id) {
            crate::llbc_storage_plan::owned_traversal::check_guarded(
                source,
                &declarations,
                declaration,
                &body,
                &records,
            )?;
        }
        if !records.fresh_host_records.contains_key(&declaration.def_id) {
            let sites =
                fresh_record::sites::discover(source, declaration, &owned_consumers, &records)?;
            records.fresh_host_records.insert(declaration.def_id, sites);
        }
        let fresh_records = fresh_host_records::Bound::bind(
            &body.body,
            &declaration.body,
            &records.fresh_host_records[&declaration.def_id],
        )?;
        let private_vectors = records.private_vectors(declaration, &body)?;
        let mut option_drops = if private_vectors.append.is_some() {
            optional_drops::Plan::bounded_traversal(&private_vectors)
        } else {
            optional_drops::Plan::build(
                &body,
                &declaration.body,
                &records,
                records.storage_plans.get(&declaration.def_id),
            )?
        };
        needs_pair |= option_drops.patterns.split();
        strip_receivers.insert(declaration.def_id, option_drops.strip_receivers().clone());
        option_drops.bind_private_observations(&private_vectors);
        option_drops.bind_fresh_record(&fresh_records);
        records.literal_panic = crate::scalar_core::literal_panic::Plan::build(
            &body,
            source,
            &declaration.body,
            &declarations,
            &records,
        )?;
        literal_panic_plans.insert(declaration.def_id, records.literal_panic.clone());
        let storage = records.storage_plans.get(&declaration.def_id);
        let mut appends = vector_appends::Sites::bind(&body, &declaration.body, &records, storage)?;
        option_drops.bind_returned(&appends);
        if let Some(site) = &private_vectors.append {
            appends.bind_direct(site)?;
        }
        let option_captures =
            readonly_option::Captures::bind(&body, &declaration.body, storage, &records)?;
        let mut markers = option_drops.patterns.locals();
        markers.extend(option_captures.marker_locals());
        pattern_locals.insert(declaration.def_id, markers);
        let planned = storage.is_some();
        let wire_index = if private_vectors.input.is_some() || private_vectors.owned_input.is_some()
        {
            vectors::length::Plan::build_with_private(
                &body,
                &declaration.body,
                &records,
                &appends,
                private_vectors,
            )?
            .index
        } else {
            vectors::index::Plan::build(&body, &declaration.body, &records)?
        };
        if wire
            && let Some(contract) =
                owned_text::host_window::Contract::discover(source, &body, &records)?
        {
            option_drops.bind_host_text(contract.verify_body(
                &body,
                &declaration.body,
                &records,
                &wire_index,
            )?);
            records.hosted_text.insert(declaration.def_id, contract);
        }
        let mut sites = vec![];
        call_sites(&body.body, &mut sites);
        if mode == InputMode::Primitive && hosts.is_empty() {
            if byte_view_root(source, declaration)
                && let Some(callee) = crate::scalar_core::text_calls::describe(declaration)
            {
                for local in body.locals.locals.iter().filter(|local| {
                    (1..=body.locals.arg_count).contains(&local.index)
                        && crate::scalar_core::promoted_str::shared_ref(local.ty.get())
                }) {
                    if let l::Type::Ref(_, inner, _) = local.ty.get()
                        && let l::Type::Adt(view) = inner.get()
                    {
                        records.owned_text.standalone_text(source, view.id)?;
                    }
                }
                records.text_callees.insert(declaration.def_id, callee);
            }
            for site in &sites {
                let l::Function::Regular(reference) = &site.call.func;
                let l::FunctionKind::Fun(id) = reference.kind;
                if !records.text_callees.contains_key(&id)
                    && let Some(target) = declarations.get(&id)
                    && let Some(callee) = crate::scalar_core::text_calls::describe_bytes(target)
                {
                    records.text_callees.insert(id, callee);
                }
            }
        }
        let search = sites
            .iter()
            .any(|site| owned_text::prefix::search::candidate(&records, site).is_some());
        if search {
            if mode != InputMode::Primitive || !hosts.is_empty() {
                return Err("str searches require an unhosted scalar root".into());
            }
            owned_text::prefix::search::check_copies(source, declaration)?;
        }
        scan_with_sites(
            &body.body,
            &records,
            &option_drops,
            planned,
            SourceSites {
                arrays: &Default::default(),
                appends: &appends,
                option_captures: &option_captures,
                fresh_records: &fresh_records,
            },
            Some(&wire_index),
        )?;
        for call in sites {
            if search
                && owned_text::prefix::search::checked(
                    &records,
                    call,
                    declaration.body["Structured"]["bound_body_regions"]
                        .as_u64()
                        .ok_or("missing str search regions")?,
                )?
                .is_some()
            {
                continue;
            }
            if records.literal_panic.constructor(call)
                || option_drops.byte_view(call)
                || option_captures.predicate(call).is_some()
                || option_drops.traversal_clone(call)
                || option_drops.patterns.method(call).is_some()
            {
                continue;
            }
            if let Some(id) = option_drops.host_text_target(call) {
                used_hosts.insert(id);
                continue;
            }
            let host = if fresh_records.owner(call).is_some() || appends.returned_call(call) {
                host_calls::target_with_cleanup(call, &records, true)?
            } else {
                host_calls::target(call, &records)?
            };
            if let Some(id) = host {
                used_hosts.insert(id);
                continue;
            }
            if ord_methods.discover(&source.translated, call)?
                || (private_words && wrapping.discover(&source.translated, call)?)
                || extractions.discover(&records, call)?
                || records.word_method(call)?.is_some()
                || records.cold_path(call)?
                || records.widening_from(call)?.is_some()
                || appends.field(call).is_some()
                || records.vectors.validate_len_call(call)?
                || records.vectors.validate_wire_index(call)?
                || records
                    .vectors
                    .validate_new_call(call, option_drops.call_has_elidable_cleanup(call))?
                || records
                    .owned_text
                    .validate_from_str_call(call, option_drops.call_has_elidable_cleanup(call))?
                || records
                    .owned_text
                    .validate_as_str_call(call, option_drops.call_has_elidable_cleanup(call))?
                || records
                    .owned_text
                    .validate_str_method(call, option_drops.call_has_elidable_cleanup(call))?
                    .is_some()
                || byte_slices::validate_call(call, &records.byte_intrinsics, &option_drops)?
                    .is_some()
            {
                continue;
            }
            let id = selected_call(
                call,
                &records,
                option_drops.call_has_elidable_cleanup(call),
                planned,
                None,
            )?;
            if let Some(callee) = declarations.get(&id)
                && let Some(receiver) = records.enums.value_method(callee)?
            {
                fieldless_enums::check_value_method_call(call, receiver)?;
            }
            if records.wire_scope && records.wire_callees.contains_key(&id) {
                if ids.get(&id).is_some_and(|known| known.0 <= index) && !wire_users.contains(&id) {
                    return Err("LLBC wire call reached a function already checked as owned".into());
                }
                wire_users.insert(id);
            }
            if let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(id) {
                entry.insert(c::FunctionId(order.len()));
                order.push(id);
            }
        }
        index += 1;
    }
    let mut types = BTreeMap::new();
    for declaration in source.translated.type_decls.iter().flatten() {
        if types.insert(declaration.def_id, declaration).is_some() {
            return Err("duplicate LLBC type identity".into());
        }
    }
    fn collect_type(
        t: &l::Type,
        types: &BTreeMap<l::Id, &l::TypeDeclaration>,
        records: &mut RecordContext,
        pending: &mut Vec<l::Id>,
    ) -> Result<()> {
        if let l::Type::Adt(adt) = t
            && let Some([ok, err]) = records.result_payloads(adt)?
        {
            collect_type(ok.get(), types, records, pending)?;
            return collect_type(err.get(), types, records, pending);
        }
        if let l::Type::Adt(adt) = t
            && let Some(payload) = records.optional_payload(adt)?
        {
            return collect_type(payload.get(), types, records, pending);
        }
        if ty(t).is_ok() || records.owned_text.is_string(t) {
            return Ok(());
        }
        if let l::Type::Ref(_, inner, access) = t
            && (!records.storage_plans.is_empty()
                || (matches!(access, l::Mutability::Shared) && records.is_wire(inner.get())))
        {
            return collect_type(inner.get(), types, records, pending);
        }
        if let Some(element) = records.vectors.element(t)? {
            return collect_type(element.get(), types, records, pending);
        }
        let l::Type::Adt(adt) = t else {
            return Err("record/scalar frontend refuses reference or unsupported type".into());
        };
        if records.enums.select(adt)? {
            return Ok(());
        }
        if adt.builtin.is_some() || adt.generics.values().any(|v| !v.is_empty()) {
            return Err("unsupported generic or builtin record".into());
        }
        if !types.contains_key(&adt.id) {
            return Err("unknown LLBC record identity".into());
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = records.ids.entry(adt.id) {
            entry.insert(c::RecordId(pending.len()));
            pending.push(adt.id);
        }
        Ok(())
    }
    let mut pending = vec![];
    for id in &order {
        select_storage_scope(&mut records, *id, &wire_users, &wire_writers)?;
        let declaration = declarations[id];
        let signature: l::Signature =
            serde_json::from_value(declaration.signature.clone()).map_err(|e| e.to_string())?;
        if let Some(plan) = constructors.get(id) {
            collect_type(signature.output.get(), &types, &mut records, &mut pending)?;
            for registration in &plan.registrations {
                let target: l::Signature =
                    serde_json::from_value(declarations[&registration.target].signature.clone())
                        .map_err(|e| e.to_string())?;
                let [_, event] = target.inputs.as_slice() else {
                    return Err("missing callback event".into());
                };
                collect_type(event.get(), &types, &mut records, &mut pending)?;
            }
            continue;
        }
        if let Some(event) = events.get(id) {
            let [app, ..] = signature.inputs.as_slice() else {
                return Err("external dispatch lost its checked receiver".into());
            };
            let l::Type::Ref(_, app, l::Mutability::Mut) = app.get() else {
                return Err("external dispatch lost its checked mutable receiver".into());
            };
            collect_type(app.get(), &types, &mut records, &mut pending)?;
            let constructor = declarations[&event.event_constructor()];
            let constructor: l::Signature = serde_json::from_value(constructor.signature.clone())
                .map_err(|error| error.to_string())?;
            collect_type(constructor.output.get(), &types, &mut records, &mut pending)?;
            continue;
        }
        if matches!(projections.get(id), Some(external::Projection::Consumed(_))) {
            collect_type(
                signature.inputs[0].get(),
                &types,
                &mut records,
                &mut pending,
            )?;
            continue;
        }
        if projections.contains_key(id) {
            let l::Type::Ref(_, input, l::Mutability::Shared) = signature.inputs[0].get() else {
                return Err("missing shared receiver".into());
            };
            collect_type(input.get(), &types, &mut records, &mut pending)?;
            collect_type(signature.output.get(), &types, &mut records, &mut pending)?;
            continue;
        }
        if let Some(witness) = external.get(id) {
            collect_type(
                witness.receiver(&signature)?,
                &types,
                &mut records,
                &mut pending,
            )?;
            continue;
        }
        for t in signature
            .inputs
            .iter()
            .chain(std::iter::once(&signature.output))
        {
            collect_type(t.get(), &types, &mut records, &mut pending)?;
        }
        if records.readonly_host_leaves.contains_key(id)
            || array_lookups.contains_key(id)
            || vector_literals.contains_key(id)
        {
            // The exact leaf witness already checked every local and original effect.
            continue;
        }
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|e| e.to_string())?
        else {
            return Err("expected structured body".into());
        };
        let plan = byte_slices::Plan::build(&body, &declaration.body, &records.byte_intrinsics)?;
        let private_vectors = records.private_vectors(declaration, &body)?;
        let mut appends = vector_appends::Sites::bind(
            &body,
            &declaration.body,
            &records,
            records.storage_plans.get(id),
        )?;
        if let Some(site) = &private_vectors.append {
            appends.bind_direct(site)?;
        }
        let vector_loans = vectors::length::Plan::build_with_private(
            &body,
            &declaration.body,
            &records,
            &appends,
            private_vectors,
        )?;
        let text_views = if records
            .storage_plans
            .get(id)
            .is_some_and(|plan| plan.readonly_field_owner.is_some())
        {
            // Inventory the declared types first. The deferred field witness
            // checks each text alias after the authorized host types are known.
            owned_text::view::Plan::default()
        } else if let Some(loan) = vector_loans.private.text_loan {
            owned_text::view::Plan::bounded_traversal(loan)
        } else if let Some(contract) = records.hosted_text.get(id) {
            contract
                .verify_body(&body, &declaration.body, &records, &vector_loans.index)?
                .into_text_views()
        } else {
            owned_text::view::Plan::with_strips(
                &body,
                &declaration.body,
                &records,
                &vector_loans.index,
                strip_receivers.get(id).unwrap_or(&BTreeSet::new()),
            )?
        };
        for local in &body.locals.locals {
            if pattern_locals
                .get(id)
                .is_some_and(|locals| locals.contains(&local.index))
            {
                continue;
            }
            if text_views.loans.contains(&local.index) {
                // The view plan checks this ephemeral reference against its
                // originally declared owned String, without ABI admission.
                continue;
            }
            if vector_loans.locals.contains(&local.index)
                || vector_loans.index.element_type(local.index).is_some()
            {
                let l::Type::Ref(_, inner, l::Mutability::Shared) = local.ty.get() else {
                    return Err("planned Vec loan type mismatch".into());
                };
                collect_type(inner.get(), &types, &mut records, &mut pending)?;
                continue;
            }
            if plan.locals.contains(&local.index)
                || appends.is_loan_local(local.index)
                || literal_panic_plans[id].erased_local(local.index)
                || records.fresh_host_records[id]
                    .iter()
                    .any(|site| local.index == site.loan || local.index == site.forwarded)
            {
                continue;
            }
            if private_words && wrapping.select_local(&source.translated, local.ty.get())? {
                continue;
            }
            collect_type(local.ty.get(), &types, &mut records, &mut pending)?;
        }
    }
    for id in &used_hosts {
        records.owned_reader = false;
        records.owned_traversal = None;
        records.wire_scope = wire_producers.contains(id);
        let signature: l::Signature = serde_json::from_value(declarations[id].signature.clone())
            .map_err(|error| error.to_string())?;
        let inputs = host_input_shapes(&signature, hosts[id], owned_consumers.contains_key(id))?;
        for ty in inputs
            .into_iter()
            .chain(std::iter::once(signature.output.get()))
        {
            collect_type(ty, &types, &mut records, &mut pending)?;
        }
    }
    records.owned_reader = false;
    records.owned_traversal = None;
    records.wire_scope = false;
    let mut index = 0;
    while index < pending.len() {
        if pending.len() > 256 {
            return Err("record layout budget exceeded".into());
        }
        let declaration = types[&pending[index]];
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.generics.values().any(|v| !v.is_empty())
        {
            return Err("record requires a local nongeneric struct".into());
        }
        let l::RecordKind::Struct(fields) = serde_json::from_value(declaration.kind.clone())
            .map_err(|e| format!("record shape: {e}"))?;
        // Private Core products use numeric slots. Only the unhosted scalar
        // output codec may expose this spelling as a computed data property.
        if fields.iter().any(|f| f.name == "__proto__")
            && (mode != InputMode::Primitive
                || !witnesses.is_empty()
                || fields
                    .iter()
                    .any(|f| !matches!(f.ty.get(), l::Type::Scalar(_))))
        {
            return Err("unsupported record field __proto__".into());
        }
        let mut layout = vec![];
        for field in fields {
            // Field labels follow the legacy Rust-property spelling policy,
            // not the stricter binding/export policy: `type` is valid data.
            let mut characters = field.name.chars();
            if !characters
                .next()
                .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                || !characters.all(|c| c == '_' || c.is_ascii_alphanumeric())
            {
                return Err("unsupported record field spelling".into());
            }
            collect_type(field.ty.get(), &types, &mut records, &mut pending)?;
            let ty = records.ty(field.ty.get())?;
            if matches!(ty, c::Type::Unit | c::Type::ByteSlice | c::Type::Str) {
                return Err("record fields must be unsigned/bool or admitted records".into());
            }
            layout.push(c::RecordField {
                name: field.name,
                ty,
            });
        }
        records.layouts.push(c::RecordLayout { fields: layout });
        index += 1;
    }
    if needs_pair {
        records.split_pair = Some(c::RecordId(records.layouts.len()));
        records.layouts.push(c::RecordLayout {
            fields: ["left", "right"]
                .map(|name| c::RecordField {
                    name: name.into(),
                    ty: c::Type::String,
                })
                .into(),
        });
    }
    wrapping.install(&mut records)?;
    check_record_traits(source, &records, declarations.values().copied())?;
    let mut calls = order
        .iter()
        .map(|id| {
            select_storage_scope(&mut records, *id, &wire_users, &wire_writers)?;
            if let Some(event) = events.get(id) {
                return Ok((
                    *id,
                    CallSignature {
                        function: ids[id],
                        parameters: event.parameters(&records)?,
                        result: c::Type::Unit,
                    },
                ));
            }
            if let Some(plan) = projections.get(id) {
                return Ok((*id, plan.signature(ids[id], &records)?));
            }
            if let Some(witness) = external.get(id) {
                return Ok((*id, external::signature(witness, ids[id], &records)?));
            }
            let declaration = declarations.get(id).ok_or("unknown LLBC callee")?;
            let signature: l::Signature =
                serde_json::from_value(declaration.signature.clone()).map_err(|e| e.to_string())?;
            Ok((
                *id,
                CallSignature {
                    function: ids[id],
                    parameters: crate::scalar_core::parameter_types(
                        &signature,
                        records.storage_plans.get(id),
                        &records,
                    )?,
                    result: records.returned_ty(signature.output.get())?,
                },
            ))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    // The scalar output codec writes a computed own property. Its check
    // does not extend to nested products or private record layouts.
    for (index, layout) in records.layouts.iter().enumerate() {
        if !layout.fields.iter().any(|field| field.name == "__proto__") {
            continue;
        }
        let ty = c::Type::Record(c::RecordId(index));
        if !order
            .iter()
            .take(roots.len())
            .any(|id| calls[id].result == ty)
            || records
                .layouts
                .iter()
                .flat_map(|record| &record.fields)
                .any(|field| field.ty == ty)
        {
            return Err("unsupported record field __proto__".into());
        }
    }
    let mut method_helpers = ord_methods.link(order.len(), &mut calls)?;
    method_helpers.extend(extractions.link(order.len() + method_helpers.len())?);
    records.extractions = extractions;
    let mut capabilities = vec![];
    let mut targets = HostTargets::default();
    for id in used_hosts {
        records.owned_reader = false;
        records.owned_traversal = None;
        records.wire_scope = wire_producers.contains(&id);
        let witness = hosts[&id];
        let source: l::Signature = serde_json::from_value(declarations[&id].signature.clone())
            .map_err(|error| error.to_string())?;
        let owned_consumer = owned_consumers.contains_key(&id);
        let parameters = host_input_shapes(&source, witness, owned_consumer)?
            .into_iter()
            .map(|ty| records.ty(ty))
            .collect::<Result<Vec<_>>>()?;
        let result = records.ty(source.output.get())?;
        let capability = c::HostCapabilityId(capabilities.len());
        records.host_signatures.insert(
            id,
            host_calls::HostSignature {
                capability,
                parameters: parameters.clone(),
                result,
            },
        );
        capabilities.push(c::HostCapability {
            name: witness.symbol.clone(),
            parameters,
            result,
        });
        let mappings = if matches!(result, c::Type::OptionalWireRecord(_)) {
            &mut targets.wire_imports
        } else if owned_consumer {
            &mut targets.owned_imports
        } else {
            &mut targets.imports
        };
        mappings.push(HostMapping {
            capability,
            specifier: witness.target_module.clone(),
            exported_name: witness.target_export.clone(),
        });
    }
    for (id, plan) in &records.storage_plans {
        let Some(owner) = plan.readonly_field_owner else {
            continue;
        };
        records.wire_scope = wire_users.contains(id);
        records.wire_writer = false;
        records.owned_reader = false;
        records.owned_traversal = None;
        if !plan.readonly_frame
            || plan.callees.iter().any(|target| {
                !records
                    .storage_plans
                    .get(target)
                    .is_some_and(|callee| callee.readonly_frame)
            })
        {
            return Err("private String field requires closed checked readonly callees".into());
        }
        let contract = owned_text::view::readonly_field::Contract::certify(
            source,
            declarations[id],
            &records,
            owner,
            plan.callees.clone(),
        )?;
        records.readonly_field_text.insert(*id, contract);
    }
    let wire_roots: Vec<_> = records
        .ids
        .iter()
        .filter_map(|(nominal, &record)| records.wire_records.contains(nominal).then_some(record))
        .collect();
    records.wire_fields = crate::wire_targets::enroll(
        &records.layouts,
        &wire_roots,
        &mut capabilities,
        &mut targets,
    )?;
    if !text_inputs.is_empty()
        || !shared_inputs.is_empty()
        || !projections.is_empty()
        || !external.is_empty()
        || !events.is_empty()
        || !constructors.is_empty()
    {
        targets.external = Some(c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        });
    }
    let mut functions = order
        .iter()
        .map(|id| {
            select_storage_scope(&mut records, *id, &wire_users, &wire_writers)?;
            if events.contains_key(id)
                || constructors.contains_key(id)
                || matches!(external.get(id), Some(external::WritableRoot::Update(_)))
            {
                // The closed, witnessed handlers receive indices after the
                // ordinary source functions have been assigned theirs.
                return Ok(c::Function {
                    parameters: calls[id].parameters.clone(),
                    result: calls[id].result,
                    blocks: vec![],
                });
            }
            if let Some(plan) = projections.get(id) {
                return plan.lower(
                    &records,
                    &mut crate::external_core::Effects {
                        function: ids[id],
                        capabilities: &mut capabilities,
                        abi: targets
                            .external
                            .as_mut()
                            .ok_or("missing projection authority")?,
                    },
                );
            }
            if let Some(witness) = external.get(id) {
                return external::lower(
                    witness,
                    ids[id],
                    &records,
                    &calls,
                    &mut capabilities,
                    targets.external.as_mut().expect("planned external ABI"),
                );
            }
            if let Some(function) = vector_literals.remove(id) {
                return Ok(function);
            }
            if let Some(lookup) = array_lookups.remove(id) {
                return match lookup {
                    fixed_array::Lookup::Inline(values) => {
                        Ok(fixed_array::lower(c::UInt::U32, values))
                    }
                    fixed_array::Lookup::Bytes(values) => {
                        Ok(fixed_array::lower(c::UInt::U8, values))
                    }
                    fixed_array::Lookup::Bound => {
                        records.literal_panic = Default::default();
                        crate::scalar_core::lower_with_arrays(
                            declarations[id],
                            &calls,
                            &records,
                            Some(source),
                        )
                    }
                };
            }
            if let Some(leaf) = records.readonly_host_leaves.get(id) {
                return crate::scalar_core::readonly_host_leaf::lower(
                    leaf, &calls[id], &records, &calls,
                );
            }
            records.literal_panic = literal_panic_plans
                .remove(id)
                .expect("planned discovered function");
            lower_raw(declarations[id], &calls, &records)
        })
        .collect::<Result<Vec<_>>>()?;
    functions.extend(method_helpers);
    records.owned_reader = false;
    records.owned_traversal = None;
    let mut lowered = LoweredLlbc {
        functions,
        records,
        calls,
        capabilities,
        targets,
    };
    for id in &order {
        if text_inputs.contains(id) {
            external::shared_input::wrap_text(&mut lowered, ids[id])?;
        }
        if shared_inputs.contains(id) {
            external::shared_input::wrap(&mut lowered, ids[id])?;
        }
        if let Some(external::WritableRoot::Update(plan)) = external.get(id) {
            let entry = ids[id];
            lowered.functions[entry.0] = plan.lower(entry, &mut lowered)?;
        }
        if let Some(event) = events.get(id) {
            let entry = ids[id];
            let body = event.lower(entry, &mut lowered)?;
            lowered.functions[entry.0] = body;
        }
        if let Some(plan) = constructors.get(id) {
            let entry = ids[id];
            let body = registration::lower(plan, &registered[id], entry, &hosts, &mut lowered)?;
            lowered.functions[entry.0] = body;
        }
    }
    let LoweredLlbc {
        functions,
        records,
        calls,
        capabilities,
        targets,
    } = lowered;
    if !records.private_vec_observations.is_empty()
        || !records.private_field_observations.is_empty()
        || !records.conditional_vec_producers.is_empty()
    {
        let witnesses = records
            .private_vec_observations
            .keys()
            .chain(records.private_field_observations.keys())
            .chain(records.conditional_vec_producers.keys())
            .filter_map(|id| ids.get(id).map(|index| index.0))
            .collect();
        private_vector_domain::check(&functions, roots.len(), &capabilities, &witnesses)?;
    }
    Ok(LoweredLlbc {
        functions,
        records,
        calls,
        capabilities,
        targets,
    })
}

#[cfg(test)]
mod private_dependencies {
    use super::*;

    #[test]
    #[ignore = "requires the retained unchanged TodoMVC source and authorized bindings"]
    fn checked_dom_helpers_lower_by_original_private_identity() {
        let input = std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap();
        let bindings = std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap();
        let source: l::Source = serde_json::from_slice(&std::fs::read(input).unwrap()).unwrap();
        let resolved =
            crate::llbc_host_capabilities::resolve(&source, &std::fs::read(bindings).unwrap())
                .unwrap();
        let names = ["required", "child", "remove_remaining"];
        let selected: Vec<_> = names
            .iter()
            .map(|name| {
                source
                    .translated
                    .fun_decls
                    .iter()
                    .flatten()
                    .find(|decl| {
                        decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(*name)
                    })
                    .unwrap()
                    .def_id
            })
            .collect();
        let profile = source.translated.pointer_width().unwrap();
        let lowered = lower_configured(
            &source,
            &[],
            profile,
            &resolved,
            true,
            None,
            PrivateDependencies {
                callees: &selected,
                hosts: &[],
            },
        )
        .unwrap_or_else(|failure| {
            let isolated: Vec<_> = selected
                .iter()
                .zip(names)
                .map(|(&callee, name)| {
                    let error = lower_configured(
                        &source,
                        &[],
                        profile,
                        &resolved,
                        true,
                        None,
                        PrivateDependencies {
                            callees: &[callee],
                            hosts: &[],
                        },
                    )
                    .err();
                    (name, error)
                })
                .collect();
            panic!("{failure}; private helper checks: {isolated:?}");
        });
        assert_eq!(lowered.functions[0].parameters, [c::Type::Str]);
        assert!(matches!(lowered.functions[0].result, c::Type::Record(_)));
        assert!(matches!(
            lowered.functions[1].parameters.as_slice(),
            [
                c::Type::RecordRef {
                    access: c::RecordAccess::ReadOnly,
                    ..
                },
                c::Type::Str
            ]
        ));
        assert!(matches!(
            lowered.functions[2].parameters.as_slice(),
            [c::Type::OptionalRecord(_)]
        ));
        assert!(
            lower_configured(
                &source,
                &[],
                profile,
                &resolved,
                true,
                None,
                PrivateDependencies {
                    callees: &[l::Id::MAX],
                    hosts: &[]
                }
            )
            .is_err()
        );
    }
}

#[cfg(test)]
mod revised_todo_registration;
