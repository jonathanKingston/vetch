//! Resolve the original bindings before invoking the functional frontend.
//! Charon supplies Rust visibility, signatures and the two optional source
//! restrictions. Checked live witnesses additionally require the original
//! Charon graph for borrows, host effects and cleanup order.
use super::{HostTargets, Result, Route, Type, UInt, compilation, llbc, profiles, unit_output};
use std::path::Path;

const STATIC_TEXT: &[u8] = include_bytes!("../../counter-host-bindings.json");

// The original project map selects one fixed policy. The functional
// validator independently authenticates its exact bytes, the actual Rust
// declarations and their erased borrow, producer and sink obligations.
fn select_hosts(
    source: &llbc::Source,
    bindings: &mut super::Bindings,
    project: bool,
) -> Result<Vec<String>> {
    let hosted = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern);
    if project {
        super::project(source, bindings, hosted);
    }
    if !hosted {
        return Ok(vec![]);
    }
    if !project {
        return Err("functional scalar input cannot carry host declarations".into());
    }
    let policy: serde_json::Value =
        serde_json::from_slice(STATIC_TEXT).map_err(|e| e.to_string())?;
    if policy["static_text_crate"] != source.translated.crate_name
        || policy["imports"] != serde_json::json!(bindings.imports)
    {
        return Err("unapproved static-text import table or source crate".into());
    }
    Ok(std::mem::take(&mut bindings.imports).into_keys().collect())
}

// Aeneas can erase a call to drop glue, even when it can panic. A proof
// about the extracted body cannot restore that effect. This is only a
// trigger for checking the selected graph, never permission to emit a call.
// Look through private helpers, switches and loops as well as root blocks.
// On the scalar path also check original casts. For example, the scalar
// exporter has no bool-to-word conversion or general byte arithmetic.
// Requiring a second lowering for every pure body would wrongly exclude
// local tuples that extraction eliminates.
fn needs_preflight(value: &serde_json::Value, scalar: bool) -> bool {
    match value {
        serde_json::Value::Object(fields) => {
            fields.contains_key("Drop")
                || fields.contains_key("Call")
                || (scalar && fields.contains_key("Cast"))
                || fields.values().any(|v| needs_preflight(v, scalar))
        }
        serde_json::Value::Array(items) => items.iter().any(|v| needs_preflight(v, scalar)),
        _ => false,
    }
}

// Select a check, never an intrinsic. The linked exporter checks the
// primitive declarations. The method validator also requires the original
// reachable LLBC operations and both paths through each Option eliminator.
fn signed_remainder(source: &llbc::Source) -> bool {
    source.translated.fun_decls.iter().flatten().any(|d| {
        matches!(d.item_meta.name.as_slice(),
            [krate, module, llbc::PathPart::Other(binder), name]
            if !d.item_meta.is_local && !d.item_meta.is_extern
                && krate.ident() == Some("core") && module.ident() == Some("num")
                && name.ident() == Some("checked_rem")
                && binder["Impl"]["Ty"]["skip_binder"]["Untagged"]["Scalar"]["Integer"]["Signed"] == "I32")
    })
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct BoundDocument {
    document: String,
    source: String,
}

#[path = "shared_collection_roles.rs"]
mod collections;
#[path = "shared_enum_observations.rs"]
mod observations;
#[path = "shared_signature.rs"]
mod signature;
use signature::public_signature;

// Roles are derived from the original Rust types, never from a supplied
// document. A malformed selection cannot retry through the ordinary path.
enum Group {
    Results(Vec<usize>),
    Payloads(Vec<&'static str>),
}

impl Group {
    fn select(source: &llbc::Source, roots: &[String], spec: &[u8]) -> Result<Option<Self>> {
        if let Some(tagged) = compilation::payloads::select_result_group(source, roots)? {
            return Ok(Some(Self::Results(tagged)));
        }
        Ok(compilation::payloads::select_payload_group(source, spec)?.map(Self::Payloads))
    }

    fn policy(&self) -> String {
        match self {
            Self::Results(indices) => format!(
                "result-module:{}",
                indices
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Self::Payloads(roles) => format!("payload-module:{}", roles.join(",")),
        }
    }

    fn emit(&self, document: &[u8], spec: &[u8]) -> Result<(String, String)> {
        match self {
            Self::Results(indices) => {
                let group: serde_json::Value =
                    serde_json::from_slice(document).map_err(|e| e.to_string())?;
                if group["tagged_indices"] != serde_json::json!(indices) {
                    return Err("unexpected Result group selection".into());
                }
                compilation::payloads::emit_result_group(document, spec)
            }
            Self::Payloads(roles) => {
                let docs: Vec<String> =
                    serde_json::from_slice(document).map_err(|e| e.to_string())?;
                if docs.len() != roles.len() {
                    return Err("unexpected payload group length".into());
                }
                for (doc, role) in docs.iter().zip(roles) {
                    let key = match *role {
                        "nested-payload-reads" => "nested_reads".to_owned(),
                        "nested-payload-outputs" => "nested_payloads".to_owned(),
                        _ => role.replace('-', "_"),
                    };
                    if !doc.starts_with(&format!("{{\"aeneas_{key}\":")) {
                        return Err("unexpected payload group role".into());
                    }
                }
                compilation::payloads::emit_group(document, spec)
            }
        }
    }
}

// Use the same source validator as the public LLBC value boundary. No
// source unit is printed. The functional worker and reader must still
// validate the selected declarations, callees, bytes and live effects.
fn check_value_source(input: &[u8], spec: &[u8], owned: bool) -> Result<()> {
    let live = compilation::payloads::compile_live(input, spec)?;
    if owned {
        live.check_owned_results()?;
    }
    Ok(())
}

// The separate reviewed package may only request a table already
// authorized by the shared compiler. The Rust declaration, generated
// axiom and checked functional body must still agree with that table.
fn emit_hosted(
    source: &llbc::Source,
    input: &[u8],
    bytes: &[u8],
    mut bindings: super::Bindings,
    extract: impl FnOnce(&[String], &[String], &str, Option<&[u8]>) -> Result<Vec<u8>>,
) -> Result<(String, String)> {
    let reviewed = profiles::reviewed(&bindings, bytes)?;
    if let Some((Route::External, authority)) = reviewed {
        Route::External.check(&bindings, false)?;
        let hosted = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|f| f.item_meta.is_extern);
        profiles::external_policy(&bindings, authority, hosted)?;
        let raw = super::manifest(
            source,
            &mut bindings,
            &mut super::Selection::default(),
            Route::External,
            None,
        )?;
        if !bindings.exports.is_empty() {
            return Err("unused live application rename".into());
        }
        let (unit, targets) =
            compilation::functional_browser::compile(input, raw.as_bytes(), authority, extract)?;
        return unit_output::emit(unit, targets, true).map_err(|e| e.to_string());
    }
    let Some((route @ (Route::Options | Route::Named), authority)) = reviewed else {
        return Err("unsupported functional host policy".into());
    };
    route.check(&bindings, false)?;
    let named = route == Route::Named;
    if named {
        if !bindings.exports.is_empty() || bindings.export_only.is_some() {
            return Err("functional callbacks require all original exports".into());
        }
    } else {
        profiles::option_policy(&bindings, authority)?;
    }
    if source.translated.pointer_width()? != core_ir::PointerWidth::Bits64 {
        return Err("expected a 64-bit source target".into());
    }
    let hosts: Vec<_> = std::mem::take(&mut bindings.imports).into_keys().collect();
    let mut foreign = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| f.item_meta.is_extern)
        .map(|f| match f.item_meta.name.as_slice() {
            [
                llbc::PathPart::Ident { ident: (owner, x) },
                llbc::PathPart::Ident { ident: (name, y) },
            ] if x == 0
                && y == 0
                && f.item_meta.is_local
                && owner == &source.translated.crate_name =>
            {
                Ok(name.clone())
            }
            _ => Err("unexpected hosted declaration".to_string()),
        })
        .collect::<Result<Vec<_>>>()?;
    foreign.sort();
    if foreign != hosts {
        return Err("unexpected hosted declaration".into());
    }
    let raw = super::manifest(
        source,
        &mut bindings,
        &mut super::Selection::default(),
        route,
        None,
    )?;
    if !bindings.exports.is_empty() {
        return Err("unused shared rename or import".into());
    }
    let mut manifest: serde_json::Value = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let names: Vec<String> =
        serde_json::from_value(manifest["roots"].clone()).map_err(|e| e.to_string())?;
    let (namespace, module, policy, plan) = if named {
        let edits =
            compilation::named_callbacks::functional::projection(input, raw.as_bytes(), authority)?;
        ("Named", "Named", "named-factories", Some(edits))
    } else {
        ("AuditSource", "Probe", "hosted-values", None)
    };
    let roots: Vec<_> = names.iter().map(|n| format!("{namespace}.{n}")).collect();
    let checked = extract(&roots, &hosts, policy, plan.as_deref())?;
    let reply: BoundDocument = serde_json::from_slice(&checked).map_err(|e| e.to_string())?;
    manifest["roots"] = serde_json::json!(roots);
    manifest["source_artifacts"] = serde_json::json!({
        "module_name":module,"llbc":std::str::from_utf8(input).map_err(|e|e.to_string())?,
        "lean_module":reply.source
    });
    if named {
        return compilation::named_callbacks::functional::compile(
            reply.document.as_bytes(),
            manifest.to_string().as_bytes(),
            authority,
        )?
        .emit();
    }
    let (unit, targets) = compilation::compile_hosted_values(
        reply.document.as_bytes(),
        manifest.to_string().as_bytes(),
        authority,
    )?;
    if unit.host_capabilities().len() != hosts.len() || unit.exports().len() != roots.len() {
        return Err("unexpected functional boundary".into());
    }
    unit_output::emit(unit, targets, false).map_err(|e| e.to_string())
}

pub fn emit(
    input: &[u8],
    output: &Path,
    bytes: &[u8],
    reviewed: bool,
    extract: impl FnOnce(&[String], &[String], &str, Option<&[u8]>) -> Result<Vec<u8>>,
) -> Result<()> {
    if output.extension().is_none_or(|ext| ext != "mjs") {
        return Err("expected .mjs output".into());
    }
    let source: llbc::Source =
        serde_json::from_slice(input).map_err(|e| format!("LLBC JSON: {e}"))?;
    if source.has_errors
        || source.charon_version != "0.1.336"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected Charon format".into());
    }
    let width = source.translated.pointer_width()?;
    let mut bindings = super::parse(bytes)?;
    // No hosted policy models user-defined destructors. Do not confuse
    // Drop with Charon's generated Destruct metadata on ordinary containers.
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|f| f.item_meta.is_extern)
        && source.translated.trait_decls.iter().flatten().any(|t| {
            t.item_meta.lang_item.as_deref() == Some("Drop")
                || t.item_meta.name.iter().map(llbc::PathPart::ident).eq([
                    Some("core"),
                    Some("ops"),
                    Some("drop"),
                    Some("Drop"),
                ])
        })
    {
        return Err("unsupported hosted destructor".into());
    }
    if reviewed && bindings.host_signatures.is_some() && !bindings.imports.is_empty() {
        let (js, types) = emit_hosted(&source, input, bytes, bindings, extract)?;
        return publish(output, js, types);
    }
    Route::Extended.check(&bindings, false)?;
    let hosts = select_hosts(&source, &mut bindings, profiles::project_map(bytes))?;
    let whole = bindings.export_only.is_none();
    let collection = reviewed && whole && hosts.is_empty() && collections::model(&source);
    let raw = super::manifest(
        &source,
        &mut bindings,
        &mut super::Selection::default(),
        Route::Extended,
        collection.then_some(super::RootEvidence::Raw(input)),
    )?;
    if !bindings.exports.is_empty() || !bindings.imports.is_empty() {
        return Err("unused shared rename or import".into());
    }
    if bindings.checked_add_only {
        // Keep this source restriction even if the translator simplifies an operation.
        profiles::add_only(&compilation::compile("llbc", input, raw.as_bytes())?)?;
    }
    let mut manifest: serde_json::Value = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let selected: Vec<String> =
        serde_json::from_value(manifest["roots"].clone()).map_err(|e| e.to_string())?;
    use core_ir::PointerWidth::{Bits32, Bits64};
    if collection {
        if width != Bits64
            || !bindings.owned_collections
            || bindings.checked_add_only
            || bindings.scalar_core_root.is_some()
            || selected
                .iter()
                .enumerate()
                .any(|(i, n)| manifest["exports"][i]["name"] != n.as_str())
        {
            return Err("expected an owned 64-bit collection and the original public names".into());
        }
        // The shared manifest has checked the embedded source for nested
        // public paths. Keep each module qualifier for the functional proof.
        let roots = collections::qualify(&source, &selected)?;
        let (policy, plan) = if roots.len() == 10 {
            (
                "collection-codec",
                Some(compilation::borrowed_pattern_projection(input)?),
            )
        } else {
            ("collection-actions", None)
        };
        // Mutable receiver loans and string operations require the
        // standalone storage checker with an empty external host table.
        compilation::compile_standalone_external(input, raw.as_bytes())?;
        let checked = extract(&roots, &[], policy, plan.as_deref())?;
        let reply: BoundDocument = serde_json::from_slice(&checked).map_err(|e| e.to_string())?;
        manifest["roots"] = serde_json::json!(roots);
        manifest["source_artifacts"] = serde_json::json!({
            "module_name":"Probe", "llbc": std::str::from_utf8(input).map_err(|e|e.to_string())?,
            "lean_module":reply.source
        });
        let (unit, targets) = compilation::compile_collection_actions(
            reply.document.as_bytes(),
            manifest.to_string().as_bytes(),
        )?;
        if !collections::local_effects(&unit, &targets) || unit.exports().len() != selected.len() {
            return Err("unexpected functional boundary".into());
        }
        let (js, types) = unit_output::emit(unit, targets, true).map_err(|e| e.to_string())?;
        return publish(output, js, types);
    }
    if whole
        && width == Bits64
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none()
        && hosts.is_empty()
        && let Some(group) = Group::select(&source, &selected, raw.as_bytes())?
    {
        if selected
            .iter()
            .enumerate()
            .any(|(i, n)| manifest["exports"][i]["name"] != n.as_str())
        {
            return Err("closed groups require original public names".into());
        }
        let roots: Vec<String> = selected
            .iter()
            .map(|n| format!("AuditSource.{n}"))
            .collect();
        check_value_source(input, raw.as_bytes(), bindings.owned_collections)?;
        let checked = extract(&roots, &[], &group.policy(), None)?;
        let reply: BoundDocument = serde_json::from_slice(&checked).map_err(|e| e.to_string())?;
        manifest["roots"] = serde_json::json!(roots);
        manifest["source_artifacts"] = serde_json::json!({
            "module_name":"Probe", "llbc": std::str::from_utf8(input).map_err(|e|e.to_string())?,
            "lean_module":reply.source
        });
        let (js, types) = group.emit(reply.document.as_bytes(), manifest.to_string().as_bytes())?;
        return publish(output, js, types);
    }

    let allow_bytes = reviewed
        && !whole
        && hosts.is_empty()
        && bindings.owned_collections
        && bindings.readable_locals
        && !bindings.compact_locals
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none();
    let signatures = selected
        .iter()
        .map(|name| public_signature(&source, name, allow_bytes))
        .collect::<Result<Vec<_>>>()?;
    let bounded = signatures.iter().any(signature::Signature::bytes);
    let records = signatures.iter().any(signature::Signature::owned_record);
    let signed = signatures.iter().any(signature::Signature::signed);
    let byte_controls = signatures.iter().any(signature::Signature::byte_port);
    if byte_controls {
        if !allow_bytes
            || signed
            || records
            || bounded
            || !signatures.iter().all(signature::Signature::byte_input)
            || (width == Bits32 && !compilation::wasm32_target(input))
        {
            return Err("expected unhosted byte and word controls".into());
        }
        // Check all original switch tags and dead branches before extraction.
        // Only the separately certified Aeneas document is emitted.
        compilation::compile("llbc", input, raw.as_bytes())?;
    }
    let generic = signatures.iter().any(signature::Signature::signed_pair);
    if generic && (!whole || signatures.iter().filter(|s| s.owned_record()).count() != 1) {
        return Err("expected one signed pair in a complete module".into());
    }
    if signed
        && ((records && !generic)
            || bounded
            || !hosts.is_empty()
            || bindings.checked_add_only
            || bindings.scalar_core_root.is_some())
    {
        return Err("expected unhosted fixed-width scalar operations".into());
    }
    // This is a routing hint only. The worker requires the complete
    // first-order Charon graph, an isolated self-edge and a checked
    // unreachability proof on the exact projected source and program.
    let cycle = reviewed
        && whole
        && !bounded
        && !signed
        && !generic
        && hosts.is_empty()
        && width == Bits64
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none()
        && source.translated.fun_decls.iter().flatten().any(|d| {
            let rows = &d.body["Structured"]["body"]["statements"];
            d.item_meta.is_local
                && rows[1]["kind"]["Loop"]["statements"][0]["kind"]["Continue"] == 0
        });
    // The project map already supports fresh flat word returns. No
    // collection argument or nested owned result is implied by a loop.
    let flat_cycle = cycle
        && profiles::project_map(bytes)
        && signatures.iter().all(signature::Signature::flat_return);
    if records
        && !generic
        && (bounded
            || !(bindings.owned_collections || flat_cycle)
            || !hosts.is_empty()
            || bindings.checked_add_only
            || bindings.scalar_core_root.is_some())
    {
        return Err("record returns require unhosted owned collections".into());
    }
    let observations = if whole
        && !cycle
        && !signed
        && !bounded
        && !records
        && hosts.is_empty()
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none()
        && width == Bits64
    {
        observations::Observations::select(&source)?
    } else {
        None
    };
    // Do not reinterpret a width edit on a 64-bit host as a wasm target.
    // The Lean exporter and the Core verifier separately restrict the body.
    let fixed32 = width == Bits32
        && !byte_controls
        && !bounded
        && !records
        && !signed
        && hosts.is_empty()
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none()
        && compilation::wasm32_target(input);
    let methods = signed && !generic && whole && signed_remainder(&source);
    // The readable CLI also accepts a statement with only its assignment
    // kind. Require the complete original graph to validate in Core before
    // allowing the checked worker to supply non-executable metadata.
    let envelopes = reviewed
        && whole
        && bounded
        && !bindings.checked_add_only
        && !bindings.compact_locals
        && bindings.scalar_core_root.is_none()
        && hosts.is_empty()
        && width == Bits64
        && source.translated.fun_decls.iter().flatten().any(|d| {
            d.item_meta.is_local
                && d.body["Structured"]["body"]["statements"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|s| s["kind"]["Loop"]["statements"].as_array())
                    .flatten()
                    .any(|s| s.get("id").is_none() && s["kind"].get("Assign").is_some())
        });
    if envelopes {
        compilation::compile("llbc", input, raw.as_bytes())?;
    }
    let policy = match (bounded, width) {
        (false, Bits32) if byte_controls => "byte-controls32",
        (false, Bits64) if byte_controls => "byte-controls64",
        (true, _) if !hosts.is_empty() => return Err("bounded views cannot authorize hosts".into()),
        (true, Bits32) => "bytes32",
        (true, Bits64) if envelopes => "byte-envelopes",
        (true, Bits64) => "bytes64",
        (false, Bits64) if generic => "generic-module",
        (false, Bits64) if methods => "word-methods",
        (false, Bits64) if signed => "word-bits",
        (false, Bits64) if cycle => "silent-cycle",
        (false, Bits64) if records => "records",
        (false, Bits64) => observations
            .as_ref()
            .map_or("scalar", observations::Observations::policy),
        (false, Bits32) if fixed32 => "fixed32",
        (false, Bits32) => return Err("expected a 64-bit source target".into()),
    };
    let roots: Vec<_> = selected
        .iter()
        .map(|name| format!("AuditSource.{name}"))
        .collect();
    manifest["roots"] = serde_json::json!(roots);
    // Select exactly one source validator before starting the worker.
    // A failed admission must never fall through to a second frontend.
    if policy == "enum-results" {
        check_value_source(input, raw.as_bytes(), bindings.owned_collections)?;
    } else if !bindings.checked_add_only
        && !byte_controls
        && !envelopes
        && hosts.is_empty()
        && source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_local && needs_preflight(&d.body, policy == "scalar"))
    {
        // Keep the reviewed value boundary for scalar signatures with private
        // payloads. Direct Core lowering can now accept Result::unwrap, which
        // the functional scalar exporter cannot certify.
        if policy == "scalar" && compilation::payloads::uses_value_layout(&source, raw.as_bytes())?
        {
            check_value_source(input, raw.as_bytes(), bindings.owned_collections)?;
        } else {
            compilation::compile("llbc", input, raw.as_bytes())?;
        }
    }
    let checked = extract(&roots, &hosts, policy, None)?;
    let document = if !bounded && !fixed32 && !byte_controls && !methods && hosts.is_empty() {
        checked
    } else {
        let reply: BoundDocument = serde_json::from_slice(&checked).map_err(|e| e.to_string())?;
        manifest["source_artifacts"] = serde_json::json!({
            "module_name": if methods { "Linked" } else { "Probe" }, "llbc": std::str::from_utf8(input).map_err(|e| e.to_string())?,
            "lean_module": reply.source
        });
        reply.document.into_bytes()
    };
    if let Some(checks) = observations {
        checks.check(&document)?;
    }
    let manifest = manifest.to_string();
    let (unit, targets) = if bounded {
        (
            compilation::compile_bounded_bytes(&document, manifest.as_bytes(), width)?,
            HostTargets::default(),
        )
    } else if byte_controls {
        (
            compilation::compile_byte_controls(&document, manifest.as_bytes(), width)?,
            HostTargets::default(),
        )
    } else if fixed32 {
        (
            compilation::compile_fixed_decisions32(&document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else if generic {
        (
            compilation::compile_generic_module(&document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else if methods {
        (
            compilation::compile_word_methods(&document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else if signed {
        (
            compilation::compile_word_bits(&document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else if policy == "enum-results" {
        (
            compilation::compile_enum_results(&document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else if hosts.is_empty() {
        (
            compilation::compile("aeneas", &document, manifest.as_bytes())?,
            HostTargets::default(),
        )
    } else {
        compilation::compile_static_text_host(&document, manifest.as_bytes(), STATIC_TEXT)?
    };
    let names: signature::Names = serde_json::from_slice(&document).map_err(|e| e.to_string())?;
    if unit.host_capabilities().len() != hosts.len() || unit.exports().len() != signatures.len() {
        return Err("unexpected functional boundary".into());
    }
    for (index, (export, signature)) in unit.exports().iter().zip(signatures).enumerate() {
        if export.function.0 != index || !signature.matches(&unit, &names, index) {
            return Err(format!(
                "functional signature disagrees with {}",
                selected[index]
            ));
        }
    }
    if bindings.checked_add_only {
        if bounded {
            profiles::bounded_add_only(&unit)?;
        } else {
            profiles::add_only(&unit)?;
        }
    }
    let (js, types) = if generic {
        unit_output::emit_closed_calls(&unit)
    } else if bounded {
        // Reuse still requires the backend's same-view, same-offset loop
        // prefix proof. Every other profile observes each length access.
        let reuse_guard = bindings.readable_locals && bindings.compact_locals;
        unit_output::emit_byte_reads(&unit, backend_js::ByteReads::BoundedWords { reuse_guard })
    } else {
        unit_output::emit(unit, targets, false)
    }
    .map_err(|e| e.to_string())?;
    publish(output, js, types)
}

fn publish(output: &Path, js: String, types: String) -> Result<()> {
    llbc_emit_js::publication::write_new(&[
        (output.with_extension("d.mts"), types),
        (output.to_path_buf(), js),
    ])
}
