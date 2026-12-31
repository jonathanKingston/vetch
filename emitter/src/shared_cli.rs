//! Shared production bindings adapter. A job selects a single checked
//! frontend, then lowers through Core and the shared Oxc backend.
#[path = "shared_aeneas.rs"]
#[allow(
    dead_code,
    reason = "only the separately linked Aeneas command uses this adapter"
)]
pub mod aeneas;
#[path = "shared_profiles.rs"]
mod profiles;
#[path = "unit_output.rs"]
mod unit_output;
use core_ir::{Type, UInt};
use llbc_emit_js::{
    compilation::{self, HostTargets},
    llbc,
    public_roots::{self, Input},
};
use profiles::Route;
use serde::{Deserialize, Deserializer, de};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;
type Signatures = BTreeMap<String, (Vec<String>, String)>;
type Imports = BTreeMap<String, (String, String)>;

// A repeated symbol must not replace the first binding during JSON decoding.
fn unique<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    deserializer: D,
) -> std::result::Result<BTreeMap<String, T>, D::Error> {
    struct Symbols<T>(std::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> de::Visitor<'de> for Symbols<T> {
        type Value = BTreeMap<String, T>;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("a table of unique symbols")
        }
        fn visit_map<M: de::MapAccess<'de>>(
            self,
            mut map: M,
        ) -> std::result::Result<Self::Value, M::Error> {
            let mut symbols = BTreeMap::new();
            while let Some((name, binding)) = map.next_entry()? {
                if symbols.insert(name, binding).is_some() {
                    return Err(de::Error::custom("duplicate binding symbol"));
                }
            }
            Ok(symbols)
        }
    }
    deserializer.deserialize_map(Symbols(std::marker::PhantomData))
}

fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

fn signatures<'de, D: Deserializer<'de>>(
    d: D,
) -> std::result::Result<Option<Signatures>, D::Error> {
    unique(d).map(Some)
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Bindings {
    #[serde(deserialize_with = "unique")]
    exports: BTreeMap<String, String>,
    #[serde(deserialize_with = "unique")]
    imports: Imports,
    #[serde(deserialize_with = "present")]
    export_only: Option<Vec<String>>,
    owned_collections: bool,
    checked_add_only: bool,
    pub readable_locals: bool,
    pub compact_locals: bool,
    #[serde(deserialize_with = "present")]
    scalar_core_root: Option<String>,
    #[serde(deserialize_with = "signatures")]
    host_signatures: Option<Signatures>,
    #[serde(deserialize_with = "present")]
    callback_state: Option<String>,
}

pub fn parse(bytes: &[u8]) -> Result<Bindings> {
    parse_object(bytes)
}

fn parse_object<T: de::DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    // Serde's derived struct deserializer would also accept positional arrays.
    if bytes.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err("expected bindings object".into());
    }
    serde_json::from_slice(bytes).map_err(|err| format!("shared bindings JSON: {err}"))
}

// Only browser-host-bindgen's three-field document requests legacy import
// naming. Keep the shared, policy and proof readers on their original schema.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BrowserBindings {
    export_only: Vec<String>,
    #[serde(deserialize_with = "unique")]
    imports: Imports,
    stable_host_imports: bool,
}

fn compiler_bindings(bytes: &[u8]) -> Result<(Bindings, Option<bool>)> {
    // Inspect only the selector. Decode the original bytes so duplicate
    // fields and duplicate symbols are still visible to the strict reader.
    let shape: serde_json::Value = parse_object(bytes)?;
    if shape.get("stable_host_imports").is_none() {
        return Ok((parse(bytes)?, None));
    }
    let browser: BrowserBindings = parse_object(bytes)?;
    let bindings = Bindings {
        export_only: Some(browser.export_only),
        imports: browser.imports,
        ..Default::default()
    };
    Ok((bindings, Some(browser.stable_host_imports)))
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|err| format!("{}: {err}", path.display()))
}

fn identifier(name: &str) -> bool {
    name.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
        && name.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
}

/// Track the actual manifest decisions, including implicit exports. The
/// optional machine-readable output is published with the complete module.
#[derive(Default)]
struct Selection {
    public: BTreeSet<String>,
    inventory: Vec<(usize, String, String)>,
    arities: BTreeMap<String, usize>,
    compiler: bool,
}

// The functional collection path receives only Charon bytes. Only packaged
// LLBC input may also carry feature evidence checked by Cargo.
#[derive(Clone, Copy)]
enum RootEvidence<'a> {
    Raw(&'a [u8]),
    Packaged(&'a Input),
}

fn manifest(
    source: &llbc::Source,
    bindings: &mut Bindings,
    public: &mut Selection,
    route: Route,
    evidence: Option<RootEvidence<'_>>,
) -> Result<String> {
    let mut selected = bindings
        .export_only
        .take()
        .map(|names| {
            let set: BTreeSet<_> = names.iter().cloned().collect();
            if set.is_empty() || set.len() != names.len() {
                return Err("empty or duplicate export_only selection");
            }
            Ok(set)
        })
        .transpose()?;
    let mut scalar_options = false;
    let mut nested = vec![];
    let mut roots = vec![];
    let mut exports = vec![];
    let mut names = BTreeSet::new();
    for (index, item) in source.translated.fun_decls.iter().enumerate() {
        let Some(decl) = item else { continue };
        let meta = &decl.item_meta;
        if decl.def_id != index {
            return Err("inconsistent LLBC function identity".into());
        }
        if bindings.checked_add_only
            && meta.is_local
            && decl.src == "Normal"
            && (meta.is_extern || !meta.attr_info.public)
        {
            return Err("add-only requires a complete unhosted module".into());
        }
        if !meta.is_local || meta.is_extern || !meta.attr_info.public || decl.src != "Normal" {
            continue;
        }
        // Do not require a public path for a retained private-module callee.
        // An unused rename must still refer to a real public declaration.
        if public.compiler
            && let Some(only) = &selected
            && let Some(name) = meta.name.last().and_then(llbc::PathPart::ident)
            && !only.contains(name)
            && !public.public.contains(name)
        {
            bindings.exports.remove(name);
            continue;
        }
        // A merged workspace also contains public functions from dependencies.
        // Only the explicit external selection may exclude these other paths.
        if route == Route::External
            && selected.as_ref().is_some_and(|set| {
                meta.name
                    .last()
                    .and_then(llbc::PathPart::ident)
                    .is_none_or(|n| !set.contains(n))
            })
        {
            continue;
        }
        use llbc::PathPart::Ident;
        let (owner, x, name, y) = match meta.name.as_slice() {
            [Ident { ident: (owner, x) }, Ident { ident: (name, y) }] => (owner, x, name, y),
            [
                Ident { ident: (owner, x) },
                Ident { ident: (module, z) },
                Ident { ident: (name, y) },
            ] if evidence.is_some() && z == 0 && identifier(module) => {
                nested.push((index, module.as_str(), name.as_str()));
                (owner, x, name, y)
            }
            _ => return Err("expected crate-level public root".into()),
        };
        if owner != &source.translated.crate_name || x != 0 || y != 0 || !identifier(name) {
            return Err("invalid public root identity".into());
        }
        if !public.public.insert(name.clone()) {
            return Err("ambiguous public root".into());
        }
        if selected.as_mut().is_some_and(|set| !set.remove(name)) {
            continue;
        }
        let export = bindings
            .exports
            .remove(name)
            .unwrap_or_else(|| name.clone());
        // Dynamic import resolves a callable "then" as a thenable.
        if export == "then" {
            return Err("unsafe then export for dynamic import".into());
        }
        if !identifier(&export) || !names.insert(export.clone()) {
            return Err("invalid or duplicate JS export".into());
        }
        if public.compiler {
            let arity = decl.signature["inputs"]
                .as_array()
                .ok_or("missing public function inputs")?
                .len();
            public.arities.insert(export.clone(), arity);
            public.inventory.push((index, name.clone(), export.clone()));
        }
        // Only the packaged, unhosted owned-collection request has
        // authority for a live scalar Option. No host policy is inferred.
        if route == Route::Extended
            && evidence.is_some()
            && bindings.owned_collections
            && compilation::scalar_option_signature(source, decl)
        {
            scalar_options = true;
        }
        exports.push(json!({"name":export,"function":roots.len()}));
        roots.push(name.as_str());
    }
    if roots.is_empty() || selected.is_some_and(|set| !set.is_empty()) {
        return Err("missing public selection".into());
    }
    if !nested.is_empty() {
        let owner = &source.translated.crate_name;
        match evidence.ok_or("missing nested root evidence")? {
            RootEvidence::Raw(bytes) => public_roots::verify(bytes, owner, &nested)?,
            RootEvidence::Packaged(unit) => unit.verify(owner, &nested)?,
        }
    }
    if let Some(root) = &bindings.scalar_core_root {
        profiles::scalar_root(source, root, &roots)?;
    }
    let boundary = if route == Route::Options || scalar_options {
        "checked_rust_options"
    } else {
        "checked_rust_scalars"
    };
    let manifest = json!({"roots":roots,"exports":exports,"boundary":boundary}).to_string();
    Ok(manifest)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Adapter,
    Single,
    Project,
    Paired,
}

fn project(source: &llbc::Source, bindings: &mut Bindings, hosted: bool) {
    // The reviewed project map spans several independent CLI commands.
    // Foreign declarations still require the original complete import
    // table and explicit policy. Never discard a present but private name.
    if !hosted {
        bindings.imports.clear();
    }
    bindings.exports.retain(|symbol, _| {
        source.translated.fun_decls.iter().flatten().any(|decl| {
            decl.item_meta.name.last().and_then(llbc::PathPart::ident) == Some(symbol.as_str())
        })
    });
}

fn compile(
    unit: &Input,
    bindings: &mut Bindings,
    authority: &mut Option<Vec<u8>>,
    public: &mut Selection,
    route: Route,
    scope: Scope,
    mode: Mode,
) -> Result<(String, String)> {
    let input = unit.bytes();
    let mut decoded = compilation::LlbcInput::new(input);
    let source = decoded.source()?;
    let hosted = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern);
    let packaged = scope != Scope::Adapter;
    let reviewed = matches!(mode, Mode::Reviewed | Mode::Compiler);
    if reviewed && scope == Scope::Project && hosted {
        // Only this exact multi-command map can request the separately
        // embedded static-text policy. The resolver checks the crate,
        // foreign declarations, builtin identities and import signatures.
        *authority = Some(include_bytes!("../../counter-host-bindings.json").to_vec());
    }
    let standalone = mode == Mode::Standalone || (reviewed && authority.is_none());
    if standalone
        && (hosted
            || authority.is_some()
            || (scope != Scope::Project && !bindings.imports.is_empty()))
    {
        return Err("standalone input cannot carry host authority".into());
    }
    if scope == Scope::Project {
        project(source, bindings, hosted);
    }
    // Keep hosted, special arithmetic profiles and the older adapter under
    // their original crate-level selection rules.
    let evidence =
        (packaged && !hosted && !bindings.checked_add_only && bindings.scalar_core_root.is_none())
            .then_some(RootEvidence::Packaged(unit));
    if route == Route::Named {
        let policy = authority
            .take()
            .ok_or("explicit named callback authority required")?;
        let table = parse(&policy)?;
        if !hosted
            || bindings.imports != table.imports
            || bindings.host_signatures != table.host_signatures
            || bindings.callback_state != table.callback_state
        {
            return Err("production bindings disagree with named callback authority".into());
        }
        let manifest = manifest(source, bindings, public, route, None)?;
        let unit = compilation::named_callbacks::compile(input, manifest.as_bytes(), &policy)?;
        bindings.imports.clear();
        return unit.emit();
    }
    // The separate three-argument entry authorizes unhosted operations
    // only. The empty table is fixed independently of the source. A hint
    // chooses exactly one existing validator, never a retry on error.
    let standalone = standalone && evidence.is_some();
    if mode == Mode::Compiler && standalone && profiles::collection_signature(source, bindings) {
        bindings.owned_collections = true;
    }
    let record_input = if standalone && bindings.owned_collections {
        profiles::record_input(source, bindings)
    } else {
        None
    };
    let route = if record_input == Some(profiles::RecordInput::External) {
        Route::External.check(bindings, false)?;
        *authority = Some(br#"{"imports":{},"host_signatures":{}}"#.to_vec());
        Route::External
    } else {
        route
    };
    if route == Route::External {
        let policy = authority
            .take()
            .ok_or("explicit external host authority required")?;
        profiles::external_policy(bindings, &policy, hosted)?;
        let manifest = manifest(source, bindings, public, route, evidence)?;
        if hosted
            && let Some(pair) =
                compilation::dom::emit_if_scalar_state(input, manifest.as_bytes(), &policy)?
        {
            bindings.imports.clear();
            return Ok(pair);
        }
        if standalone && let Some(pair) = decoded.emit_mixed(manifest.as_bytes())? {
            return Ok(pair);
        }
        let (unit, targets) = if standalone {
            compilation::compile_standalone_external(input, manifest.as_bytes())?
        } else {
            compilation::compile_hosted_llbc_external(input, manifest.as_bytes(), &policy)?
        };
        // Only an independently checked policy or the fixed empty one can reach this point.
        bindings.imports.clear();
        return unit_output::emit(unit, targets, true).map_err(|e| e.to_string());
    }
    let first = public.inventory.len();
    let manifest = manifest(source, bindings, public, route, evidence)?;
    if standalone
        && mode == Mode::Compiler
        && route == Route::Extended
        && evidence.is_some()
        && let Some(plan) = decoded.collection_edits(manifest.as_bytes())?
    {
        return backend_js::collection_edits::lower(&plan);
    }
    if standalone
        && mode == Mode::Compiler
        && route == Route::Extended
        && evidence.is_some()
        && !bindings.owned_collections
        && let Some(graph) = compilation::procedures::mixed(&decoded, &public.inventory[first..])?
    {
        return backend_js::procedures::lower(&graph);
    }
    if standalone
        && route == Route::Extended
        && (bindings.owned_collections
            || (mode == Mode::Compiler
                && compilation::private_storage_mixture(source, manifest.as_bytes())?))
        && let Some(pair) = decoded.emit_mixed(manifest.as_bytes())?
    {
        return Ok(pair);
    }
    if standalone
        && route == Route::Extended
        && bindings.owned_collections
        && let Some(pair) = compilation::text_maps::emit(source, input, manifest.as_bytes())?
    {
        return Ok(pair);
    }
    if record_input == Some(profiles::RecordInput::Product) {
        let live = compilation::payloads::compile_live_products(input, manifest.as_bytes())?;
        return Ok((live.emit()?, live.declarations()?));
    }
    if standalone
        && route == Route::Extended
        && bindings.owned_collections
        && let Some(unit) = decoded.word_vectors(manifest.as_bytes())?
    {
        return unit.emit();
    }
    if standalone
        && route == Route::Extended
        && bindings.owned_collections
        && let Some(results) = decoded.string_results(manifest.as_bytes())?
    {
        return results.emit();
    }
    if standalone
        && route == Route::Extended
        && bindings.owned_collections
        && let Some(unit) = decoded.string_arguments(manifest.as_bytes())?
    {
        return unit_output::emit(unit, HostTargets::default(), false).map_err(|e| e.to_string());
    }
    if standalone
        && bindings.owned_collections
        && let Some(unit) = decoded.returned_text(manifest.as_bytes())?
    {
        return unit_output::emit_indexed(&unit, false).map_err(|e| e.to_string());
    }
    // Keep the explicit-policy command's original refusal surface.
    let plain_values = (standalone || (scope == Scope::Single && !bindings.owned_collections))
        && route == Route::Extended
        && evidence.is_some()
        && authority.is_none()
        && bindings.imports.is_empty()
        && if mode == Mode::Compiler && standalone && !bindings.owned_collections {
            compilation::payloads::uses_compiler_layout(source, manifest.as_bytes())?
        } else {
            compilation::payloads::uses_value_layout(source, manifest.as_bytes())?
        };
    if standalone
        && plain_values
        && bindings.owned_collections
        && let Some(unit) =
            compilation::payloads::option_results::compile(input, manifest.as_bytes())?
    {
        return unit.emit();
    }
    if standalone
        && plain_values
        && bindings.owned_collections
        && let Some(unit) =
            compilation::payloads::result_inputs::compile(input, manifest.as_bytes())?
    {
        return unit.emit();
    }
    if route == Route::Live || plain_values {
        if hosted || !bindings.imports.is_empty() {
            return Err("live payloads require an unhosted module".into());
        }
        let live = compilation::payloads::compile_live(input, manifest.as_bytes())?;
        if bindings.owned_collections {
            live.check_owned_results()?;
        }
        return Ok((live.emit()?, live.declarations()?));
    }
    if route == Route::Owned {
        if hosted || !bindings.imports.is_empty() {
            return Err("owned payloads require an unhosted module".into());
        }
        // Select the checked text-field path by public result type
        // before compiling. Never retry a rejected owned payload.
        if let Some(unit) = decoded.returned_text(manifest.as_bytes())? {
            return unit_output::emit_indexed(&unit, false).map_err(|e| e.to_string());
        }
        let owned = compilation::payloads::compile(input, manifest.as_bytes())?;
        if bindings.owned_collections {
            owned.check_owned_results()?;
        }
        return Ok((owned.emit()?, owned.declarations()?));
    }
    let (unit, mappings) = if hosted {
        let policy = authority
            .take()
            .ok_or("explicit checked host authority required")?;
        if route == Route::Options {
            profiles::option_policy(bindings, &policy)?;
        } else {
            // Only the reviewed static-text resolver authorizes renamed imports.
            // It checks the exact *original* policy bytes and source declarations.
            let table: serde_json::Value =
                serde_json::from_slice(&policy).map_err(|_| "invalid host policy")?;
            if !table["static_text_crate"].is_string()
                || table["imports"] != json!(bindings.imports)
            {
                return Err("production imports disagree with static-text authority".into());
            }
        }
        let checked = compilation::compile_hosted_llbc(input, manifest.as_bytes(), &policy)?;
        for capability in checked.0.host_capabilities() {
            bindings
                .imports
                .remove(&capability.name)
                .ok_or("unbound host capability")?;
        }
        checked
    } else if mode == Mode::Compiler && standalone && route == Route::Extended && evidence.is_some()
    {
        let unit = decoded.compile_standalone(manifest.as_bytes())?;
        // Optional records need a second look at the original Copy evidence.
        // Decode it lazily, only if the lowered signature or fields require it.
        decoded = compilation::LlbcInput::new(input);
        (unit, vec![])
    } else if route == Route::Extended
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none()
    {
        (
            compilation::compile_canonical_llbc(input, manifest.as_bytes())?,
            vec![],
        )
    } else {
        (
            compilation::compile("llbc", input, manifest.as_bytes())?,
            vec![],
        )
    };
    if bindings.checked_add_only {
        profiles::add_only(&unit)?;
    }
    if (!standalone || mode != Mode::Compiler || bindings.owned_collections)
        && unit
            .records()
            .iter()
            .flat_map(|r| &r.fields)
            .any(|f| f.name == "__proto__")
    {
        return Err("unsupported record field __proto__".into());
    }
    if standalone
        && route == Route::Extended
        && bindings.owned_collections
        && unit.exports().iter().any(|e| {
            let ir = unit.functions()[e.function.0].ir();
            ir.parameters
                .iter()
                .chain([&ir.result])
                .any(|t| matches!(t, Type::OptionalRecord(_)))
        })
    {
        compilation::record_options::check(decoded.source()?, manifest.as_bytes())?;
        let checked = core_ir::record_options::Checked::new(&unit)?;
        let module = backend_js::record_options::lower(&checked).map_err(|e| e.to_string())?;
        return Ok((
            module.source().to_owned(),
            llbc_emit_js::declarations::record_options(&checked)?,
        ));
    }
    // Keep the opt-in surface inside the existing declaration intersection.
    let live_options =
        route == Route::Extended && unit.boundary() == core_ir::Boundary::CheckedRustOptions;
    // The reviewed CLI can receive a collection setting even when the
    // selected public interface consists entirely of scalars. It changes
    // no byte guards and grants no hosted, record or collection layout.
    let public_bytes = standalone
        && route == Route::Extended
        && unit.boundary() == core_ir::Boundary::CheckedRustScalars
        && (!bindings.owned_collections || mode == Mode::Reviewed)
        && unit.records().is_empty()
        && unit.exports().iter().all(|export| {
            let ir = unit.functions()[export.function.0].ir();
            ir.parameters.iter().chain([&ir.result]).all(|t| {
                matches!(
                    t,
                    Type::UInt(UInt::U8 | UInt::U32)
                        | Type::Bool
                        | Type::I32
                        | Type::F64
                        | Type::Unit
                )
            })
        });
    let scalar = |ty| {
        matches!(ty, Type::UInt(UInt::U32) | Type::Bool)
            || (mode == Mode::Compiler
                && standalone
                && matches!(ty, Type::UInt(UInt::U8 | UInt::U64)))
            || (public_bytes && ty == Type::UInt(UInt::U8))
            || (route == Route::Extended && matches!(ty, Type::I32 | Type::F64))
            || (live_options
                && matches!(
                    ty,
                    Type::Option(
                        core_ir::OptionPayload::UInt(UInt::U32)
                            | core_ir::OptionPayload::Bool
                            | core_ir::OptionPayload::I32
                            | core_ir::OptionPayload::F64
                    )
                ))
    };
    // These values cross the boundary only on return. Existing Oxc
    // converters allocate a fresh public object/array at each location.
    // This grants no ability to consume an input collection or alias.
    let owned_boundary = packaged
        && !hosted
        && route == Route::Extended
        && !live_options
        && bindings.owned_collections
        && !bindings.checked_add_only
        && bindings.scalar_core_root.is_none();
    let owned_result = |ty| {
        owned_boundary
            && matches!(
                ty,
                Type::String
                    | Type::Vector(
                        core_ir::VectorElement::UInt(UInt::U32) | core_ir::VectorElement::Record(_)
                    )
            )
    };
    for export in unit.exports() {
        let ir = unit.functions()[export.function.0].ir();
        if ir.parameters.iter().any(|&t| {
            !scalar(t)
                && (t != Type::ByteSlice || live_options)
                && !(route == Route::Options && t == Type::Option(core_ir::OptionPayload::String))
        }) || !(scalar(ir.result)
            || owned_result(ir.result)
            || (mode == Mode::Compiler && standalone && ir.result == Type::UInt(UInt::Usize))
            || (mode == Mode::Compiler
                && owned_boundary
                && ir.result == Type::Vector(core_ir::VectorElement::UInt(UInt::U8)))
            // Only top-level fresh returns. This grants no authority
            // for vectors nested in an arbitrary record.
            || (owned_boundary && matches!(ir.result, Type::Vector(
                core_ir::VectorElement::Bool | core_ir::VectorElement::I32 | core_ir::VectorElement::F64)))
            || ir.result == Type::Unit
            || (route == Route::Options
                && matches!(
                    ir.result,
                    Type::Option(
                        core_ir::OptionPayload::OptionalString | core_ir::OptionPayload::String
                    ) | Type::Vector(core_ir::VectorElement::UInt(UInt::U32))
                ))
            || matches!(ir.result, Type::Record(_)))
        {
            return Err("unsupported shared public signature".into());
        }
    }
    if live_options && !unit.records().is_empty() {
        return Err("scalar Option boundary refuses aggregate layouts".into());
    }
    // An owned return may contain a fresh standard scalar Option.
    // Keep ordinary input, live Option and hosted profiles unchanged.
    // Authenticate the raw Copy evidence for every selected source body.
    let optional_field = |ty| {
        matches!(
            ty,
            Type::Option(core_ir::OptionPayload::UInt(UInt::U32) | core_ir::OptionPayload::Bool)
        )
    };
    let fields = standalone
        && owned_boundary
        && unit
            .records()
            .iter()
            .flat_map(|r| &r.fields)
            .any(|f| optional_field(f.ty));
    if fields {
        if unit.functions().len() != unit.exports().len() {
            return Err("optional fields require closed public roots".into());
        }
        compilation::record_options::check(decoded.source()?, manifest.as_bytes())?;
    }
    if unit.records().iter().flat_map(|r| &r.fields).any(|f| {
        !identifier(&f.name)
            || !(scalar(f.ty)
                || owned_result(f.ty)
                // The checked LLBC unit carries the original repr(u32) tags.
                // A fresh output can expose one of these tags in a field.
                // This does not grant an enum input or a hosted conversion.
                || (standalone
                    && owned_boundary
                    && matches!(f.ty, Type::Enum(id) if id.0 < unit.enums().len()))
                || (fields && optional_field(f.ty))
                || (bindings.owned_collections && matches!(f.ty, Type::Record(_))))
    }) {
        return Err("unsupported shared record layout".into());
    }
    // The legacy loop recognizer only folds a byte index under both
    // local flags. Preserve the ordinary index check in every other
    // standalone unhosted profile, even when its bound is provable.
    if packaged && route == Route::Extended && !hosted && !live_options {
        let compact = bindings.readable_locals && bindings.compact_locals;
        if mode == Mode::Compiler
            && !compact
            && let Some(reads) = backend_js::bounded_byte_reads(&unit)
        {
            return unit_output::emit_byte_reads(&unit, reads).map_err(|e| e.to_string());
        }
        return unit_output::emit_indexed(&unit, compact).map_err(|e| e.to_string());
    }
    unit_output::emit(
        unit,
        HostTargets {
            imports: mappings,
            ..HostTargets::default()
        },
        false,
    )
    .map_err(|e| e.to_string())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Explicit,
    Standalone,
    Reviewed,
    Compiler,
}

pub fn run(args: &[OsString]) -> Result<()> {
    run_with(args, None, Mode::Explicit)
}

/// The packaged CLI reads the configuration once, selects exactly one linked
/// shared profile and passes those same bytes here. The ordinary adapter
/// retains its original explicit mode selection and strict per-job bindings.
pub fn run_with(args: &[OsString], packaged: Option<&[u8]>, mode: Mode) -> Result<()> {
    if mode == Mode::Reviewed && (packaged.is_none() || args.len() != 3) {
        return Err("usage: llbc-emit-js-reviewed INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    }
    if mode == Mode::Standalone && (packaged.is_none() || args.len() != 3) {
        return Err("usage: llbc-emit-js-standalone INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    }
    let usage = if packaged.is_some() {
        "usage: llbc-emit-js-shared INPUT.llbc OUTPUT.mjs BINDINGS.json [--with INPUT.llbc OUTPUT.mjs] [--host-bindings POLICY.json [--wire-views --external-views | --checked-options] | --owned-payloads | --live-payloads]"
    } else {
        "usage: llbc-emit-js --shared INPUT.llbc OUTPUT.mjs BINDINGS.json [--canonical-output] [--with INPUT.llbc OUTPUT.mjs] [--host-bindings POLICY.json [--wire-views --external-views] | --owned-payloads]"
    };
    let [input, output, config, options @ ..] = args else {
        return Err(usage.into());
    };
    let mut jobs = vec![(input, output)];
    let mut roots = None;
    let mut report = None;
    let mut cargo = None;
    let options = if mode == Mode::Compiler {
        match options {
            [] => (),
            [flag, file] if (flag == "--export-arities" || flag == "--export-inventory")
                && !file.is_empty() && !file.as_encoded_bytes().starts_with(b"--") => {
                report = Some((flag, PathBuf::from(file)));
            }
            [flag, charon, package, args @ ..] if flag == "--cargo-roots" && !args.is_empty() => {
                // The registry checks only use the current offline lockfile.
                // Ordinary package selection can still create its first lock.
                let paths = match args {
                    [lock, offline, arities, file, paths @ ..]
                        if lock == "--locked" && offline == "--offline"
                            && arities == "--export-arities" && !paths.is_empty()
                            && !file.is_empty() && !file.as_encoded_bytes().starts_with(b"--") => {
                        report = Some((arities, PathBuf::from(file)));
                        paths
                    }
                    _ => args,
                };
                cargo = Some((Path::new(charon), package.to_str().ok_or("expected UTF-8 package ID")?));
                roots = Some(paths);
            }
            [flag, paths @ ..] if flag == "--selected-roots" && !paths.is_empty() => {
                roots = Some(paths);
            }
            _ => return Err("usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json [--export-inventory OUTPUT.json | --export-arities OUTPUT.json | --selected-roots crate::NAME ...]".into()),
        }
        &[][..]
    } else {
        options
    };
    let (mut route, mut options) = match options {
        _ if packaged.is_some() => (Route::Extended, options),
        [flag, rest @ ..] if flag == "--canonical-output" => (Route::Extended, rest),
        _ => (Route::Standard, options),
    };
    if let [flag, input, output, rest @ ..] = options
        && flag == "--with"
    {
        jobs.push((input, output));
        options = rest;
    }
    let mut policy = match options {
        [] => None,
        [flag, path] if flag == "--host-bindings" => Some(read(Path::new(path))?),
        [flag, path, options]
            if packaged.is_some()
                && flag == "--host-bindings"
                && options == "--checked-options" =>
        {
            route = Route::Options;
            Some(read(Path::new(path))?)
        }
        [flag, path, mode]
            if packaged.is_some() && flag == "--host-bindings" && mode == "--named-callbacks" =>
        {
            route = Route::Named;
            Some(read(Path::new(path))?)
        }
        [flag, path, wire, external]
            if route == Route::Extended
                && flag == "--host-bindings"
                && wire == "--wire-views"
                && external == "--external-views" =>
        {
            route = Route::External;
            Some(read(Path::new(path))?)
        }
        [flag] if packaged.is_some() && flag == "--live-payloads" => {
            route = Route::Live;
            None
        }
        [flag] if route == Route::Extended && flag == "--owned-payloads" => {
            route = Route::Owned;
            None
        }
        _ => return Err(usage.into()),
    };
    // Preflight both module names before compiling either half of a pair.
    for (_, output) in &jobs {
        llbc_emit_js::publication::check_module_output(Path::new(output))?;
    }
    let project = jobs.len() == 1 && packaged.is_some_and(profiles::project_map);
    let (mut bindings, naming) = match packaged {
        Some(bytes) if mode == Mode::Compiler => compiler_bindings(bytes)?,
        Some(bytes) => (parse(bytes)?, None),
        None => (parse(&read(Path::new(config))?)?, None),
    };
    if matches!(mode, Mode::Reviewed | Mode::Compiler)
        && let Some(bytes) = packaged
        && !project
        && let Some((selected, table)) = profiles::reviewed(&bindings, bytes)?
    {
        route = selected;
        policy = Some(table.to_vec());
    }
    // Check authority first. The shared backend can honor either legacy
    // naming and ordering mode only when there are no host imports to name.
    if let Some(stable) = naming
        && !bindings.imports.is_empty()
    {
        return Err(format!(
            "stable_host_imports={stable} requires an empty imports table"
        ));
    }
    if project && matches!(route, Route::Owned | Route::Live) {
        // The project table is shared. Only the explicit flag selects a codec.
        bindings.owned_collections = true;
    }
    route.check(&bindings, jobs.len() > 1)?;
    if jobs.len() > 1 && bindings.export_only.is_some() {
        return Err("export_only requires a single module".into());
    }
    let scope = if packaged.is_none() {
        Scope::Adapter
    } else if project {
        Scope::Project
    } else if jobs.len() == 1 {
        Scope::Single
    } else {
        Scope::Paired
    };
    let mut files = vec![];
    let mut public = Selection {
        compiler: mode == Mode::Compiler,
        ..Default::default()
    };
    for (input, output) in jobs {
        let output = PathBuf::from(output);
        let unit = if let Some(paths) = roots {
            let paths = paths
                .iter()
                .map(|s| s.to_str().ok_or("expected UTF-8 starting path"))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let (unit, names) = if let Some((charon, package)) = cargo {
                public_roots::from_cargo(
                    charon,
                    package,
                    &paths,
                    Path::new(input),
                    report.is_some(),
                )?
            } else {
                let bytes = read(Path::new(input))?;
                let names = public_roots::selected_names(&bytes, &paths)?;
                (Input::raw(bytes), names)
            };
            if let Some(mut filter) = bindings.export_only {
                filter.sort();
                if filter != names {
                    return Err("export_only conflicts with --start-from".into());
                }
            }
            // A whole-crate rename table may also name roots that Charon
            // deliberately omitted. Scope it to this explicit extraction.
            // Keep all host authority and ordinary full-module checks intact.
            bindings
                .exports
                .retain(|name, _| names.binary_search(name).is_ok());
            bindings.export_only = Some(names);
            unit
        } else {
            Input::raw(read(Path::new(input))?)
        };
        let (js, types) = compile(
            &unit,
            &mut bindings,
            &mut policy,
            &mut public,
            route,
            scope,
            mode,
        )?;
        if cargo.is_some() {
            files.push((PathBuf::from(input), unit.into_text()?));
        }
        files.push((output.with_extension("d.mts"), types));
        files.push((output, js));
    }
    if !bindings.exports.is_empty() || !bindings.imports.is_empty() || policy.is_some() {
        return Err("unused shared rename, import or host authority".into());
    }
    if let Some((flag, file)) = report {
        let text = if flag == "--export-arities" {
            serde_json::to_string_pretty(&public.arities)
        } else {
            serde_json::to_string_pretty(&public.inventory)
        }
        .map_err(|e| e.to_string())?;
        files.push((file, text));
    }
    llbc_emit_js::publication::write_new(&files)
}
