//! Frontend selection and manifest admission; no JS generation or legacy shim.
use crate::{aeneas_core, llbc, llbc_unit, scalar_core::JoinPolicy};
use core_ir::{
    Boundary, CompilationUnit, Export, ExternalAbi, FunctionId, HostCapability, HostCapabilityId,
};
use serde::Deserialize;
use std::collections::BTreeSet;

pub mod aeneas_live;
mod bounded_bytes;
mod collection_edits;
pub mod dom;
pub use bounded_bytes::compile_bounded_bytes;
mod fixed_decisions;
pub use fixed_decisions::{compile_byte_controls, compile_fixed_decisions32, wasm32_target};
mod mixed;
pub use mixed::{emit_mixed, private_storage_mixture};
pub mod functional_browser;
pub mod named_callbacks;
mod offsets;
pub mod payloads;
pub mod procedures;
mod record_input;
pub use record_input::{RecordInput, record_root};
pub mod record_module;
pub mod record_options;
mod returned_text;
mod string_arguments;
mod string_builders;
pub mod text_maps;
mod text_values;
pub mod word_vectors;
pub use crate::scalar_core::slice_iterators::bytes::position_candidate as byte_position;
pub use returned_text::compile_returned_text;
pub use string_arguments::char_predicates::candidate as char_predicate;
pub use string_arguments::results::compile_aeneas_text_results;
pub(crate) use string_arguments::results::{ErrorInput as TextResultError, Plan as TextResultPlan};
pub use string_arguments::{compile_string_arguments, results::compile_string_results};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExportSpec {
    name: String,
    function: usize,
}
#[derive(Deserialize)]
enum BoundarySpec {
    #[serde(rename = "checked_rust_scalars")]
    Scalars,
    #[serde(rename = "checked_rust_text")]
    Text,
    #[serde(rename = "checked_rust_options")]
    Options,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    roots: Vec<String>,
    exports: Vec<ExportSpec>,
    boundary: BoundarySpec,
    #[serde(default, deserialize_with = "source_artifacts")]
    source_artifacts: Option<aeneas_core::SourceArtifacts>,
    /// Records that stand for Rust payload enums, shown at the export
    /// boundary as `{ $tag: "Variant", field: value }` (the default emitter's
    /// wire shape). Variants are listed in declaration order with their field
    /// names (`_0`, `_1`, … for tuple variants); variant `V`'s field `i` is the
    /// record field named `V_i`.
    #[serde(default)]
    payload_views: Vec<PayloadViewSpec>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PayloadViewSpec {
    record: usize,
    variants: Vec<(String, Vec<String>)>,
}
fn payload_key(name: &str) -> bool {
    let mut chars = name.chars();
    name != "__proto__"
        && chars
            .next()
            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
}
fn payload_views(
    program: &Program,
    specs: Vec<PayloadViewSpec>,
) -> Result<Vec<(core_ir::RecordId, core_ir::PayloadView)>, String> {
    specs
        .into_iter()
        .map(|spec| {
            let layout = program
                .records
                .get(spec.record)
                .ok_or("unknown payload view record")?;
            let mut variants = vec![];
            for (variant, keys) in spec.variants {
                if !payload_key(&variant) || variants.iter().any(|(v, _)| v == &variant) {
                    return Err("unsupported payload variant name".to_owned());
                }
                let mut fields: Vec<(String, usize)> = vec![];
                for (i, key) in keys.into_iter().enumerate() {
                    let slot_name = format!("{variant}_{i}");
                    let slot = layout
                        .fields
                        .iter()
                        .position(|f| f.name == slot_name)
                        .ok_or("payload view field has no record slot")?;
                    if !payload_key(&key) || fields.iter().any(|(k, _)| k == &key) {
                        return Err("unsupported payload field name".to_owned());
                    }
                    fields.push((key, slot));
                }
                variants.push((variant, fields));
            }
            Ok((
                core_ir::RecordId(spec.record),
                core_ir::PayloadView { variants },
            ))
        })
        .collect()
}
fn source_artifacts<'de, D>(
    deserializer: D,
) -> Result<Option<aeneas_core::SourceArtifacts>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    aeneas_core::SourceArtifacts::deserialize(deserializer).map(Some)
}
pub struct HostMapping {
    pub capability: HostCapabilityId,
    pub specifier: String,
    pub exported_name: String,
}

pub struct WireFieldMapping {
    pub capability: HostCapabilityId,
    pub field: usize,
}
#[derive(Default)]
pub struct HostTargets {
    pub imports: Vec<HostMapping>,
    pub owned_imports: Vec<HostMapping>,
    pub wire_imports: Vec<HostMapping>,
    pub wire_fields: Vec<WireFieldMapping>,
    pub external: Option<ExternalAbi>,
}
/// Raw frontend output. Close and validate it before target generation.
pub struct Program {
    pub functions: Vec<core_ir::Function>,
    pub records: Vec<core_ir::RecordLayout>,
    pub enums: Vec<core_ir::EnumLayout>,
}

fn byte_consumers(
    source: &llbc::Source,
    roots: &[String],
) -> Result<Option<(Program, Boundary)>, String> {
    let Some((functions, boundary)) =
        crate::scalar_core::slice_iterators::bytes::lower(source, roots)?
    else {
        return Ok(None);
    };
    Ok(Some((
        Program {
            functions,
            records: vec![],
            enums: vec![],
        },
        boundary,
    )))
}

/// Select a boundary before lowering. This never authorizes a body. The
/// ordinary LLBC decoder, nominal declaration and Core validators still
/// check the complete selected program, including all argument identities.
pub fn scalar_option_signature(source: &llbc::Source, decl: &llbc::Declaration) -> bool {
    let Ok(sig) = serde_json::from_value::<llbc::Signature>(decl.signature.clone()) else {
        return false;
    };
    sig.inputs.iter().chain([&sig.output]).any(|ty| {
        use llbc::{IntegerType, Scalar, Type};
        let Type::Adt(adt) = ty.get() else {
            return false;
        };
        let Some(Some(def)) = source.translated.type_decls.get(adt.id) else {
            return false;
        };
        let Ok(Some(payload)) = llbc::option_schema::payload(def, adt) else {
            return false;
        };
        match payload.get() {
            Type::Scalar(Scalar::Bool) => true,
            Type::Scalar(Scalar::Float(w)) => w == "F64",
            Type::Scalar(Scalar::Integer(IntegerType::Signed(w))) => w == "I32",
            other => other.unsigned("U32"),
        }
    })
}

pub fn compile(frontend: &str, input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if frontend != "llbc" && matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("checked Option inputs require LLBC".into());
    }
    match frontend {
        "aeneas" => {
            let (program, profile) = aeneas_core::lower_with_profile(
                input,
                &manifest.roots,
                manifest.source_artifacts.as_ref(),
            )?;
            close_aeneas_results(program, profile, manifest)
        }
        "llbc" => LlbcInput::new(input).lower(manifest, JoinPolicy::Paths),
        _ => Err("unknown scalar frontend".into()),
    }
}

pub fn compile_standalone(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    LlbcInput::new(input).compile_standalone(manifest)
}

/// Only the canonical unhosted adapter opts into shared scalar continuations.
pub fn compile_canonical_llbc(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    LlbcInput::new(input).lower(checked_manifest(manifest)?, JoinPolicy::CanonicalScalars)
}

impl LlbcInput<'_> {
    /// Move the probed source into lowering. Specialization can mutate it only
    /// after the final route has been chosen and all probe borrows have ended.
    pub fn compile_standalone(self, manifest: &[u8]) -> Result<CompilationUnit, String> {
        self.lower(checked_manifest(manifest)?, JoinPolicy::Compiler)
    }

    fn lower(self, manifest: Manifest, joins: JoinPolicy) -> Result<CompilationUnit, String> {
        let input = self.bytes;
        let (program, profile) = {
            let (source, profile) = self.into_checked(&manifest)?;
            if matches!(manifest.boundary, BoundarySpec::Scalars)
                && let Some(program) =
                    string_arguments::char_predicates::lower(&source, &manifest.roots, profile)?
            {
                return close_at_boundary(
                    program,
                    profile,
                    manifest,
                    vec![],
                    None,
                    Boundary::CheckedRustStrings,
                );
            }
            if let Some(unit) = mixed::fields::selected(&source, profile, &manifest)? {
                return Ok(unit);
            }
            if matches!(manifest.boundary, BoundarySpec::Scalars)
                && let Some((program, boundary)) = byte_consumers(&source, &manifest.roots)?
            {
                return close_at_boundary(program, profile, manifest, vec![], None, boundary);
            }
            if let Some(program) = word_vectors::fresh_loops(&source, &manifest)? {
                return close_program(program, profile, manifest, vec![], None);
            }
            if matches!(manifest.boundary, BoundarySpec::Scalars)
                && let Some(program) = text_values::with_closures(&source, input, &manifest.roots)?
            {
                return close_at_boundary(
                    program,
                    profile,
                    manifest,
                    vec![],
                    None,
                    Boundary::CheckedRustStrings,
                );
            }
            // Resolve closed static text ranges before iterator desugaring.
            if matches!(manifest.boundary, BoundarySpec::Scalars)
                && let Some(program) = llbc_unit::static_text_table(&source, &manifest.roots)?
            {
                return close_program(program, profile, manifest, vec![], None);
            }
            let mut source = crate::llbc_specialization::prepare(source, input, &manifest.roots)?;
            crate::llbc_specialization::local_loans::lower(&mut source, input, &manifest.roots)?;
            crate::scalar_core::ranges::desugar(&mut source, &manifest.roots)?;
            crate::scalar_core::slice_iterators::desugar(&mut source, &manifest.roots)?;
            if matches!(manifest.boundary, BoundarySpec::Scalars)
                && let Some((program, boundary)) =
                    lower_text_calls(&source, profile, &manifest.roots)?
            {
                return close_at_boundary(program, profile, manifest, vec![], None, boundary);
            }
            (
                if matches!(manifest.boundary, BoundarySpec::Options) {
                    llbc_unit::lower_options(&source, &manifest.roots, profile, &[])?.0
                } else if joins != JoinPolicy::Paths
                    && matches!(manifest.boundary, BoundarySpec::Scalars)
                {
                    llbc_unit::lower_joined(&source, &manifest.roots, profile, joins)?
                } else {
                    llbc_unit::lower_unit(&source, &manifest.roots, profile)?
                },
                profile,
            )
        };
        close_program(program, profile, manifest, vec![], None)
    }
}

fn lower_text_calls(
    source: &llbc::Source,
    profile: core_ir::PointerWidth,
    roots: &[String],
) -> Result<Option<(Program, Boundary)>, String> {
    if string_builders::selected(source, roots) {
        return Ok(Some((
            string_builders::lower(source, profile, roots)?,
            Boundary::CheckedRustText,
        )));
    }
    if text_values::selected(source, roots) {
        let program = text_values::lower(source, roots)?;
        // Keep integer-only formatting on the scalar boundary. Borrowed
        // inputs use the checked string boundary.
        let boundary = if program
            .functions
            .iter()
            .any(|f| f.parameters.contains(&core_ir::Type::Str))
        {
            Boundary::CheckedRustStrings
        } else {
            Boundary::CheckedRustScalars
        };
        return Ok(Some((program, boundary)));
    }
    if llbc_unit::uses_byte_views(source, roots)? {
        return Ok(Some((
            llbc_unit::lower_unit(source, roots, profile)?,
            Boundary::CheckedRustText,
        )));
    }
    Ok(None)
}

/// A functional Aeneas export that returns a private `Result` is exported
/// through Core's canonical packer (`{ ok, err }` option slots), as the LLBC
/// payload path exports it.
fn close_aeneas_results(
    mut program: Program,
    profile: core_ir::PointerWidth,
    mut manifest: Manifest,
) -> Result<CompilationUnit, String> {
    if manifest
        .exports
        .iter()
        .any(|e| e.function >= manifest.roots.len())
    {
        return Err("export must refer to a selected root".into());
    }
    let mut packers: Vec<(core_ir::ResultType, FunctionId, core_ir::RecordId)> = vec![];
    let mut exports = vec![];
    for e in std::mem::take(&mut manifest.exports) {
        let root = FunctionId(e.function);
        let Some(function) = program.functions.get(e.function) else {
            return Err("export must refer to a selected root".into());
        };
        let core_ir::Type::Result(layout) = function.result else {
            exports.push(Export {
                name: e.name,
                function: root,
            });
            continue;
        };
        let parameters = function.parameters.clone();
        let (packer, record) = match packers.iter().find(|(l, _, _)| *l == layout) {
            Some(&(_, packer, record)) => (packer, record),
            None => {
                let record = core_ir::RecordId(program.records.len());
                program.records.push(core_ir::RecordLayout {
                    fields: core_ir::result_packing::fields(layout)?,
                });
                let packer = FunctionId(program.functions.len());
                program
                    .functions
                    .push(core_ir::result_packing::pack(layout, record)?);
                packers.push((layout, packer, record));
                (packer, record)
            }
        };
        let wrapper = FunctionId(program.functions.len());
        program.functions.push(core_ir::result_packing::wrapper(
            parameters, root, packer, record,
        ));
        exports.push(Export {
            name: e.name,
            function: wrapper,
        });
    }
    let boundary = match manifest.boundary {
        BoundarySpec::Scalars => Boundary::CheckedRustScalars,
        BoundarySpec::Text => Boundary::CheckedRustText,
        BoundarySpec::Options => Boundary::CheckedRustOptions,
    };
    let views = payload_views(&program, manifest.payload_views)?;
    let unit = validate_program(program, profile, boundary, exports, vec![], None)?;
    if views.is_empty() {
        Ok(unit)
    } else {
        unit.with_payload_views(views)
    }
}

pub(crate) use string_arguments::project_choice;

/// Pure scalar Option results and optional text discriminants. Only the checked
/// Option boundary admits an optional String argument.
pub fn compile_option_values(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    let (text, boundary) = match manifest.boundary {
        BoundarySpec::Options => (false, Boundary::CheckedRustOptions),
        BoundarySpec::Text => (true, Boundary::CheckedRustStrings),
        BoundarySpec::Scalars => return Err("expected checked options or checked text".into()),
    };
    if manifest.source_artifacts.is_some()
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, export)| export.function != i)
    {
        return Err("expected ordered scalar Option roots".into());
    }
    let program = aeneas_core::lower_option_values(input, &manifest.roots, text)?;
    close_at_boundary(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
        boundary,
    )
}

/// Paired input only. The public Rust trap is not implied by the
/// unguarded Aeneas source equation at i32::MIN % -1.
pub fn compile_guarded_remainder(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != 1
        || manifest.exports[0].function != 0
    {
        return Err("signed remainder requires one checked scalar export".into());
    }
    let files = manifest
        .source_artifacts
        .as_ref()
        .ok_or("signed remainder requires source_artifacts")?;
    let program = aeneas_core::lower_guarded_remainder(input, &manifest.roots, files)?;
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

/// Paired source and direct scalar exports only. Use the LLBC lowering
/// to check the method bodies. Only the functional program is emitted.
pub fn compile_word_methods(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let mut manifest = checked_manifest(manifest)?;
    let files = manifest
        .source_artifacts
        .take()
        .ok_or("word methods require source_artifacts")?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) || !ordered_direct(&manifest) {
        return Err("word methods require ordered scalar exports".into());
    }
    let program = aeneas_core::word_methods::lower(input, &manifest.roots, &files)?;
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

pub fn compile_option_inputs(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let mut manifest = checked_manifest(manifest)?;
    let artifacts = manifest.source_artifacts.take();
    if !matches!(manifest.boundary, BoundarySpec::Options) || !ordered_direct(&manifest) {
        return Err("expected ordered public Option inputs".into());
    }
    let roots = payloads::result_roots(&manifest.roots)?;
    let (source, program, plans) =
        aeneas_core::option_inputs::lower(input, &manifest.roots, artifacts.as_ref())?;
    for root in &roots {
        let original = word_vectors::public_root(&source, root)
            .map_err(|_| "expected a closed public Option input root")?;
        aeneas_core::option_inputs::authenticate(&source, original)?;
    }
    let profile = core_ir::PointerWidth::Bits64;
    let (witness, capabilities, _) = llbc_unit::lower_options(&source, &roots, profile, &[])?;
    if !capabilities.is_empty() {
        return Err("unexpected public Option host".into());
    }
    aeneas_core::option_inputs::check(&plans, witness)?;
    close_program(program, profile, manifest, vec![], None)
}

/// The selected boundary determines whether checked results can escape.
pub fn compile_checked_words(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !ordered_direct(&manifest) {
        return Err("checked word operations require ordered roots".into());
    }
    let program = match manifest.boundary {
        BoundarySpec::Scalars => aeneas_core::checked_words::lower(input, &manifest.roots)?,
        BoundarySpec::Options => aeneas_core::checked_words::lower_returns(input, &manifest.roots)?,
        BoundarySpec::Text => return Err("expected a scalar or Option word boundary".into()),
    };
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

/// Scalar observations of a private fieldless enum conversion.
pub fn compile_enum_results(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    direct_scalars(
        input,
        manifest,
        "enum Result observers",
        aeneas_core::enum_results::lower,
    )
}

/// Fixed-width operations and bounded ordered word computations.
pub fn compile_word_bits(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    direct_scalars(
        input,
        manifest,
        "word bit operations",
        aeneas_core::lower_word_bits,
    )
}

/// Closed fixed-width signed casts, with source and byte proofs checked separately.
pub fn compile_signed_casts(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    direct_scalars(
        input,
        manifest,
        "signed casts",
        aeneas_core::lower_signed_casts,
    )
}

/// Closed generic functions with private record receivers and a signed Copy result.
pub fn compile_generic_module(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    direct_scalars(
        input,
        manifest,
        "generic modules",
        aeneas_core::generic_module::lower,
    )
}

/// Explicit opt-in for a fresh record built from two signed parameters.
pub fn compile_signed_copy_record(
    input: &[u8],
    manifest: &[u8],
) -> Result<CompilationUnit, String> {
    direct_scalars(
        input,
        manifest,
        "signed Copy records",
        aeneas_core::lower_signed_copy_record,
    )
}

fn ordered_direct(manifest: &Manifest) -> bool {
    manifest.source_artifacts.is_none()
        && manifest.exports.len() == manifest.roots.len()
        && manifest
            .exports
            .iter()
            .enumerate()
            .all(|(i, export)| export.function == i)
}

fn direct_scalars(
    input: &[u8],
    manifest: &[u8],
    label: &str,
    lower: impl FnOnce(&[u8], &[String]) -> Result<Program, String>,
) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !ordered_direct(&manifest) || !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Err(format!(
            "{label} require ordered roots with a checked scalar boundary"
        ));
    }
    let program = lower(input, &manifest.roots)?;
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

/// Independent borrowed text and Boolean vector exports share one source
/// binding. Only the validated text program gets the Rust string boundary.
pub fn emit_mixed_text_reads(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    const ORDER: &str = "expected ordered independent text and vector exports";
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Text) {
        return Err(ORDER.into());
    }
    payloads::result_roots(&manifest.roots)?;
    let mut views =
        aeneas_core::mixed_text_reads(input, &manifest.roots, manifest.source_artifacts.as_ref())?;
    let (order, indexed) = word_vectors::split_reads(
        &views.source,
        &mut manifest,
        &views.indices,
        views.reads,
        ORDER,
    )?;
    string_arguments::verify(&views.source, &manifest, &mut views.text)?;
    let profile = core_ir::PointerWidth::Bits64;
    let text = close_at_boundary(
        views.text,
        profile,
        manifest,
        vec![],
        None,
        Boundary::CheckedRustStrings,
    )?;
    let output = backend_js::ClosedModule::new(profile)
        .with_unit(&text)
        .and_then(|m| m.with_vectors(&indexed.0))
        .and_then(|m| m.finish(&order))
        .map_err(|e| e.to_string())?;
    let mut declarations = crate::declarations::emit(&text)?;
    declarations.push_str(&indexed.declarations()?);
    Ok((output.source().to_owned(), declarations))
}

/// Functional text values with the original public string diagnostics.
/// Source correspondence is checked separately by the Lean certificates.
pub fn compile_text_values(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Text) {
        return Err("text values require a plain checked text boundary".into());
    }
    let (program, profile) = if let Some(artifacts) = manifest.source_artifacts.as_ref() {
        let (mut program, source) =
            aeneas_core::bound_text_values(input, &manifest.roots, artifacts)?;
        string_arguments::verify(&source, &manifest, &mut program)?;
        (program, core_ir::PointerWidth::Bits64)
    } else {
        (
            aeneas_core::lower_text_values(input, &manifest.roots)?,
            aeneas_core::source_profile(input, None)?,
        )
    };
    close_at_boundary(
        program,
        profile,
        manifest,
        vec![],
        None,
        Boundary::CheckedRustStrings,
    )
}

/// Fresh records with an internal optional owner. Source and functional
/// byte certificates are checked separately against the same artifacts.
pub fn compile_fresh_records(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != 1
        || manifest.exports[0].function != 0
    {
        return Err("fresh records require one checked scalar export".into());
    }
    let artifacts = manifest
        .source_artifacts
        .as_ref()
        .ok_or("fresh records require source_artifacts")?;
    let program = aeneas_core::lower_fresh_records(input, &manifest.roots, artifacts)?;
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

/// Opt-in fresh vector results with fixed-width scalar or borrowed text inputs.
/// The caller must check the source and exact document certificate separately.
pub fn compile_fresh_aeneas(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if manifest.source_artifacts.is_some() || matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("fresh vectors require a plain checked scalar or text boundary".into());
    }
    if matches!(manifest.boundary, BoundarySpec::Text) {
        let functions = aeneas_core::text_copies(input, &manifest.roots)?
            .into_iter()
            .map(|(arity, copies)| {
                string_arguments::produce_text_vector(vec![core_ir::Type::Str; arity], &copies)
            })
            .collect();
        let profile = aeneas_core::source_profile(input, None)?;
        return close_at_boundary(
            Program {
                functions,
                records: vec![],
                enums: vec![],
            },
            profile,
            manifest,
            vec![],
            None,
            Boundary::CheckedRustStrings,
        );
    }
    let program = aeneas_core::lower_fresh_vectors(input, &manifest.roots)?;
    let profile = aeneas_core::source_profile(input, None)?;
    close_program(program, profile, manifest, vec![], None)
}

/// Check the erased static text and import obligations against the
/// original Charon source before emitting the functional bodies.
pub fn compile_static_text_host(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err("expected ordered scalar roots for the static text host".into());
    }
    let artifacts = manifest
        .source_artifacts
        .as_ref()
        .ok_or("static text requires source_artifacts")?;
    let linked = aeneas_core::lower_static_text(input, &manifest.roots, artifacts, authorized)?;
    Ok((
        close_program(
            linked.program,
            core_ir::PointerWidth::Bits64,
            manifest,
            linked.capabilities,
            None,
        )?,
        linked.targets,
    ))
}

/// One protected lookup can wrap a checked host reply without observing it.
pub fn compile_optional_query(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_value_hosts(input, manifest, authorized, aeneas_core::HostProfile::Query)
}

/// Ordered scalar calls can build fresh vectors. No live collection or
/// borrowed receiver crosses this interface.
pub fn compile_hosted_values(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_value_hosts(
        input,
        manifest,
        authorized,
        aeneas_core::HostProfile::Ordered,
    )
}

fn compile_value_hosts(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
    profile: aeneas_core::HostProfile,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Options)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err("expected ordered optional query roots".into());
    }
    let artifacts = manifest
        .source_artifacts
        .as_ref()
        .ok_or("optional query requires source_artifacts")?;
    let linked =
        aeneas_core::lower_hosted_values(input, &manifest.roots, artifacts, authorized, profile)?;
    Ok((
        close_program(
            linked.program,
            core_ir::PointerWidth::Bits64,
            manifest,
            linked.capabilities,
            None,
        )?,
        linked.targets,
    ))
}

/// Link Aeneas's typed opaque calls using the pinned original source
/// declarations and the caller's generated host table.
pub fn compile_hosted_aeneas(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    if matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("checked Option inputs require LLBC".into());
    }
    let artifacts = manifest
        .source_artifacts
        .as_ref()
        .ok_or("hosted Aeneas requires source_artifacts")?;
    let profile = aeneas_core::source_profile(input, Some(artifacts))?;
    let source: llbc::Source = serde_json::from_str(&artifacts.llbc)
        .map_err(|error| format!("Aeneas host source artifact: {error}"))?;
    let (program, capabilities, targets) =
        aeneas_core::lower_hosted_program(input, &manifest.roots, &source, authorized)?;
    Ok((
        close_program(program, profile, manifest, capabilities, None)?,
        targets,
    ))
}

/// Compile against the caller's authorized, generated host boundary table.
/// Target import identities accompany the validated Core unit as separate data.
/// For the reviewed static-text policy use a target checking returned Str
/// values, e.g. backend_js::lower_unit_with_checked_text_imports.
pub fn compile_hosted_llbc(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, Vec<HostMapping>), String> {
    let (unit, targets) = compile_hosted(input, manifest, authorized, HostedMode::Primitive)?;
    Ok((unit, targets.imports))
}

/// The caller authorizes the checked wire ABI for structural Option results.
/// This opt-in lane also accepts a checked owned-text scope whose selected
/// readonly calls resolve through the same authorized host table.
pub fn compile_hosted_llbc_wire(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(input, manifest, authorized, HostedMode::Wire)
}

/// Opt in to the witnessed live external root subset alongside checked host
/// and wire effects. Every public writable nominal source root needs a witness.
pub fn compile_hosted_llbc_external(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(input, manifest, authorized, HostedMode::External)
}

/// Standalone external roots cannot import capabilities. The unhosted
/// compiler selects this entry before lowering. No binding file opts in.
pub fn compile_standalone_external(
    input: &[u8],
    manifest: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(
        input,
        manifest,
        br#"{"imports":{},"host_signatures":{}}"#,
        HostedMode::Standalone,
    )
}

enum HostedMode {
    Standalone,
    Primitive,
    Wire,
    External,
}

fn compile_hosted(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
    mode: HostedMode,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    let (source, profile) = checked_llbc(input, &manifest)?;
    let resolved = if matches!(mode, HostedMode::Primitive) {
        crate::llbc_host_capabilities::resolve_primitive(&source, authorized)?
    } else {
        crate::llbc_host_capabilities::resolve(&source, authorized)?
    };
    let (program, capabilities, targets) = if matches!(manifest.boundary, BoundarySpec::Options) {
        if !matches!(mode, HostedMode::Primitive) {
            return Err("checked Option inputs require primitive host authority".into());
        }
        llbc_unit::lower_options(&source, &manifest.roots, profile, &resolved)?
    } else if matches!(mode, HostedMode::External | HostedMode::Standalone) {
        if matches!(mode, HostedMode::Standalone)
            && (!resolved.is_empty()
                || source
                    .translated
                    .fun_decls
                    .iter()
                    .flatten()
                    .any(|d| d.item_meta.is_extern))
        {
            return Err("standalone updates require an unhosted source".into());
        }
        let exported = manifest.exports.iter().map(|e| e.function).collect();
        llbc_unit::lower_hosted_external(
            &source,
            &manifest.roots,
            profile,
            &resolved,
            &exported,
            authorized,
            if matches!(mode, HostedMode::Standalone) {
                llbc_unit::ExternalMode::Standalone
            } else {
                llbc_unit::ExternalMode::Hosted
            },
        )?
    } else {
        llbc_unit::lower_hosted(
            &source,
            &manifest.roots,
            profile,
            &resolved,
            matches!(mode, HostedMode::Wire),
        )?
    };
    let unit = close_program(
        program,
        profile,
        manifest,
        capabilities,
        targets.external.clone(),
    )?;
    Ok((unit, targets))
}

/// Only expose the identities and checked borrowed pattern call sites.
/// The original unprojected bytes still govern all live effect checks.
pub fn borrowed_pattern_projection(input: &[u8]) -> Result<Vec<u8>, String> {
    let source: llbc::Source = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    let document: serde_json::Value = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected Charon format".into());
    }
    let selected = document["translated"]["ordered_decls"]
        .as_array()
        .ok_or("missing ordered declarations")?
        .iter()
        .filter_map(|item| item["Fun"]["NonRec"].as_u64())
        .map(|id| usize::try_from(id).map_err(|_| "invalid borrowed pattern source index"))
        .collect::<Result<Vec<_>, _>>()?;
    let plan = crate::scalar_core::owned_text::prefix::aeneas::project(&source, &selected)?;
    serde_json::to_vec(&plan).map_err(|e| e.to_string())
}

/// The functional unit supplies the enum alternatives, arguments and update
/// operations. The original unhosted program must agree at every call and
/// independently witness receiver loans, effect order and unwind edges.
pub fn compile_collection_actions(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let mut manifest = checked_manifest(spec)?;
    let artifacts = manifest
        .source_artifacts
        .take()
        .ok_or("missing collection source pair")?;
    if !ordered_direct(&manifest) || !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Err("expected ordered public functional collection operations".into());
    }
    let (source, actions) =
        aeneas_core::functional_source::<llbc_unit::Actions>(input, &artifacts)?;
    let exports: Vec<_> = manifest.exports.iter().map(|e| e.name.clone()).collect();
    actions.check_roots(&artifacts.module_name, &manifest.roots, &exports)?;
    manifest.roots = exports;
    let profile = source.translated.pointer_width()?;
    let empty = br#"{"imports":{},"host_signatures":{}}"#;
    let resolved = crate::llbc_host_capabilities::resolve(&source, empty)?;
    if !resolved.is_empty()
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_extern)
    {
        return Err("collection actions require an unhosted source".into());
    }
    let (program, capabilities, targets) = llbc_unit::lower_hosted_external(
        &source,
        &manifest.roots,
        profile,
        &resolved,
        &(0..manifest.roots.len()).collect(),
        empty,
        llbc_unit::ExternalMode::Actions(Box::new(actions)),
    )?;
    let unit = close_program(
        program,
        profile,
        manifest,
        capabilities,
        targets.external.clone(),
    )?;
    Ok((unit, targets))
}

/// The returned product is a pure state witness. Only an independently
/// checked mutable Rust borrow can promote it to an external write.
pub fn compile_record_updates(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    record_updates(input, spec, false)
}

/// Expose only the named terminal projections checked against both sources.
pub fn compile_owned_projections(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Text)
        || manifest.exports.len() != manifest.roots.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || manifest.roots[i].rsplit_once('.').map(|(_, name)| name) != Some(e.name.as_str())
        })
    {
        return Err("expected each named projection at its original text boundary".into());
    }
    let updates = aeneas_core::record_updates::projections::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    close_updates(updates, manifest, true)
}

/// Public writes require the functional state transition and a checked
/// source-level loan, dispatch and cleanup schedule for the same receiver.
pub fn compile_scalar_dispatch(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err("expected one scalar dispatch export".into());
    };
    let names = payloads::result_roots(&manifest.roots)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || export.function != 0
        || export.name != names[0]
    {
        return Err("expected the original scalar dispatch export".into());
    }
    let updates = aeneas_core::record_updates::dispatch::lower(
        input,
        root,
        manifest.source_artifacts.as_ref(),
    )?;
    close_updates(updates, manifest, false)
}

/// An owned functional writeback needs the original live Rust borrow schedule.
pub fn compile_boolean_map(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err("expected one Boolean traversal export".into());
    };
    let names = payloads::result_roots(&manifest.roots)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || export.function != 0
        || export.name != names[0]
    {
        return Err("expected the original Boolean traversal export".into());
    }
    let updates = aeneas_core::record_updates::boolean_map::lower(
        input,
        root,
        manifest.source_artifacts.as_ref(),
    )?;
    close_updates(updates, manifest, false)
}

/// An indexed edit needs the actual Rust call graph as well as the
/// first-order equations checked against the linked functional source.
pub fn compile_indexed_updates(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let names = payloads::result_roots(&manifest.roots)?;
    if !matches!(manifest.boundary, BoundarySpec::Text)
        || !(1..=3).contains(&names.len())
        || manifest.exports.len() != names.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i || e.name != names[i])
    {
        return Err("expected original named indexed update exports".into());
    }
    let updates = aeneas_core::record_updates::indexed::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    close_updates(updates, manifest, true)
}

/// A readonly borrow yielding a fresh snapshot. Its live reads require
/// the original source witness as well as the functional copy equations.
pub fn compile_live_copy(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err("expected one live copy export".into());
    };
    let names = payloads::result_roots(&manifest.roots)?;
    if !matches!(manifest.boundary, BoundarySpec::Text)
        || export.function != 0
        || export.name != names[0]
    {
        return Err("expected the original named live copy at the text boundary".into());
    }
    let updates = aeneas_core::record_updates::live_copy::lower(
        input,
        root,
        manifest.source_artifacts.as_ref(),
    )?;
    close_updates(updates, manifest, true)
}

pub fn compile_pair_updates(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    record_updates(input, spec, true)
}

fn record_updates(
    input: &[u8],
    spec: &[u8],
    paired: bool,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let text = matches!(manifest.boundary, BoundarySpec::Text);
    if matches!(manifest.boundary, BoundarySpec::Options)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err("expected one scalar-boundary export per mutable product root".into());
    }
    let updates = aeneas_core::record_updates::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
        text,
        paired,
    )?;
    close_updates(updates, manifest, text)
}

fn close_updates(
    (program, capabilities, abi): aeneas_core::record_updates::CheckedUpdates,
    manifest: Manifest,
    text: bool,
) -> Result<(CompilationUnit, HostTargets), String> {
    let unit = close_at_boundary(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        capabilities,
        Some(abi.clone()),
        if text {
            Boundary::CheckedRustStrings
        } else {
            Boundary::CheckedRustScalars
        },
    )?;
    Ok((
        unit,
        HostTargets {
            external: Some(abi),
            ..HostTargets::default()
        },
    ))
}

fn checked_manifest(bytes: &[u8]) -> Result<Manifest, String> {
    let manifest: Manifest =
        serde_json::from_slice(bytes).map_err(|e| format!("unit manifest: {e}"))?;
    let mut names = BTreeSet::new();
    if manifest
        .roots
        .iter()
        .any(|r| r.is_empty() || !names.insert(r))
    {
        return Err("duplicate/empty selected root".into());
    }
    Ok(manifest)
}

// Partitions rebuild each section's record table and public layout.
// A view indexed in the outer table cannot be silently dropped or reused.
fn partition_manifest(bytes: &[u8]) -> Result<Manifest, String> {
    let manifest = checked_manifest(bytes)?;
    if !manifest.payload_views.is_empty() {
        return Err("partitioned Aeneas units cannot carry scalar payload views".into());
    }
    Ok(manifest)
}

#[test]
fn partitioned_units_refuse_outer_payload_views() {
    let selection =
        br#"{"roots":["Fixture.first","Fixture.second"],"boundary":"checked_rust_scalars",
        "exports":[{"name":"first","function":0},{"name":"second","function":1}],
        "payload_views":[{"record":0,"variants":[["First",["value"]],["Second",[]]]}]}"#;
    assert_eq!(checked_manifest(selection).unwrap().payload_views.len(), 1);
    for emit in [
        payloads::emit_mixed_products,
        record_options::emit_aeneas,
        word_vectors::emit_group,
    ] {
        assert_eq!(
            emit(b"[]", selection).unwrap_err(),
            "partitioned Aeneas units cannot carry scalar payload views"
        );
    }
}

/// Raw LLBC for one compilation job. Profile probes borrow the same
/// immutable source. The bytes and decoded declarations cannot diverge.
/// Decode lazily so a declined route keeps its existing error precedence.
pub struct LlbcInput<'a> {
    bytes: &'a [u8],
    source: std::cell::OnceCell<Result<llbc::Source, String>>,
}

impl<'a> LlbcInput<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            source: Default::default(),
        }
    }

    pub fn source(&self) -> Result<&llbc::Source, String> {
        self.source
            .get_or_init(|| decode_llbc(self.bytes))
            .as_ref()
            .map_err(String::clone)
    }

    pub fn emit_mixed(&self, spec: &[u8]) -> Result<Option<(String, String)>, String> {
        mixed::compile_input(self, spec)
    }

    pub fn collection_edits(
        &self,
        spec: &[u8],
    ) -> Result<Option<core_ir::collection_edits::Checked>, String> {
        collection_edits::compile(self, spec)
    }

    pub fn word_vectors(&self, spec: &[u8]) -> Result<Option<word_vectors::Unit>, String> {
        word_vectors::compile_input(self, spec)
    }

    pub fn string_results(
        &self,
        spec: &[u8],
    ) -> Result<Option<string_arguments::results::Results>, String> {
        string_arguments::results::compile_input(self, spec)
    }

    pub fn string_arguments(&self, spec: &[u8]) -> Result<Option<CompilationUnit>, String> {
        string_arguments::compile_input(self, spec)
    }

    pub fn returned_text(&self, spec: &[u8]) -> Result<Option<CompilationUnit>, String> {
        returned_text::compile_input(self, spec)
    }

    fn checked(
        &self,
        manifest: &Manifest,
    ) -> Result<(&llbc::Source, core_ir::PointerWidth), String> {
        llbc_boundary(manifest)?;
        let source = self.source()?;
        Ok((source, llbc_profile(source)?))
    }

    fn into_checked(
        self,
        manifest: &Manifest,
    ) -> Result<(llbc::Source, core_ir::PointerWidth), String> {
        llbc_boundary(manifest)?;
        let source = self
            .source
            .into_inner()
            .unwrap_or_else(|| decode_llbc(self.bytes))?;
        let profile = llbc_profile(&source)?;
        Ok((source, profile))
    }
}

#[test]
fn collection_probes_share_only_the_immutable_decode() {
    use core_ir::PointerWidth::{Bits32, Bits64};
    use serde_json::{Value, json};

    let spec = br#"{"roots":["root"],"exports":[{"name":"root","function":0}],
        "boundary":"checked_rust_scalars"}"#;
    let manifest = checked_manifest(spec).unwrap();
    let mut doc: Value =
        serde_json::from_slice(include_bytes!("../tests/fixtures/switches/bool.llbc")).unwrap();
    for (size, expected) in [(4, Bits32), (8, Bits64)] {
        doc["translated"]["target_information"] =
            json!([{"key":"test","value":{"target_pointer_size":size}}]);
        let bytes = serde_json::to_vec(&doc).unwrap();
        let job = LlbcInput::new(&bytes);
        let (source, profile) = job.checked(&manifest).unwrap();
        assert_eq!(profile, expected);
        assert!(std::ptr::eq(job.source().unwrap(), source));
        // A successful scalar probe cannot authorize a different boundary.
        let mut text = checked_manifest(spec).unwrap();
        text.boundary = BoundarySpec::Text;
        assert!(
            matches!(job.checked(&text), Err(e) if e == "borrowed text boundary requires Aeneas")
        );
        assert!(std::ptr::eq(job.checked(&manifest).unwrap().0, source));

        // Final lowering owns the original allocation, without a clone or reparse.
        let version = source.charon_version.as_ptr();
        let (owned, width) = job.into_checked(&manifest).unwrap();
        assert_eq!(width, expected);
        assert_eq!(owned.charon_version.as_ptr(), version);
    }

    // A structural decode is not evidence that Charon finished successfully.
    doc["has_errors"] = json!(true);
    let bytes = serde_json::to_vec(&doc).unwrap();
    let rejected = LlbcInput::new(&bytes);
    rejected.source().unwrap();
    assert!(matches!(rejected.compile_standalone(spec), Err(e) if e == "unexpected Charon format"));

    // Preserve manifest-before-source diagnostics and the one-root fast path.
    let bad = LlbcInput::new(b"not JSON");
    assert!(bad.emit_mixed(spec).unwrap().is_none());
    assert!(matches!(bad.word_vectors(b"{}"), Err(e) if e.starts_with("unit manifest:")));
    assert!(bad.source.get().is_none());
    let Err(first) = bad.string_arguments(spec) else {
        panic!("invalid LLBC accepted");
    };
    assert!(first.starts_with("LLBC JSON:"));
    assert!(matches!(bad.string_results(spec), Err(e) if e == first));
    assert!(matches!(bad.returned_text(spec), Err(e) if e == first));
    assert!(matches!(bad.compile_standalone(spec), Err(e) if e == first));
}

fn decode_llbc(input: &[u8]) -> Result<llbc::Source, String> {
    serde_json::from_slice(input).map_err(|e| format!("LLBC JSON: {e}"))
}

fn llbc_boundary(manifest: &Manifest) -> Result<(), String> {
    if matches!(manifest.boundary, BoundarySpec::Text) {
        return Err("borrowed text boundary requires Aeneas".into());
    }
    if manifest.source_artifacts.is_some() {
        return Err("LLBC does not accept Aeneas source_artifacts".into());
    }
    Ok(())
}

fn llbc_profile(source: &llbc::Source) -> Result<core_ir::PointerWidth, String> {
    if source.has_errors
        || source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected Charon format".into());
    }
    source.translated.pointer_width()
}

fn checked_llbc(
    input: &[u8],
    manifest: &Manifest,
) -> Result<(llbc::Source, core_ir::PointerWidth), String> {
    LlbcInput::new(input).into_checked(manifest)
}

fn close_program(
    program: Program,
    profile: core_ir::PointerWidth,
    manifest: Manifest,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
) -> Result<CompilationUnit, String> {
    let boundary = match manifest.boundary {
        BoundarySpec::Scalars => Boundary::CheckedRustScalars,
        BoundarySpec::Text => Boundary::CheckedRustText,
        BoundarySpec::Options => Boundary::CheckedRustOptions,
    };
    close_at_boundary(program, profile, manifest, capabilities, external, boundary)
}

fn close_at_boundary(
    program: Program,
    profile: core_ir::PointerWidth,
    manifest: Manifest,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
    boundary: Boundary,
) -> Result<CompilationUnit, String> {
    if manifest
        .exports
        .iter()
        .any(|e| e.function >= manifest.roots.len())
    {
        return Err("export must refer to a selected root".into());
    }
    let exports = manifest
        .exports
        .into_iter()
        .map(|e| Export {
            name: e.name,
            function: FunctionId(e.function),
        })
        .collect();
    let views = payload_views(&program, manifest.payload_views)?;
    let unit = validate_program(program, profile, boundary, exports, capabilities, external)?;
    if views.is_empty() {
        Ok(unit)
    } else {
        unit.with_payload_views(views)
    }
}

fn validate_program(
    program: Program,
    profile: core_ir::PointerWidth,
    boundary: Boundary,
    exports: Vec<Export>,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
) -> Result<CompilationUnit, String> {
    if let Some(external) = external {
        CompilationUnit::validate_with_external_hosts(
            program.functions,
            exports,
            profile,
            program.records,
            program.enums,
            capabilities,
            external,
        )
    } else {
        CompilationUnit::validate_with_hosts(
            program.functions,
            exports,
            boundary,
            profile,
            program.records,
            program.enums,
            capabilities,
        )
    }
    .map_err(|e| e.to_string())
}
