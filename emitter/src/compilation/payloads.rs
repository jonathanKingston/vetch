//! Host-free LLBC value subset. The standalone package may select live
//! values before lowering. No fallback after a failed admission.
mod admission;
mod boundary;
mod conversion;
mod flow;
mod live;
pub use live::{
    LiveUnit, compile_live, compile_live_aeneas, compile_live_products, compile_nested_reads,
    compile_tagged_maps, compile_tagged_pairs, compile_tagged_reads, emit_group,
    emit_mixed_products, emit_result_group, select_payload_group, select_result_group,
};
pub mod nested_outputs;
pub mod option_results;
mod question;
pub mod result_inputs;
mod results;
pub mod scalar_results;
mod schema;
pub mod tagged_results;
pub mod word_outputs;

use super::{checked_llbc, checked_manifest};
use crate::{llbc as l, scalar_core};
use backend_js::payloads::Sum;
use core_ir::{self as c, Operation as Op, Type, ValueId as Id};
use results::Work;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

pub(super) fn result_roots(roots: &[String]) -> Result<Vec<String>> {
    const INVALID: &str = "expected a single top-level extraction namespace";
    let mut namespace = None;
    let mut names = Vec::with_capacity(roots.len());
    for root in roots {
        let (owner, name) = root.split_once('.').ok_or(INVALID)?;
        if owner.is_empty()
            || name.is_empty()
            || name.contains('.')
            || namespace.is_some_and(|prior| prior != owner)
        {
            return Err(INVALID.into());
        }
        namespace = Some(owner);
        names.push(name.to_owned());
    }
    Ok(names)
}

const WORD: Type = Type::UInt(c::UInt::U32);

/// The unit and its public layout are deliberately inseparable. Its private
/// records are not the public Rust enum ABI.
pub struct Unit {
    core: c::CompilationUnit,
    sums: BTreeMap<c::RecordId, Sum>,
}

struct Context<'s> {
    products: bool,
    numeric_results: bool,
    text_receiver: Option<result_inputs::text_receiver::Checked>,
    source: &'s l::Source,
    records: Vec<c::RecordLayout>,
    sums: BTreeMap<c::RecordId, Sum>,
    nominal: BTreeMap<usize, c::RecordId>,
    tuples: Vec<c::RecordId>,
    queue: Vec<Work>,
    conversions: BTreeSet<usize>,
    enums: scalar_core::fieldless_enums::Enums,
    result: Option<&'s l::TypeDeclaration>,
}

fn empty_params() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
fn args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn local_name<'a>(source: &l::Source, meta: &'a l::ItemMeta) -> Result<&'a str> {
    if !meta.is_local
        || meta.is_extern
        || meta.opacity != "Transparent"
        || meta.lang_item.is_some()
        || !meta.diagnostic_item.is_null()
        || meta.name.len() < 2
        || meta.name.first().and_then(l::PathPart::ident) != Some(&source.translated.crate_name)
        || !meta
            .name
            .iter()
            .all(|p| matches!(p,l::PathPart::Ident{ident:(_,d)} if *d==0))
    {
        return Err("payload requires transparent local nominal identity".into());
    }
    meta.name
        .last()
        .and_then(l::PathPart::ident)
        .ok_or_else(|| "missing payload name".into())
}

/// Plain (flagless) LLBC selection hint: an unhosted module whose selected
/// roots use local payload enums, tuples or `Result` takes the checked live
/// payload route, which keeps the existing emitter's repeated observations.
/// Decided before lowering; a module that misses the hint keeps its ordinary
/// admission and refusal, and a live refusal is never retried elsewhere.
pub fn selects_plain_live(input: &[u8], manifest: &[u8]) -> Result<bool> {
    let source: l::Source =
        serde_json::from_slice(input).map_err(|err| format!("LLBC JSON: {err}"))?;
    let hosted = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern);
    Ok(!hosted && uses_value_layout(&source, manifest)?)
}

/// Dispatch hint only. The same source and selection must subsequently
/// pass the complete payload admission, including callee and layout checks.
/// An unrelated type declaration or unselected body cannot select this path.
pub fn uses_value_layout(source: &l::Source, manifest: &[u8]) -> Result<bool> {
    uses_layout(source, manifest, false)
}

/// The compiler sends private scalar Result extraction and closure argument
/// tuples to Core. A layout hint alone cannot authorize either operation.
pub fn uses_compiler_layout(source: &l::Source, manifest: &[u8]) -> Result<bool> {
    uses_layout(source, manifest, true)
}

fn uses_layout(source: &l::Source, manifest: &[u8], scalar_extraction: bool) -> Result<bool> {
    let manifest = checked_manifest(manifest)?;
    let t = &source.translated;
    for d in t.fun_decls.iter().flatten() {
        if !d.item_meta.is_local
            || d.src != "Normal"
            || !d.item_meta.attr_info.public
            || d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_none_or(|name| !manifest.roots.iter().any(|root| root == name))
        {
            continue;
        }
        let Ok(locals) =
            serde_json::from_value::<l::Locals>(d.body["Structured"]["locals"].clone())
        else {
            // A non-structured body still faces the ordinary LLBC validator.
            continue;
        };
        for local in locals.locals {
            let l::Type::Adt(a) = local.ty.get() else {
                continue;
            };
            let Some(decl) = t.type_decls.get(a.id).and_then(Option::as_ref) else {
                continue;
            };
            if (a.builtin.as_deref() == Some("Tuple")
                && a.generics.get("types").is_some_and(|args| !args.is_empty())
                && !(scalar_extraction
                    && crate::llbc_specialization::closure_argument(t, d, local.index)))
                || (conversion::path(&decl.item_meta, &["core", "result", "Result"])
                    && !(scalar_extraction
                        && scalar_core::sum_methods::private_result(
                            t,
                            &d.body,
                            &local,
                            locals.arg_count,
                            decl,
                        )))
                || (decl.item_meta.is_local
                    && !(scalar_extraction
                        && crate::llbc_specialization::local_loans::enum_argument(
                            t,
                            d,
                            local.index,
                        ))
                    && decl.kind["Enum"].as_array().is_some_and(|arms| {
                        arms.iter().any(|arm| {
                            arm["fields"]
                                .as_array()
                                .is_some_and(|fields| !fields.is_empty())
                        })
                    }))
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub fn compile(input: &[u8], manifest: &[u8]) -> Result<Unit> {
    compile_using(input, manifest, None)
}

fn prepare<'a>(
    source: &'a l::Source,
    manifest: &super::Manifest,
    products: bool,
) -> Result<Context<'a>> {
    let t = &source.translated;
    if t.fun_decls
        .iter()
        .enumerate()
        .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.type_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.global_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_impls.as_ref().is_none_or(|ds| {
            ds.iter()
                .enumerate()
                .any(|(i, d)| !d.is_null() && d["def_id"] != i)
        })
    {
        return Err("noncanonical payload declaration identity".into());
    }
    // This subset cannot discard user cleanup. Refuse any local trait
    // implementation until its precise role has been discharged.
    let mut conversions = BTreeSet::new();
    for entry in t
        .trait_impls
        .as_ref()
        .unwrap()
        .iter()
        .filter(|d| !d.is_null())
    {
        let tr = entry["impl_trait"]["id"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|i| t.trait_decls.get(i))
            .and_then(Option::as_ref)
            .ok_or("unknown payload trait")?;
        if tr.item_meta.lang_item.as_deref() == Some("Drop")
            || conversion::path(&tr.item_meta, &["core", "ops", "drop", "Drop"])
        {
            return Err("payload refuses explicit drop".into());
        }
        if entry["item_meta"]["is_local"] != false {
            conversions.insert(conversion::local(source, entry)?);
        }
    }
    for d in t.trait_decls.iter().flatten() {
        if !["src", "is_auto", "is_unsafe"]
            .iter()
            .all(|key| d.details.contains_key(*key))
        {
            return Err("malformed payload trait metadata".into());
        }
    }
    let mut ctx = Context {
        products,
        numeric_results: false,
        text_receiver: None,
        conversions,
        enums: scalar_core::fieldless_enums::Enums::identify(source),
        result: l::result_schema::identify(source)?,
        source,
        records: vec![],
        sums: BTreeMap::new(),
        nominal: BTreeMap::new(),
        tuples: vec![],
        queue: vec![],
    };
    for root in &manifest.roots {
        let mut found = t.fun_decls.iter().flatten().filter(|d| {
            d.src == "Normal"
                && d.item_meta.is_local
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root.as_str())
        });
        let d = found.next().ok_or("missing payload root")?;
        if found.next().is_some()
            || !d.item_meta.attr_info.public
            // Visibility of ancestors is not reconstructed for nested items.
            || d.item_meta.name.len() != 2
            || local_name(source, &d.item_meta)? != root
            || (!products && !d.generics.values().all(Vec::is_empty))
        {
            return Err("expected a unique public monomorphic payload root".into());
        }
        if products && !d.generics.values().all(Vec::is_empty) {
            // signature authenticates the single anonymous late binder,
            // its free region and the input/output types. Only a readonly
            // record with a scalar result can use this entry.
            let (params, result) = ctx.signature(d)?;
            let body = &d.body["Structured"];
            let actual = &body["locals"]["locals"][1]["ty"]["Untagged"]["Ref"];
            if !matches!(params.as_slice(), [Ty::Shared(Type::Record(_)), scalars @ ..]
                if scalars.iter().all(|t|matches!(t, Ty::Owned(WORD | Type::Bool | Type::I32 | Type::F64))))
                || !matches!(result, Ty::Owned(WORD | Type::Bool | Type::I32 | Type::F64))
                || body["bound_body_regions"] != 2
                || actual[0] != json!({"Body":1})
                || actual[1] != d.signature["inputs"][0]["Untagged"]["Ref"][1]
                || actual[2] != "Shared"
            {
                return Err("live product requires one scoped readonly receiver".into());
            }
        }
        ctx.register(d.def_id)?;
    }
    Ok(ctx)
}

fn compile_using(input: &[u8], manifest: &[u8], views: Option<&mut live::Plan>) -> Result<Unit> {
    let manifest = checked_manifest(manifest)?;
    if matches!(manifest.boundary, super::BoundarySpec::Options) {
        return Err("payloads and primitive Option boundaries are separate".into());
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    let products = views.as_ref().is_some_and(|v| v.products);
    let mut ctx = prepare(&source, &manifest, products)?;
    let mut functions = vec![];
    while let Some(&work) = ctx.queue.get(functions.len()) {
        let function = match work {
            Work::Source(id) => {
                let decl = ctx.function(id)?;
                let f = flow::lower(&mut ctx, decl, None)
                    .map_err(|e| format!("payload function {id}: {e}"))?;
                if manifest
                    .exports
                    .iter()
                    .any(|e| e.function == functions.len())
                    && let Type::Result(layout) = f.result
                {
                    ctx.packed(layout)?;
                }
                f
            }
            Work::Pack(layout, id) => results::pack(layout, id)?,
        };
        functions.push(function);
    }
    let mut exports = vec![];
    for e in manifest.exports {
        if e.function >= manifest.roots.len() {
            return Err("export must refer to a selected root".into());
        }
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        exports.push(c::Export {
            name: e.name,
            function: results::export(&mut functions, &mut ctx, e.function)?,
        });
    }
    if products
        && (!ctx.tuples.is_empty()
            || !ctx.sums.is_empty()
            || ctx.nominal.len() != ctx.records.len())
    {
        return Err("live products require named record layouts without sums or tuples".into());
    }
    let capabilities = match views {
        Some(plan) => plan.extend(&mut ctx, &mut functions, &exports)?,
        None => vec![],
    };
    admission::acyclic(&functions)?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        profile,
        ctx.records,
        ctx.enums.layouts,
        capabilities,
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit {
        core,
        sums: ctx.sums,
    };
    unit.check_boundary(products)?;
    Ok(unit)
}

impl<'s> Context<'s> {
    fn function(&self, id: usize) -> Result<&'s l::Declaration> {
        self.source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or_else(|| "unknown payload callee".into())
    }

    fn register(&mut self, id: usize) -> Result<c::FunctionId> {
        if let Some(i) = self.queue.iter().position(|d| *d == Work::Source(id)) {
            return Ok(c::FunctionId(i));
        }
        if self.queue.len() >= 128 {
            return Err("payload function budget".into());
        }
        self.queue.push(Work::Source(id));
        Ok(c::FunctionId(self.queue.len() - 1))
    }

    fn signature(&mut self, d: &l::Declaration) -> Result<(Vec<Ty>, Ty)> {
        if !self.conversions.contains(&d.def_id) {
            local_name(self.source, &d.item_meta)?;
        }
        let sig: l::Signature =
            serde_json::from_value(d.signature.clone()).map_err(|e| e.to_string())?;
        let mut params = empty_params();
        let mut types = vec![];
        for input in &sig.inputs {
            if let l::Type::Ref(region, _, l::Mutability::Shared) = input.get() {
                if *region != json!({"Var":{"Free":0}}) || params["regions"] != json!([]) {
                    return Err("invalid payload parameter region".into());
                }
                params["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
            }
            let ty = self.ty(input.get())?;
            if !matches!(ty, Ty::Owned(_) | Ty::Shared(_)) {
                return Err("residual cannot escape into ordinary parameters".into());
            }
            types.push(ty);
        }
        let result = self.ty(sig.output.get())?;
        if sig.is_variadic
            || sig.is_unsafe != false
            || sig.abi != "Rust"
            || (d.src != "Normal" && !self.conversions.contains(&d.def_id))
            || serde_json::to_value(&d.generics).ok() != Some(params)
            || !matches!(result, Ty::Owned(_))
        {
            return Err("payload requires safe monomorphic Rust value calls".into());
        }
        Ok((types, result))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Owned(Type),
    Shared(Type),
    Flow(c::ResultType),
    Residual(Type),
    PanicTemporary,
}
impl Ty {
    fn core(self) -> Type {
        match self {
            Self::Owned(t) | Self::Shared(t) => t,
            Self::PanicTemporary => Type::Unit,
            Self::Flow(layout) => Type::Result(layout),
            Self::Residual(t) => t,
        }
    }
    fn owned(self) -> Result<Type> {
        if let Self::Owned(t) = self {
            Ok(t)
        } else {
            Err("expected owned payload value".into())
        }
    }
}
