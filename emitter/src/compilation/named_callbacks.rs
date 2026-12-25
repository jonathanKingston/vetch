//! The source manifest selects public roots, never callback targets. Only the
//! independent checked table grants registration authority. No direct caller
//! can provide its own route graph, state layout or trusted host mapping.
pub mod functional;
use super::{checked_llbc, checked_manifest};
use crate::sha256_hex;
use crate::{
    llbc as l, llbc_callback_targets, llbc_host_capabilities,
    scalar_core::vectors::external_remove::fixed::named,
};
use backend_js::named_callbacks::{Application, lower};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

// Exact independent projection of the authority in tools/test_host_callbacks.py.
// No readable/compact flag, selection or caller-supplied URI is authority.
const POLICY: &str = "a26c5d132dad2c6bf89fde675542fb299706dfb463af613f040a61e33330cc9c";

pub struct Unit {
    app: Application,
    profile: core_ir::PointerWidth,
    exports: Vec<(String, bool)>,
}

fn public(source: &l::Source) -> Result<BTreeMap<&str, usize>> {
    let t = &source.translated;
    let mut names = BTreeMap::new();
    for (i, d) in t.fun_decls.iter().enumerate() {
        let Some(d) = d else { continue };
        if d.def_id != i {
            return Err("inconsistent callback function identity".into());
        }
        let meta = &d.item_meta;
        if !meta.is_local || meta.is_extern || d.src != "Normal" || !meta.attr_info.public {
            continue;
        }
        let [
            l::PathPart::Ident { ident: (owner, x) },
            l::PathPart::Ident { ident: (name, y) },
        ] = meta.name.as_slice()
        else {
            return Err("expected crate-level public callback root".into());
        };
        if x != 0 || y != 0 || owner != &t.crate_name || names.insert(name.as_str(), i).is_some() {
            return Err("ambiguous callback root".into());
        }
    }
    if t.type_decls
        .iter()
        .enumerate()
        .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_impls.as_ref().is_none_or(|ts| {
            ts.iter()
                .enumerate()
                .any(|(i, d)| !d.is_null() && d["def_id"] != i)
        })
    {
        return Err("inconsistent callback type identity".into());
    }
    Ok(names)
}

pub fn compile(input: &[u8], manifest: &[u8], policy: &[u8]) -> Result<Unit> {
    if sha256_hex(policy) != POLICY {
        return Err("unapproved named callback authority".into());
    }
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, super::BoundarySpec::Scalars) {
        return Err("named callbacks require the checked scalar boundary".into());
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    validate(&source, profile, manifest, policy).map(|(unit, _, _)| unit)
}

fn validate(
    source: &l::Source,
    profile: core_ir::PointerWidth,
    manifest: super::Manifest,
    policy: &[u8],
) -> Result<(Unit, l::callback_routes::Callbacks, usize)> {
    let public = public(source)?;
    let roots = manifest
        .roots
        .iter()
        .map(|s| {
            public
                .get(s.as_str())
                .copied()
                .ok_or_else(|| "unknown named callback root".to_string())
        })
        .collect::<Result<Vec<_>>>()?;
    if public.len() != 2 || roots.len() != 2 || manifest.exports.len() != 2 {
        return Err(
            "named callbacks require the complete constructor and handle projection".into(),
        );
    }
    let callbacks = llbc_callback_targets::resolve(source, policy)?;
    let hosts = llbc_host_capabilities::resolve(source, policy)?
        .into_iter()
        .map(|h| {
            if h.readonly_regions != 0 || h.parameters.len() != 1 {
                return Err("unexpected callback host parameter".into());
            }
            Ok((h.declaration, (h.target_module, h.target_export)))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut used = BTreeSet::new();
    let mut names = BTreeSet::new();
    let mut exports = vec![];
    for e in manifest.exports {
        if !backend_js::is_binding_name(&e.name)
            || e.name == "then"
            || !names.insert(e.name.clone())
            || !used.insert(e.function)
        {
            return Err("invalid or repeated named callback export".into());
        }
        let id = *roots.get(e.function).ok_or("missing callback root")?;
        exports.push((e.name, id == callbacks.state_export));
    }
    let accessor = *roots
        .iter()
        .find(|&&id| id != callbacks.state_export)
        .ok_or("missing handle projection")?;
    let app = named::check(source, &callbacks, accessor, &hosts)?;
    Ok((
        Unit {
            app,
            profile,
            exports,
        },
        callbacks,
        accessor,
    ))
}
impl Unit {
    pub fn emit(&self) -> Result<(String, String)> {
        let module = lower(&self.app, self.profile, &self.exports).map_err(|e| e.to_string())?;
        let layout = &self.app.layout;
        let property = |name: &str| serde_json::to_string(name).map_err(|e| e.to_string());
        let handle = format!("{{ {}: number }}", property(&layout.handle_field)?);
        let mut fields = vec![];
        for (field, _) in &layout.words {
            fields.push(format!("{}: number", property(field)?));
        }
        fields.push(format!("{}: Array<{handle}>", property(&layout.handles)?));
        let mut declarations = String::new();
        for (name, constructor) in &self.exports {
            let signature = if *constructor {
                format!("(): {{ {} }}", fields.join("; "))
            } else {
                format!("(p0: {handle}): number")
            };
            declarations.push_str(&format!("export function {name}{signature};\n"));
        }
        Ok((module.source().to_owned(), declarations))
    }
}
