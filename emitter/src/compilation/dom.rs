//! Closed, scalar-state DOM applications. Select by the nominal state
//! signature, then check every reachable definition against its LLBC types.
//! Hosts come from the independent browser policy. Callback targets never
//! come from the manifest, module names or JavaScript strings.
mod body;
mod types;
use super::{BoundarySpec, checked_llbc, partition_manifest};
use crate::{
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    llbc_unit, scalar_core,
};
use backend_js::dom::{self as js, Scalar};
use l::Id;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use types::Ty;

type Result<T> = std::result::Result<T, String>;

// These are digests of the two reviewed Lean-generated host *policies*.
// Explicit callers supply the policy independently. The reviewed package
// can also authenticate an exact snapshot against these same pins. Neither
// a filename nor requested output flags can authorize a host.
const CHECKED_HOST_TABLES: &[&str] = &[
    "0b11bf025daa850cbf928ebf8d43b38c524baf68173f7abefed1f49fa9c620c3",
    "0068455410d3af0535e24b2e5618790a47a1d7effaf24c342396db63c88db6cb",
];

pub fn checked_policy(bytes: &[u8]) -> bool {
    CHECKED_HOST_TABLES.contains(&crate::sha256_hex(bytes).as_str())
}

struct Context<'s> {
    source: &'s l::Source,
    records: scalar_core::RecordContext<'s>,
    hosts: Vec<ResolvedCapability>,
    state: Id,
    app: js::Application,
    pending: BTreeSet<Id>,
}

impl<'s> Context<'s> {
    fn decl(&self, id: Id) -> Result<&'s l::Declaration> {
        self.source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| d.def_id == id)
            .ok_or_else(|| "missing DOM declaration".into())
    }
    fn host(&mut self, id: Id) -> Result<&ResolvedCapability> {
        let h = self
            .hosts
            .iter()
            .find(|h| h.declaration == id)
            .ok_or("unresolved DOM capability")?;
        self.app
            .imports
            .insert(id, (h.target_module.clone(), h.target_export.clone()));
        Ok(h)
    }
}

/// Return None only for a different application layout. Once selected, every
/// failure is final, including a failure to witness a callback or destructor.
pub fn emit_if_scalar_state(
    input: &[u8],
    manifest: &[u8],
    policy: &[u8],
) -> Result<Option<(String, String)>> {
    let plan = partition_manifest(manifest)?;
    if plan.roots.len() != 2
        || !["mount", "unmount"]
            .iter()
            .all(|n| plan.roots.iter().any(|r| r == n))
    {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &plan)?;
    let table = &source.translated;
    let root = |name: &str| -> Result<&l::Declaration> {
        let mut matching = table.fun_decls.iter().flatten().filter(|d| {
            let m = &d.item_meta;
            m.is_local
                && !m.is_extern
                && m.attr_info.public
                && d.src == "Normal"
                && matches!(m.name.as_slice(), [
                    l::PathPart::Ident { ident: (owner, x) },
                    l::PathPart::Ident { ident: (n, y) }
                ] if owner == &table.crate_name && x == 0 && n == name && y == 0)
        });
        let (Some(d), None) = (matching.next(), matching.next()) else {
            return Err("expected a unique public DOM entry".into());
        };
        Ok(d)
    };
    let mount = root("mount")?;
    let unmount = root("unmount")?;
    let Some(id) = mount.signature["output"]["Untagged"]["Adt"]["id"].as_u64() else {
        return Ok(None);
    };
    let state = usize::try_from(id).map_err(|_| "invalid DOM state id")?;
    let Some(fields) = table
        .type_decls
        .get(state)
        .and_then(Option::as_ref)
        .and_then(|d| d.kind["Struct"].as_array())
    else {
        return Ok(None);
    };
    if fields.is_empty()
        || !fields
            .iter()
            .all(|f| f["ty"]["Untagged"].get("Scalar").is_some())
    {
        return Ok(None);
    }
    if !checked_policy(policy) {
        return Err("unapproved external host table".into());
    }
    let policy_header: Value = serde_json::from_slice(policy).map_err(|e| e.to_string())?;
    if policy_header["callback_state"] != "mount"
        || !matches!(plan.boundary, BoundarySpec::Scalars)
        || table
            .fun_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| i != d.def_id))
        || table
            .type_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| i != d.def_id))
        || table
            .trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| i != d.def_id))
        || table.trait_impls.as_ref().is_none_or(|items| {
            items
                .iter()
                .enumerate()
                .any(|(i, t)| !t.is_null() && t["def_id"] != i)
        })
    {
        return Err("inconsistent DOM identity or state authority".into());
    }
    if plan.exports.len() != 2
        || plan
            .exports
            .iter()
            .any(|e| plan.roots.get(e.function) != Some(&e.name))
        || plan.exports[0].name == plan.exports[1].name
    {
        return Err("expected both DOM state exports".into());
    }
    let hosts = llbc_host_capabilities::resolve(&source, policy)?;
    let mut records = llbc_unit::source_records(&source, profile, &hosts, true)?;
    records.wire_releases = scalar_core::wire_drop::Releases::identify(&source, &records);
    let mut cx = Context {
        source: &source,
        records,
        hosts,
        state,
        pending: BTreeSet::from([mount.def_id, unmount.def_id]),
        app: js::Application {
            state: vec![],
            unmount: unmount.def_id,
            handlers: BTreeMap::new(),
            imports: BTreeMap::new(),
            functions: BTreeMap::new(),
            exports: vec![
                ("mount".into(), mount.def_id),
                ("unmount".into(), unmount.def_id),
            ],
        },
    };
    if cx.signature(mount)? != (vec![], Ty::Record(state))
        || cx.signature(unmount)? != (vec![Ty::Ref(Box::new(Ty::Record(state)), true)], Ty::Unit)
    {
        return Err("invalid DOM constructor or unmount signature".into());
    }
    let mut layout = vec![];
    for (name, ty) in cx.fields(state)? {
        if !backend_js::is_binding_name(&name) {
            return Err("invalid DOM state field".into());
        }
        let (kind, ts) = match ty {
            Ty::Bool => (Scalar::Bool, "boolean"),
            Ty::Word => (Scalar::U32, "number"),
            Ty::Float => (Scalar::F64, "number"),
            _ => return Err("DOM state must have scalar fields".into()),
        };
        layout.push(format!("{name}: {ts}"));
        cx.app.state.push((name, kind));
    }
    while let Some(id) = cx.pending.pop_first() {
        if cx.app.functions.contains_key(&id) {
            continue;
        }
        let decl = cx.decl(id)?;
        let f = body::check(&mut cx, decl).map_err(|e| format!("DOM function {id}: {e}"))?;
        cx.app.functions.insert(id, f);
    }
    let module = js::lower(&cx.app, profile).map_err(|e| e.to_string())?;
    let state = format!("{{ {} }}", layout.join("; "));
    let typings =
        format!("export function mount(): {state};\nexport function unmount(p0: {state}): void;\n");
    Ok(Some((module.source().to_owned(), typings)))
}
