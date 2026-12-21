//! Source evidence for named callbacks in a checked state constructor.
//!
//! Each site is contextual. A helper's single syntactic copy may serve several
//! different function items. Never key its target by the helper alone. These
//! facts do not authorize an indirect call, erase cleanup, or admit any body,
//! runtime state binding, or emitted bytes.
mod copy;
#[cfg(test)]
mod direct;
pub(crate) mod dom;
mod flow;
#[cfg(test)]
mod tests;
mod types;

use crate::{llbc as l, llbc_host_capabilities};
use l::Id;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use types::Frame;

type Result<T> = std::result::Result<T, String>;

use l::callback_routes::{Callbacks, Site, Transfer};

struct Context<'a> {
    source: &'a l::Source,
    functions: BTreeMap<Id, &'a l::Declaration>,
    hosts: BTreeSet<Id>,
}

impl<'a> Context<'a> {
    fn function(&self, id: Id) -> Result<&'a l::Declaration> {
        self.functions
            .get(&id)
            .copied()
            .ok_or_else(|| format!("unknown callback declaration {id}"))
    }

    fn follow(&self, target: Id, pointer: &Value, first: Transfer) -> Result<Site> {
        let mut seen = BTreeSet::new();
        let mut transfers = Vec::new();
        let mut edge = first;
        loop {
            let callee = self.function(edge.callee)?;
            let formal = edge.argument + 1;
            transfers.push(edge);
            if self.hosts.contains(&callee.def_id) {
                // resolve() checked this very declaration's callback binder,
                // receiver, unit output, owned arguments and authorized symbol.
                // Join by exact type (including nominal IDs), never by schema text.
                if callee.signature["inputs"] != json!([pointer]) {
                    return Err("expected a single checked host callback parameter".into());
                }
                types::check_target(self.function(target)?, pointer)?;
                return Ok(Site {
                    target,
                    host: callee.def_id,
                    transfers,
                });
            }
            if !seen.insert(callee.def_id) {
                return Err("cyclic callback forwarding".into());
            }
            let helper = Frame::new(callee)?;
            let mut next = helper.transfers(self, Some(formal))?.into_iter();
            let (Some(forwarded), None) = (next.next(), next.next()) else {
                return Err("callback helper must forward its argument exactly once".into());
            };
            edge = forwarded;
        }
    }
}

/// Resolve only the authorized state constructor. No caller-provided list of
/// purportedly checked hosts or targets is trusted.
pub(crate) fn resolve(source: &l::Source, authorized: &[u8]) -> Result<Callbacks> {
    let hosts = llbc_host_capabilities::resolve(source, authorized)?;
    let table: Value = serde_json::from_slice(authorized).map_err(|e| e.to_string())?;
    let name = table["callback_state"]
        .as_str()
        .ok_or("missing callback state export")?;
    // Host resolution has already rejected duplicate declaration IDs.
    let context = Context {
        source,
        functions: source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        hosts: hosts.into_iter().map(|h| h.declaration).collect(),
    };
    let mut roots = context.functions.values().copied().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.src == "Normal"
            && d.item_meta.attr_info.public
            && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    });
    let (Some(root), None) = (roots.next(), roots.next()) else {
        return Err("expected one callback state constructor".into());
    };
    let frame = Frame::new(root)?;
    let state_type = types::id(&root.signature["output"]["Untagged"]["Adt"]["id"])?;
    if !frame.inputs.is_empty() {
        return Err("callback state constructor must be nullary".into());
    }
    let mut sites = Vec::new();
    for edge in frame.transfers(&context, None)? {
        let pointer = frame.ty(edge.temporary)?;
        let target = frame.named_item(edge.assignment, pointer)?;
        sites.push(context.follow(target, pointer, edge)?);
    }
    if sites.is_empty() {
        return Err("no named callback sites in the state constructor".into());
    }
    Ok(Callbacks {
        state_export: root.def_id,
        state_type,
        sites,
    })
}
