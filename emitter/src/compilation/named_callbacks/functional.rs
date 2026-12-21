//! An explicitly assisted route. Functional code supplies the constructor,
//! handle projection, named-target sequence and handler operations. Only
//! the original Charon transfer can authorize host imports, aliases,
//! callback lifetime, and the capture point on each registration.
use super::{POLICY, Unit, checked_manifest, validate};
use crate::aeneas_core::{self, qualified_rust_declaration};
use crate::compilation::{BoundarySpec, ordered_direct, payloads};
use crate::sha256_hex;
use backend_js::named_callbacks::{Application, Handler, Layout};
use serde::Deserialize;
use std::collections::BTreeMap;

const BAD: &str = "functional callbacks disagree with the original named transfers";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    constructor: String,
    accessor: String,
    words: Vec<(String, u32)>,
    handles: String,
    raw: String,
    steps: Vec<Step>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    occurrence: u32,
    target: u32,
    handler: String,
    host: String,
    // The last operand is an optional event-field read and its state slot.
    action: (usize, u32, Option<(String, usize)>),
}

/// Verify every named transfer against the original Charon document
/// before exposing the exact single-use edits to the Aeneas translator.
pub fn projection(input: &[u8], manifest: &[u8], policy: &[u8]) -> Result<Vec<u8>, String> {
    let plan = crate::llbc_unit::aeneas_callbacks::factory_plan(input, manifest, policy)?;
    serde_json::to_vec(&plan).map_err(|e| e.to_string())
}

pub fn compile(input: &[u8], manifest: &[u8], policy: &[u8]) -> Result<Unit, String> {
    if sha256_hex(policy) != POLICY {
        return Err("unapproved named callback authority".into());
    }
    let mut m = checked_manifest(manifest)?;
    let artifacts = m.source_artifacts.take().ok_or(BAD)?;
    let (source, program) = aeneas_core::functional_source::<Program>(input, &artifacts)?;
    let namespace = artifacts.module_name.as_str();
    let qualified = |id| qualified_rust_declaration(namespace, &source, id).ok_or(BAD);
    if !matches!(m.boundary, BoundarySpec::Scalars)
        || !ordered_direct(&m)
        || m.roots != [program.constructor.as_str(), program.accessor.as_str()]
    {
        return Err(BAD.into());
    }
    m.roots = payloads::result_roots(&m.roots)?;
    if m.exports
        .iter()
        .zip(&m.roots)
        .any(|(e, name)| &e.name != name)
    {
        return Err(BAD.into());
    }

    let (witness, routes, accessor) =
        validate(&source, source.translated.pointer_width()?, m, policy)?;
    if accessor == routes.state_export
        || qualified(routes.state_export)? != program.constructor
        || qualified(accessor)? != program.accessor
        || routes.sites.len() != program.steps.len()
    {
        return Err(BAD.into());
    }
    let layout = Layout {
        words: program.words,
        handles: program.handles,
        handle_field: program.raw,
    };
    if layout.words != witness.app.layout.words
        || layout.handles != witness.app.layout.handles
        || layout.handle_field != witness.app.layout.handle_field
        || witness.app.registrations.len() != routes.sites.len()
    {
        return Err(BAD.into());
    }
    let mut handlers = BTreeMap::new();
    for (at, (step, site)) in program.steps.into_iter().zip(routes.sites).enumerate() {
        let id = usize::try_from(step.target).map_err(|_| BAD)?;
        let (counter, increment, event) = step.action;
        let handler = Handler {
            counter,
            increment,
            event,
        };
        if usize::try_from(step.occurrence).ok() != Some(at)
            || id != site.target
            || qualified(id)? != step.handler
            || qualified(site.host)? != step.host
            || witness.app.handlers.get(&id) != Some(&handler)
        {
            return Err(BAD.into());
        }
        // A repeated registration has already agreed with the same unique
        // body. Keep every registration, with one handler per target.
        handlers.insert(id, handler);
    }
    if handlers.len() != witness.app.handlers.len() {
        return Err(BAD.into());
    }
    Ok(Unit {
        app: Application {
            layout,
            handlers,
            registrations: witness.app.registrations,
        },
        profile: witness.profile,
        exports: witness.exports,
    })
}
