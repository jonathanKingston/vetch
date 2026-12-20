//! A first-order Boolean traversal has a pure result and a separate live
//! authority. The entry, loop and captured index have a Lean certificate.
//! Only the original Rust witness licenses the conditional assignment and
//! the order of captures, comparison, write, increment and failure.
use super::*;
use crate::{
    aeneas_drain::layout::{Owned, Shape},
    external_core::{BoolMapLayout, Effects, lower_conditional_bool_map},
    scalar_core::vectors::bounded_map::set_all,
};

const ENTRY: &str = "expected the checked Boolean traversal of the original public receiver";
const ROLES: &str = "Boolean traversal requires the original vector and Boolean field";
const LAYOUT: &str = "Boolean traversal layout differs from the original record";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    conditional_bool_map: Traversal,
    source_target: source_provenance::SourceTarget,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Traversal {
    format: String,
    declaration: String,
    body: String,
    vector_field: usize,
    bool_field: usize,
    layout: Shape,
}

fn layout(
    source: &l::Source,
    ns: &str,
    role: &Traversal,
    live: &set_all::Witness,
) -> Result<(Owned, BoolMapLayout)> {
    let (_, row) = traversal::rows(&role.layout, LAYOUT)?;
    if live.pointer_width != c::PointerWidth::Bits64
        || live.model == live.task
        || role.vector_field != 0
        || role.vector_field != live.vector_field
        || role.bool_field != live.item_field
        || !matches!(row.get(role.bool_field).map(|f| &f.kind), Some(Shape::Bool))
    {
        return Err(ROLES.into());
    }
    let (owned, model, row) = traversal::layouts(
        source,
        ns,
        &role.layout,
        live.model,
        live.task,
        false,
        LAYOUT,
    )?;

    let target = BoolMapLayout {
        model,
        row,
        vector_field: role.vector_field,
        bool_field: role.bool_field,
    };
    Ok((owned, target))
}

pub(crate) fn lower(
    input: &[u8],
    root: &str,
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas Boolean traversal: {e}"))?;
    let role = doc.conditional_bool_map;
    if role.format != "aeneas-live-set-all-v1"
        || role.declaration != root
        || role.body != format!("{root}_loop.body")
    {
        return Err(ENTRY.into());
    }
    let source = source_provenance::bound_source(Some(&doc.source_target), artifacts)?;
    let (ns, decl) = public_root(&source, root, artifacts, ENTRY)?;
    if !std::ptr::eq(
        source
            .translated
            .fun_decls
            .get(decl.def_id)
            .and_then(Option::as_ref)
            .ok_or(ENTRY)?,
        decl,
    ) {
        return Err(ENTRY.into());
    }
    let live = set_all::check(&source, decl.def_id)?;
    let (owned, target) = layout(&source, ns, &role, &live)?;
    let id = c::FunctionId(0);
    let mut abi = c::ExternalAbi {
        roots: vec![id],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let function = lower_conditional_bool_map(
        target,
        &mut Effects {
            function: id,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    Ok((
        Program {
            functions: vec![function],
            records: owned.records,
            enums: owned.enums,
        },
        capabilities,
        abi,
    ))
}
