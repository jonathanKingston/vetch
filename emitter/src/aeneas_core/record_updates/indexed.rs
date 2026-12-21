//! Reconcile the linked first-order loops with independently witnessed
//! live captures, updates, removal and allocation-only destruction.
use super::*;
use crate::{
    aeneas_drain::layout::Shape,
    external_core::{Effects, indexed_removal as core},
    scalar_core::{
        dispatch_prefix::nominals,
        vectors::bounded_map::indexed_removal::{self as original, change},
    },
};
use std::collections::BTreeSet;

const SITE: &str = "expected the checked indexed operations and their original callees";
const SOURCE: &str = "indexed update requires the original public wrappers and private worker";
const LAYOUT: &str = "indexed update fields disagree with the original receivers";
const LINK: &str = "indexed update requires the canonical ordered Vec removal binding";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    indexed_updates: Operations,
    source_target: source_provenance::SourceTarget,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Operations {
    change: String,
    toggle: String,
    sites: Sites,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Sites {
    format: String,
    layout: Shape,
    vector_field: usize,
    id_field: usize,
    done_field: usize,
    remove: Loop,
    clear: Loop,
    vec_remove: String,
    cursor_bits: u32,
    index_bits: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Loop {
    declaration: String,
    #[serde(rename = "loop")]
    worker: String,
    body: String,
}

impl Loop {
    fn belongs_to(&self, name: &str) -> bool {
        self.worker == format!("{name}_loop") && self.body == format!("{}.body", self.worker)
    }
}

struct Checked {
    worker: change::Change,
    remove: change::Wrapper,
    toggle: change::Wrapper,
    clear: original::Clear,
}

fn check(source: &l::Source, artifacts: &SourceArtifacts, roles: &Operations) -> Result<Checked> {
    let sites = &roles.sites;
    let mut names = BTreeSet::new();
    let (ns, name) = roles.change.split_once('.').ok_or(SOURCE)?;
    if sites.format != "aeneas-live-indexed-removal-v1"
        || sites.cursor_bits != 32
        || sites.index_bits != 64
        || !sites.remove.belongs_to(&roles.change)
        || !sites.clear.belongs_to(&sites.clear.declaration)
        || sites.vec_remove != format!("{ns}.alloc.vec.Vec.remove")
        || [
            &roles.change,
            &sites.remove.declaration,
            &sites.clear.declaration,
            &roles.toggle,
        ]
        .into_iter()
        .any(|p| {
            p.split_once('.')
                .is_none_or(|(owner, tail)| owner != ns || tail.is_empty() || tail.contains('.'))
                || !names.insert(p)
        })
    {
        return Err(SITE.into());
    }
    // Match the exact linked stdlib declaration. The original LLBC sites
    // are checked below, independently of the functional source stamp.
    const DEFINITION: &str = concat!(
        "\n@[rust_fun \"alloc::vec::{alloc::vec::Vec<@T>}::remove\"]\n",
        "def alloc.vec.Vec.remove\n  {T : Type _} (A : Type _) :\n",
        "  alloc.vec.Vec T → Std.Usize → Result (T × (alloc.vec.Vec T)) :=\n",
        "  @AeneasVectorRemove.removeOwned T\n"
    );
    if artifacts.lean_module.matches(DEFINITION).count() != 1
        || artifacts
            .lean_module
            .matches("\npublic import AeneasVectorRemove\n")
            .count()
            != 1
    {
        return Err(LINK.into());
    }
    let mut workers = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| local_name(source, &d.item_meta) == Some(name));
    let d = workers.next().ok_or(SOURCE)?;
    let exact = |d: &l::Declaration| {
        source
            .translated
            .fun_decls
            .get(d.def_id)
            .and_then(Option::as_ref)
            .is_some_and(|x| std::ptr::eq(x, d))
    };
    if workers.next().is_some()
        || !exact(d)
        || d.item_meta.attr_info.public
        || !nominals::closed_local(d)
    {
        return Err(SOURCE.into());
    }
    let public = |name: &str| -> Result<l::Id> {
        let (_, root) = public_root(source, name, Some(artifacts), SOURCE)?;
        exact(root)
            .then_some(root.def_id)
            .ok_or_else(|| SOURCE.into())
    };
    let worker = change::change(source, d.def_id)?;
    let remove = change::wrapper(source, public(&sites.remove.declaration)?, &worker, true)?;
    let toggle = change::wrapper(source, public(&roles.toggle)?, &worker, false)?;
    let clear = original::clear(source, public(&sites.clear.declaration)?)?;
    if worker.model != clear.model
        || worker.task != clear.task
        || worker.task == worker.model
        || worker.vector_field != 0
        || clear.vector_field != worker.vector_field
        || sites.vector_field != worker.vector_field
        || sites.id_field != worker.search.field
        || sites.done_field != worker.toggle_field
        || clear.search.field != worker.toggle_field
    {
        return Err(LAYOUT.into());
    }
    Ok(Checked {
        worker,
        remove,
        toggle,
        clear,
    })
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas indexed updates: {e}"))?;
    let source = source_provenance::bound_source(Some(&doc.source_target), artifacts)?;
    let roles = doc.indexed_updates;
    let ns = roles.change.split_once('.').ok_or(SOURCE)?.0;
    let sites = &roles.sites;
    let checked = check(&source, artifacts.ok_or(SOURCE)?, &roles)?;
    let worker = &checked.worker;
    let (owned, model, row) = traversal::layouts(
        &source,
        ns,
        &sites.layout,
        worker.model,
        worker.task,
        true,
        LAYOUT,
    )?;
    let fields = &owned.records[row.0].fields;
    if fields.get(sites.id_field).is_none_or(|f| f.ty != WORD)
        || fields
            .get(sites.done_field)
            .is_none_or(|f| f.ty != c::Type::Bool)
    {
        return Err(LAYOUT.into());
    }
    let ids = BTreeMap::from([(worker.model, model), (worker.task, row)]);
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let mut functions = Vec::new();
    let mut callees = Vec::new();
    // Original roots form a contiguous prefix. Each private call keeps
    // the capability owner of its own checked traversal.
    for (i, root) in roots.iter().enumerate() {
        let entry = c::FunctionId(i);
        abi.roots.push(entry);
        if root == &sites.clear.declaration {
            functions.push(core::lower_clear(
                &checked.clear,
                &ids,
                &mut Effects {
                    function: entry,
                    capabilities: &mut capabilities,
                    abi: &mut abi,
                },
            )?);
        } else {
            let wrapper = if root == &roles.toggle {
                &checked.toggle
            } else if root == &sites.remove.declaration {
                &checked.remove
            } else {
                return Err(SITE.into());
            };
            let private = c::FunctionId(roots.len() + callees.len());
            callees.push(core::lower_change(
                worker,
                &ids,
                WORD,
                &mut Effects {
                    function: private,
                    capabilities: &mut capabilities,
                    abi: &mut abi,
                },
            )?);
            functions.push(core::lower_wrapper(wrapper, model, private, WORD));
        }
    }
    functions.extend(callees);
    Ok((
        Program {
            functions,
            records: owned.records,
            enums: owned.enums,
        },
        capabilities,
        abi,
    ))
}
