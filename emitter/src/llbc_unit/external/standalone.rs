//! Public collection updates with no host imports. Follow direct source edges and
//! verify every body independently before assigning private Core indices.
use super::{
    Effects, RecordContext, Result, U32, event_source::Graph, indexed_removal, l, model_edit,
};
use crate::{
    llbc_unit::LoweredLlbc,
    scalar_core::{
        owned_text::projected_mut::edits::model_title,
        vectors::bounded_map::indexed_removal::change,
    },
};
use core_ir as c;

pub(super) fn borrowed_text(records: &RecordContext<'_>, input: &l::Type) -> bool {
    matches!(input, l::Type::Ref(_, inner, l::Mutability::Shared)
        if records.owned_text.canonical_str(inner.get()))
}

fn one<T>(mut candidates: impl Iterator<Item = T>) -> Result<T> {
    let first = candidates.next().ok_or("missing collection dependency")?;
    if candidates.next().is_some() {
        return Err("ambiguous collection dependency".into());
    }
    Ok(first)
}

fn private_callee<'a>(graph: &Graph<'a>, caller: &l::Declaration) -> Result<&'a l::Declaration> {
    let l::Body::Structured(body) = serde_json::from_value(caller.body.clone())
        .map_err(|e| format!("collection update body: {e}"))?
    else {
        return Err("collection update requires a structured source".into());
    };
    let mut sites = Vec::new();
    crate::llbc_unit::call_sites(&body.body, &mut sites);
    let mut local = Vec::new();
    for site in sites {
        let l::Function::Regular(target) = &site.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let callee = graph.get(id)?;
        if callee.item_meta.is_local && !callee.item_meta.is_extern && callee.src == "Normal" {
            if callee.item_meta.attr_info.public {
                return Err("collection update requires private local dependencies".into());
            }
            local.push(callee);
        }
    }
    one(local.into_iter())
}

mod dispatch;
pub(crate) use dispatch::functional::Actions;

pub(in crate::llbc_unit) enum Update {
    Indexed(Box<Indexed>),
    Edit(Box<Edit>),
    Dispatch(dispatch::Plan),
}

pub(in crate::llbc_unit) struct Indexed {
    change: change::Change,
    wrapper: change::Wrapper,
}

pub(in crate::llbc_unit) struct Edit {
    remove: Indexed,
    edit: model_title::Witness,
}

impl Update {
    pub(super) fn indexed(source: &l::Source, root: &l::Declaration) -> Result<Self> {
        let graph = Graph::new(source)?;
        let worker = private_callee(&graph, root)?;
        let change = change::change(source, worker.def_id)?;
        let wrapper = change::checked_wrapper(source, root.def_id, &change)?;
        Ok(Self::Indexed(Box::new(Indexed { change, wrapper })))
    }

    pub(super) fn edit(
        source: &l::Source,
        editor: &l::Declaration,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let graph = Graph::new(source)?;
        let remove = private_callee(&graph, editor)?;
        let worker = private_callee(&graph, remove)?;
        let change = change::change(source, worker.def_id)?;
        let task = one(source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|t| t.def_id == change.task))?;
        let fields = task.kind["Struct"].as_array().ok_or("missing row fields")?;
        let title_field = one(fields.iter().enumerate().filter_map(|(i, field)| {
            let ty = serde_json::from_value::<l::Untagged<l::Type>>(field["ty"].clone()).ok()?;
            records.owned_text.is_string(ty.get()).then_some(i)
        }))?;
        let edit = model_title::check(
            source,
            records,
            model_title::Authority {
                editor,
                remove,
                model: change.model,
                task: change.task,
                vector_field: change.vector_field,
                id_field: change.search.field,
                title_field,
            },
        )?;
        let remove = change::wrapper(source, remove.def_id, &change, true)?;
        Ok(Self::Edit(Box::new(Edit {
            remove: Indexed {
                change,
                wrapper: remove,
            },
            edit,
        })))
    }

    pub(super) fn dispatch(
        source: &l::Source,
        root: &l::Declaration,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        dispatch::Plan::check(source, root, records).map(Self::Dispatch)
    }

    pub(super) fn model(&self) -> l::Id {
        match self {
            Self::Indexed(w) => w.change.model,
            Self::Edit(w) => w.remove.change.model,
            Self::Dispatch(w) => w.model,
        }
    }

    pub(super) fn parameters(&self, receiver: c::Type) -> Vec<c::Type> {
        match self {
            Self::Indexed(_) => vec![receiver, U32],
            Self::Edit(_) => vec![receiver, U32, c::Type::Str],
            Self::Dispatch(_) => vec![receiver, U32, U32, c::Type::Str],
        }
    }

    pub(in crate::llbc_unit) fn lower(
        &self,
        entry: c::FunctionId,
        unit: &mut LoweredLlbc<'_>,
    ) -> Result<c::Function> {
        match self {
            Self::Indexed(w) => w.lower(entry, unit),
            Self::Edit(w) => w.lower(entry, unit),
            Self::Dispatch(w) => w.lower(entry, unit),
        }
    }
}

impl Indexed {
    fn lower(&self, entry: c::FunctionId, unit: &mut LoweredLlbc<'_>) -> Result<c::Function> {
        let layouts = &unit.records.ids;
        let model = *layouts
            .get(&self.change.model)
            .ok_or("missing collection layout")?;
        let worker = c::FunctionId(unit.functions.len());
        let mut effects = Effects {
            function: worker,
            abi: unit
                .targets
                .external
                .as_mut()
                .ok_or("missing collection authority")?,
            capabilities: &mut unit.capabilities,
        };
        unit.functions.push(indexed_removal::lower_change(
            &self.change,
            layouts,
            U32,
            &mut effects,
        )?);
        effects.abi.roots.push(entry);
        Ok(indexed_removal::lower_wrapper(
            &self.wrapper,
            model,
            worker,
            U32,
        ))
    }
}

impl Edit {
    fn lower(&self, entry: c::FunctionId, unit: &mut LoweredLlbc<'_>) -> Result<c::Function> {
        let body = self.remove.lower(entry, unit)?;
        let remove = c::FunctionId(unit.functions.len());
        unit.functions.push(body);
        let mut effects = Effects {
            function: entry,
            abi: unit
                .targets
                .external
                .as_mut()
                .ok_or("missing collection authority")?,
            capabilities: &mut unit.capabilities,
        };
        model_edit::checked_id(
            &self.edit,
            &unit.records.ids,
            (self.remove.wrapper.function, remove),
            &mut effects,
        )
    }
}
