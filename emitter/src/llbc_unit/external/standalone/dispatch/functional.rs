//! Join functional action choices to the original mutable receiver. The
//! functional result is never copied back to a live argument. Use each
//! authenticated borrow site once, in the order witnessed by the source.
mod reads;
mod restore;
use super::{Arm, Update, l};
use crate::{
    aeneas_core::{qualified_rust_declaration, qualified_rust_path},
    llbc_unit::external::WritableRoot,
    scalar_core::dispatch_prefix::nominals,
};
use serde::Deserialize;
use serde_json::json;

const MISMATCH: &str = "functional collection dispatch disagrees with the live source";
type Result<T> = std::result::Result<T, String>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Actions {
    module: String,
    root: String,
    receiver: Layout,
    row: Layout,
    selector: String,
    arms: Vec<(u32, String, Operation)>,
    #[serde(default)]
    writes: Vec<(String, Write)>,
    #[serde(default)]
    reads: Vec<(String, reads::Read)>,
    restore: Option<restore::Restore>,
}

#[derive(Deserialize)]
struct Layout(String, Vec<String>);

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Append {
        callee: String,
        vector: usize,
        counter: usize,
    },
    Search {
        callee: String,
        worker: String,
        vector: usize,
        key: usize,
        flag: usize,
        remove: bool,
    },
    Set {
        callee: String,
        field: usize,
        selector: String,
        variants: Vec<(u32, String)>,
    },
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Write {
    Edit {
        vector: usize,
        key: usize,
        text: usize,
        remove: String,
        worker: String,
    },
    AssignIfDifferent {
        vector: usize,
        flag: usize,
    },
    RetainFalse {
        vector: usize,
        flag: usize,
    },
}

impl Write {
    fn check(&self, cx: &Context<'_>, live: &WritableRoot, model: l::Id, row: l::Id) -> Result<()> {
        match (self, live) {
            (
                Self::Edit {
                    vector,
                    key,
                    text,
                    remove,
                    worker,
                },
                WritableRoot::Update(op),
            ) => {
                let Update::Edit(edit) = op.as_ref() else {
                    return Err(MISMATCH.into());
                };
                let e = &edit.edit;
                cx.function(e.remove, remove)?;
                cx.function(edit.remove.change.function, worker)?;
                require(
                    e.model == model
                        && e.task == row
                        && e.vector_field == *vector
                        && e.id_field == *key
                        && e.title_field == *text
                        && edit.remove.wrapper.removes
                        && edit.remove.wrapper.function == e.remove,
                )
            }
            (Self::AssignIfDifferent { vector, flag }, WritableRoot::ConditionalBool(w)) => {
                require(
                    w.model == model
                        && w.task == row
                        && w.vector_field == *vector
                        && w.item_field == *flag,
                )
            }
            (Self::RetainFalse { vector, flag }, WritableRoot::RemoveIf(w)) => require(
                w.model == model
                    && w.task == row
                    && w.vector_field == *vector
                    && w.search.field == *flag,
            ),
            _ => Err(MISMATCH.into()),
        }
    }
}

fn require(ok: bool) -> Result<()> {
    if ok { Ok(()) } else { Err(MISMATCH.into()) }
}

struct Context<'a> {
    namespace: &'a str,
    source: &'a l::Source,
}

impl Context<'_> {
    fn path(&self, meta: &l::ItemMeta, expected: &str) -> Result<()> {
        let name = &self.source.translated.crate_name;
        require(
            meta.is_local
                && !meta.is_extern
                && meta.name.first().and_then(l::PathPart::ident) == Some(name.as_str())
                && meta
                    .name
                    .iter()
                    .all(|part| matches!(part, l::PathPart::Ident { ident: (_, tag) } if tag==0))
                && qualified_rust_path(self.namespace, name, &meta.name).as_deref()
                    == Some(expected),
        )
    }
    fn function(&self, id: l::Id, name: &str) -> Result<()> {
        let decl = self
            .source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(MISMATCH)?;
        self.path(&decl.item_meta, name)?;
        require(
            decl.src == "Normal"
                && qualified_rust_declaration(self.namespace, self.source, id).as_deref()
                    == Some(name),
        )
    }
    fn nominal(&self, id: l::Id, name: &str) -> Result<&l::TypeDeclaration> {
        let decl = self
            .source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(MISMATCH)?;
        self.path(&decl.item_meta, name)?;
        require(decl.def_id == id && decl.src == "Normal")?;
        Ok(decl)
    }
    fn record(&self, id: l::Id, layout: &Layout) -> Result<()> {
        self.nominal(id, &layout.0)?;
        let fields = nominals::plain_fields(self.source, id)?;
        require(
            fields
                .iter()
                .map(|f| f["name"].as_str())
                .eq(layout.1.iter().map(|name| Some(name.as_str()))),
        )
    }
    // The constructor ordinal is not the u32 tag. The original converter
    // already established a total identity map for every declared variant.
    fn variant(&self, id: l::Id, name: &str, tag: u32, ctor: &str) -> Result<()> {
        let decl = self.nominal(id, name)?;
        let variants = decl.kind["Enum"].as_array().ok_or(MISMATCH)?;
        let value = json!({"Unsigned":["U32",tag.to_string()]});
        require(
            variants
                .iter()
                .filter(|v| v["name"] == ctor && v["discriminant"] == value)
                .count()
                == 1,
        )
    }
}

impl Actions {
    pub(crate) fn check_roots(
        &self,
        module: &str,
        roots: &[String],
        exports: &[String],
    ) -> Result<()> {
        let names = self
            .restore
            .iter()
            .map(|r| &r.empty)
            .chain(std::iter::once(&self.root))
            .chain(self.writes.iter().map(|(name, _)| name))
            .chain(self.reads.iter().map(|(name, _)| name))
            .chain(self.restore.iter().map(|r| &r.load))
            .chain(
                self.restore
                    .iter()
                    .filter_map(|r| r.writer.as_ref().map(|w| &w.root)),
            )
            .chain(
                self.restore
                    .iter()
                    .filter_map(|r| r.reader.as_ref().map(|w| &w.root)),
            );
        require(
            self.module == module
                && names.eq(roots)
                && roots.len() == exports.len()
                && roots
                    .iter()
                    .zip(exports)
                    .all(|(root, name)| root.rsplit_once('.').is_some_and(|(_, n)| n == name)),
        )
    }

    pub(in crate::llbc_unit) fn join(
        self,
        source: &l::Source,
        order: &[l::Id],
        live: &mut std::collections::BTreeMap<l::Id, WritableRoot>,
        projections: &std::collections::BTreeMap<l::Id, crate::llbc_unit::external::Projection<'_>>,
        records: &crate::scalar_core::RecordContext<'_>,
        borrowed: (
            &std::collections::BTreeSet<l::Id>,
            &std::collections::BTreeSet<l::Id>,
        ),
    ) -> Result<()> {
        let (shared, text) = borrowed;
        let (order, reader) = if self.restore.as_ref().is_some_and(|p| p.reader.is_some()) {
            let (id, rest) = order.split_last().ok_or(MISMATCH)?;
            require(text.len() == 1 && text.contains(id))?;
            (rest, Some(*id))
        } else {
            require(text.is_empty())?;
            (order, None)
        };
        let (order, restore) = if let Some(plan) = &self.restore {
            let (order, writer) = if plan.writer.is_some() {
                let (last, rest) = order.split_last().ok_or(MISMATCH)?;
                require(shared.contains(last))?;
                (rest, Some(*last))
            } else {
                (order, None)
            };
            let [first, body @ .., last] = order else {
                return Err(MISMATCH.into());
            };
            require(
                shared.len() == 1 + usize::from(writer.is_some())
                    && shared.contains(last)
                    && writer != Some(*last),
            )?;
            (body, Some((plan, (*first, *last, writer, reader))))
        } else {
            require(shared.is_empty())?;
            (order, None)
        };
        let (&first, tail) = order.split_first().ok_or(MISMATCH)?;
        let (tail, read_ids) = tail.split_at_checked(self.writes.len()).ok_or(MISMATCH)?;
        require(
            live.len() == tail.len() + 1
                && projections.len() == self.reads.len()
                && read_ids.len() == self.reads.len(),
        )?;
        let live_action = live.get_mut(&first).ok_or(MISMATCH)?;
        let WritableRoot::Update(update) = live_action else {
            return Err(MISMATCH.into());
        };
        let Update::Dispatch(plan) = update.as_mut() else {
            return Err(MISMATCH.into());
        };
        let cx = Context {
            namespace: &self.module,
            source,
        };
        cx.function(first, &self.root)?;
        cx.record(plan.model, &self.receiver)?;
        require(plan.arms.len() == self.arms.len())?;
        let mut selected = Vec::new();
        let mut row_id = None;
        for (tag, ctor, op) in self.arms {
            cx.variant(plan.selector, &self.selector, tag, &ctor)?;
            let index = plan
                .arms
                .iter()
                .position(|(key, _)| *key == tag)
                .ok_or(MISMATCH)?;
            let (_, mut arm) = plan.arms.remove(index);
            let row = match (op, &mut arm) {
                (
                    Operation::Append {
                        callee,
                        vector,
                        counter,
                    },
                    Arm::Append(schedule, row, id),
                ) => {
                    cx.function(*id, &callee)?;
                    require(schedule.vector_field == vector && schedule.scalar_field == counter)?;
                    *row
                }
                (
                    Operation::Search {
                        callee,
                        worker,
                        vector,
                        key,
                        flag,
                        remove,
                    },
                    Arm::Search(id, wrapper),
                ) => {
                    cx.function(wrapper.function, &callee)?;
                    cx.function(*id, &worker)?;
                    let change = plan.workers.get(id).ok_or(MISMATCH)?;
                    require(
                        change.vector_field == vector
                            && change.search.field == key
                            && change.toggle_field == flag
                            && wrapper.removes == remove,
                    )?;
                    wrapper.removes = remove;
                    change.task
                }
                (
                    Operation::Set {
                        callee,
                        field,
                        selector,
                        variants,
                    },
                    Arm::Set {
                        callee: id,
                        field: slot,
                        nominal,
                        tags,
                    },
                ) => {
                    cx.function(*id, &callee)?;
                    require(
                        field == *slot && tags.iter().copied().eq(variants.iter().map(|v| v.0)),
                    )?;
                    for (n, name) in &variants {
                        cx.variant(*nominal, &selector, *n, name)?;
                    }
                    *tags = variants.into_iter().map(|v| v.0).collect();
                    selected.push((tag, arm));
                    continue;
                }
                _ => return Err(MISMATCH.into()),
            };
            require(*row_id.get_or_insert(row) == row)?;
            selected.push((tag, arm));
        }
        let row = row_id.ok_or(MISMATCH)?;
        cx.record(row, &self.row)?;
        require(plan.arms.is_empty())?;
        plan.arms = selected;
        let model = plan.model;
        if let Some((plan, roots)) = restore {
            plan.check(&cx, records, projections, roots, model, row)?;
        }
        for (&id, (name, write)) in tail.iter().zip(&self.writes) {
            cx.function(id, name)?;
            write.check(&cx, live.get(&id).ok_or(MISMATCH)?, model, row)?;
        }
        for (&id, (name, read)) in read_ids.iter().zip(&self.reads) {
            cx.function(id, name)?;
            read.check(&cx, projections.get(&id).ok_or(MISMATCH)?, model, row)?;
        }
        Ok(())
    }
}
