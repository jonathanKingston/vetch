//! Functional projection choices must coincide with the exact live
//! traversal. Preserve the independent captures for length, row, selector
//! and tail fields. The pure input alone cannot witness their stability.
use super::{Context, Layout, MISMATCH, Result, l, require};
use crate::llbc_unit::external::Projection;
use crate::scalar_core::vectors::bounded_map::conditional_map::SelectorAction;
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Read {
    Select {
        vector: usize,
        selector: String,
        field: usize,
        flag: usize,
        cases: Vec<(u32, String, Predicate)>,
        copy: String,
        fields: [usize; 3],
        output: Layout,
    },
    Map {
        vector: usize,
        fields: [usize; 3],
        counter: usize,
        version: (String, u32),
        element: Layout,
        output: Layout,
    },
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Predicate {
    Always,
    Flag,
    Negated,
}

impl Predicate {
    fn matches(&self, case: SelectorAction) -> bool {
        matches!(
            (self, case),
            (Self::Always, SelectorAction::Constant(true))
                | (Self::Flag, SelectorAction::ReadDone(_))
                | (Self::Negated, SelectorAction::NegateDone { .. })
        )
    }
}

impl Read {
    pub(super) fn check(
        &self,
        cx: &Context<'_>,
        live: &Projection<'_>,
        model: l::Id,
        row: l::Id,
    ) -> Result<()> {
        match (self, live) {
            (
                Self::Select {
                    vector,
                    selector,
                    field,
                    flag,
                    cases,
                    copy,
                    fields,
                    output,
                },
                Projection::Select(plan),
            ) => {
                let w = plan.roles();
                cx.record(w.output_type, output)?;
                cx.function(w.clone.declaration, copy)?;
                require(
                    w.model == model
                        && w.task == row
                        && w.input.1 == *vector
                        && w.tail_selector.field == *field
                        && w.completion.field == *flag
                        && w.clone
                            .fields
                            .iter()
                            .map(|r| r.field)
                            .eq(fields.iter().copied())
                        && w.cases.len() == cases.len(),
                )?;
                let mut used = std::collections::BTreeSet::new();
                for (tag, ctor, predicate) in cases {
                    cx.variant(w.filter_type, selector, *tag, ctor)?;
                    let branch = w.cases.iter().find(|c| c.tag == *tag).ok_or(MISMATCH)?;
                    require(used.insert(*tag) && predicate.matches(branch.action))?;
                }
                Ok(())
            }
            (
                Self::Map {
                    vector,
                    fields,
                    counter,
                    version,
                    element,
                    output,
                },
                Projection::Map(plan),
            ) => {
                let w = plan.roles();
                cx.record(w.snapshot, output)?;
                cx.record(w.saved_task, element)?;
                cx.function(w.version_declaration, &version.0)?;
                require(
                    w.model == model
                        && w.task == row
                        && w.input.1 == *vector
                        && w.next_id.field == *counter
                        && w.version_value == version.1
                        && w.row_fields
                            .iter()
                            .map(|r| r.field)
                            .eq(fields.iter().copied()),
                )
            }
            _ => Err(MISMATCH.into()),
        }
    }
}
