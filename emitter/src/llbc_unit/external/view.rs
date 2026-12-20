//! Lower a checked live View producer into one private Core loop.
use super::{Effects, RO, Result, U32, edge, host, instruction, word};
use crate::{
    llbc as l,
    scalar_core::{
        RecordContext,
        vectors::bounded_map::{conditional_map::SelectorAction, live_view::LiveView},
    },
};
use core_ir as c;

pub(super) struct Layout {
    model: c::RecordId,
    task: c::RecordId,
    filter: c::EnumId,
    tasks_field: usize,
    filter_field: usize,
    completion_field: usize,
    clone_fields: [usize; 3],
    cases: Vec<(u32, Selection)>,
}

#[derive(Clone, Copy)]
enum Selection {
    Constant(bool),
    Done,
    NotDone,
}

impl From<SelectorAction> for Selection {
    fn from(action: SelectorAction) -> Self {
        match action {
            SelectorAction::Constant(value) => Self::Constant(value),
            SelectorAction::ReadDone(_) => Self::Done,
            SelectorAction::NegateDone { .. } => Self::NotDone,
        }
    }
}

impl LiveView<'_> {
    pub(crate) fn lower_owned(
        &self,
        records: &RecordContext<'_>,
        effects: &mut Effects<'_>,
    ) -> Result<c::Function> {
        let output = *records
            .ids
            .get(&self.roles().output_type)
            .ok_or("missing live view output layout")?;
        owned(&Layout::from_source(self, records)?, output, effects)
    }
}

impl Layout {
    pub(super) fn from_source(view: &LiveView<'_>, records: &RecordContext<'_>) -> Result<Self> {
        let roles = view.roles();
        let record = |nominal| {
            records.ids.get(&nominal).copied().ok_or_else(|| {
                "live View requires its checked model and task identities".to_owned()
            })
        };
        let filter = l::Adt {
            id: roles.filter_type,
            generics: ["regions", "types", "const_generics", "trait_refs"]
                .into_iter()
                .map(|key| (key.into(), vec![]))
                .collect(),
            builtin: None,
        };
        Ok(Self {
            model: record(roles.model)?,
            task: record(roles.task)?,
            filter: records
                .enums
                .layout(&filter)?
                .ok_or("live View requires its checked selector enum")?,
            tasks_field: roles.input.1,
            filter_field: roles.tail_selector.field,
            completion_field: roles.completion.field,
            clone_fields: roles.clone.fields.map(|read| read.field),
            cases: roles
                .cases
                .iter()
                .map(|case| (case.tag, case.action.into()))
                .collect(),
        })
    }

    fn filter_observation(&self) -> c::Type {
        data_observation(self.model, self.filter_field)
    }

    fn detached_rows(&self) -> c::Type {
        c::Type::External(c::ExternalType::DetachedVector { element: self.task })
    }

    pub(super) fn continuation_parameters(&self, editing: c::Type) -> [c::Type; 5] {
        [
            U32,
            U32,
            self.filter_observation(),
            self.detached_rows(),
            editing,
        ]
    }
}

fn data_observation(record: c::RecordId, field: usize) -> c::Type {
    c::Type::External(c::ExternalType::DataObservation { record, field })
}

pub(super) fn lower(
    layout: &Layout,
    editing: c::Type,
    render: c::FunctionId,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    if !matches!(
        editing,
        c::Type::External(c::ExternalType::OptionalU32Observation { .. })
    ) {
        return Err("live View requires the original optional editing observation".into());
    }
    traverse(
        layout,
        [model_type(layout), editing],
        Finish::Render(render),
        effects,
    )
}

pub(super) fn owned(
    layout: &Layout,
    record: c::RecordId,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    traverse(layout, [model_type(layout)], Finish::Own(record), effects)
}

fn model_type(layout: &Layout) -> c::Type {
    c::Type::External(c::ExternalType::Record {
        record: layout.model,
        access: RO,
    })
}

enum Finish {
    Render(c::FunctionId),
    Own(c::RecordId),
}

fn traverse<const N: usize>(
    layout: &Layout,
    parameters: [c::Type; N],
    completion: Finish,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let model = layout.model;
    let task = layout.task;
    let [id_field, done_field, title_field] = layout.clone_fields;
    let model_ref = model_type(layout);
    let row_ref = c::Type::External(c::ExternalType::Record {
        record: task,
        access: RO,
    });
    let tasks = c::Type::External(c::ExternalType::Vector {
        element: task,
        access: RO,
    });
    let rows = layout.detached_rows();
    let filter = layout.filter_observation();
    let id = c::Type::External(c::ExternalType::U32Observation {
        record: task,
        field: id_field,
    });
    let done = data_observation(task, done_field);
    let title = data_observation(task, title_field);
    let empty = effects.add(
        "view_empty",
        c::ExternalEffect::EmptyDetachedVector { element: task },
        &[],
        rows,
    );
    let capture = effects.add(
        "view_tasks",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: layout.tasks_field,
            access: RO,
        },
        &[model_ref],
        tasks,
    );
    let below_length = effects.add(
        "view_below_length",
        c::ExternalEffect::IndexU32BelowLength { element: task },
        &[tasks, U32],
        c::Type::Bool,
    );
    let index = effects.add(
        "view_index",
        c::ExternalEffect::IndexU32Record {
            element: task,
            access: RO,
        },
        &[tasks, U32],
        row_ref,
    );
    let read_id = effects.add(
        "view_id",
        c::ExternalEffect::ReadU32Field {
            record: task,
            field: id_field,
            access: RO,
        },
        &[row_ref],
        id,
    );
    let mut read_data = |name, record, field, receiver| {
        effects.add(
            name,
            c::ExternalEffect::ReadDataField {
                record,
                field,
                access: RO,
            },
            &[receiver],
            data_observation(record, field),
        )
    };
    let read_done = read_data("view_done", task, layout.completion_field, row_ref);
    let clone_done = if layout.completion_field == done_field {
        read_done
    } else {
        read_data("view_clone_done", task, done_field, row_ref)
    };
    let read_title = read_data("view_title", task, title_field, row_ref);
    let read_filter = read_data("view_filter", model, layout.filter_field, model_ref);
    let done_truthy = effects.add(
        "view_completion_truthy",
        c::ExternalEffect::TruthyBool {
            record: task,
            field: layout.completion_field,
        },
        &[data_observation(task, layout.completion_field)],
        c::Type::Bool,
    );
    let matches = effects.add(
        "view_filter_matches",
        c::ExternalEffect::MatchesEnum {
            record: model,
            field: layout.filter_field,
        },
        &[filter, c::Type::Enum(layout.filter)],
        c::Type::Bool,
    );
    let append = effects.add(
        "view_append",
        c::ExternalEffect::AppendRecord { element: task },
        &[rows, id, done, title],
        c::Type::Unit,
    );

    let mut graph = Graph::default();
    let editing = parameters.get(1).copied().unwrap_or(c::Type::Unit);
    let loop_state = [model_ref, editing, rows, U32, U32, c::Type::Bool];
    let row_state = [model_ref, editing, rows, U32, U32, c::Type::Bool, row_ref];
    let test_state = [
        model_ref,
        editing,
        rows,
        U32,
        U32,
        c::Type::Bool,
        row_ref,
        filter,
    ];
    let selected_state = [model_ref, editing, rows, U32, U32, row_ref];
    let mut entry = graph.block(parameters);
    // Owned projections carry unit in the rendering continuation slot.
    let model_arg = entry.inputs[0];
    let editing_arg = match entry.inputs.get(1) {
        Some(&id) => id,
        None => graph.emit(&mut entry, |id| {
            instruction(id, c::Operation::Literal(c::Value::Unit))
        }),
    };
    let mut loop_head = graph.block(loop_state);
    let mut loop_item = graph.block(loop_state);
    let mut bump_active = graph.block(row_state);
    let mut choose = graph.block(row_state);
    let maybe_clone = graph.block(row_state);
    let mut append_row = graph.block(row_state);
    let mut step = graph.block(loop_state);
    let mut finish = graph.block([model_ref, editing, rows, U32, U32]);

    let (model, editing) = (model_arg, editing_arg);
    let rows = graph.emit(&mut entry, |id| host(id, empty, &[]));
    let zero = graph.emit(&mut entry, |id| word(id, 0));
    let show = graph.emit(&mut entry, |id| bool_literal(id, false));
    graph.define(
        entry,
        c::Terminator::Jump(loop_head.edge([model, editing, rows, zero, zero, show])),
    );

    let loop_head_id = loop_head.id;
    let [model, editing, rows, total, active, _show] = loop_head.inputs;
    let captured = graph.emit(&mut loop_head, |id| host(id, capture, &[model]));
    let in_bounds = graph.emit(&mut loop_head, |id| {
        host(id, below_length, &[captured, total])
    });
    let item_edge = loop_item.edge(loop_head.inputs);
    graph.define(
        loop_head,
        branch(
            in_bounds,
            item_edge,
            finish.edge([model, editing, rows, total, active]),
        ),
    );

    let [model, editing, rows, total, active, show] = loop_item.inputs;
    let captured = graph.emit(&mut loop_item, |id| host(id, capture, &[model]));
    let row = graph.emit(&mut loop_item, |id| host(id, index, &[captured, total]));
    let done = graph.emit(&mut loop_item, |id| host(id, read_done, &[row]));
    let is_done = graph.emit(&mut loop_item, |id| host(id, done_truthy, &[done]));
    let state = [model, editing, rows, total, active, show, row];
    graph.define(
        loop_item,
        branch(is_done, choose.edge(state), bump_active.edge(state)),
    );

    let [model, editing, rows, total, active, show, row] = bump_active.inputs;
    let one = graph.emit(&mut bump_active, |id| word(id, 1));
    let active = graph.emit(&mut bump_active, |id| increment(id, active, one));
    graph.define(
        bump_active,
        c::Terminator::Jump(choose.edge([model, editing, rows, total, active, show, row])),
    );

    // Read the selector once per iteration. An unmatched late value has no
    // default in the legacy switch. Only a matching arm assigns the saved bit.
    let [model, editing, rows, total, active, show, row] = choose.inputs;
    let filter = graph.emit(&mut choose, |id| host(id, read_filter, &[model]));
    let state = [model, editing, rows, total, active, show, row, filter];
    let tests: Vec<_> = layout
        .cases
        .iter()
        .map(|case| (graph.block(test_state), case))
        .collect();
    let mut tests = tests.into_iter().peekable();
    let next = tests.peek().map_or_else(
        || maybe_clone.edge([model, editing, rows, total, active, show, row]),
        |(test, _)| test.edge(state),
    );
    graph.define(choose, c::Terminator::Jump(next));
    while let Some((mut test, (tag, action))) = tests.next() {
        let mut selected = graph.block(selected_state);
        let [model, editing, rows, total, active, show, row, filter] = test.inputs;
        let selector = graph.emit(&mut test, |id| {
            instruction(
                id,
                c::Operation::EnumConstruct {
                    layout: layout.filter,
                    discriminant: *tag,
                },
            )
        });
        let matched = graph.emit(&mut test, |id| host(id, matches, &[filter, selector]));
        let otherwise = tests.peek().map_or_else(
            || maybe_clone.edge([model, editing, rows, total, active, show, row]),
            |(next, _)| next.edge(test.inputs),
        );
        graph.define(
            test,
            branch(
                matched,
                selected.edge([model, editing, rows, total, active, row]),
                otherwise,
            ),
        );

        let [model, editing, rows, total, active, row] = selected.inputs;
        let show = match action {
            Selection::Constant(on) => graph.emit(&mut selected, |id| bool_literal(id, *on)),
            Selection::Done | Selection::NotDone => {
                let raw = graph.emit(&mut selected, |id| host(id, read_done, &[row]));
                let truthy = graph.emit(&mut selected, |id| host(id, done_truthy, &[raw]));
                if matches!(action, Selection::NotDone) {
                    graph.emit(&mut selected, |id| {
                        instruction(id, c::Operation::Not(c::ValueId(truthy)))
                    })
                } else {
                    // The only later operation on the saved raw value is
                    // ToBoolean, which is side-effect-free and time-invariant.
                    truthy
                }
            }
        };
        graph.define(
            selected,
            c::Terminator::Jump(maybe_clone.edge([model, editing, rows, total, active, show, row])),
        );
    }

    let [model, editing, rows, total, active, show, row] = maybe_clone.inputs;
    graph.define(
        maybe_clone,
        branch(
            show,
            append_row.edge([model, editing, rows, total, active, show, row]),
            step.edge([model, editing, rows, total, active, show]),
        ),
    );

    let [model, editing, rows, total, active, show, row] = append_row.inputs;
    let id = graph.emit(&mut append_row, |id| host(id, read_id, &[row]));
    let done = graph.emit(&mut append_row, |id| host(id, clone_done, &[row]));
    // The source witness certifies standard as_str and String::from, which
    // preserve the original ordinary field value on this legacy JS path.
    let title = graph.emit(&mut append_row, |id| host(id, read_title, &[row]));
    graph.emit(&mut append_row, |fresh| {
        host(fresh, append, &[rows, id, done, title])
    });
    graph.define(
        append_row,
        c::Terminator::Jump(step.edge([model, editing, rows, total, active, show])),
    );

    let [model, editing, rows, total, active, show] = step.inputs;
    let one = graph.emit(&mut step, |id| word(id, 1));
    let total = graph.emit(&mut step, |id| increment(id, total, one));
    graph.define(
        step,
        c::Terminator::Jump(edge(
            loop_head_id,
            &[model, editing, rows, total, active, show],
        )),
    );

    let [model, editing, rows, total, active] = finish.inputs;
    let filter = graph.emit(&mut finish, |id| host(id, read_filter, &[model]));
    let (result, value) = match completion {
        Finish::Render(render) => (
            c::Type::Unit,
            graph.emit(&mut finish, |id| {
                instruction(
                    id,
                    c::Operation::Call {
                        function: render,
                        arguments: [active, total, filter, rows, editing]
                            .map(c::ValueId)
                            .to_vec(),
                    },
                )
            }),
        ),
        Finish::Own(record) => {
            let result = c::Type::Record(record);
            let seal = effects.add(
                "view_own",
                c::ExternalEffect::OwnDetachedRecord { record },
                &[
                    layout.detached_rows(),
                    U32,
                    U32,
                    layout.filter_observation(),
                ],
                result,
            );
            (
                result,
                graph.emit(&mut finish, |id| {
                    host(id, seal, &[rows, active, total, filter])
                }),
            )
        }
    };
    graph.define(finish, c::Terminator::Return(c::ValueId(value)));
    Ok(c::Function {
        parameters: parameters.to_vec(),
        result,
        blocks: graph.finish(),
    })
}

fn bool_literal(id: usize, value: bool) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Bool(value)))
}

fn increment(id: usize, value: usize, one: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Binary {
            ty: c::UInt::U32,
            op: c::Arithmetic::Add,
            overflow: c::Overflow::Checked,
            left: c::ValueId(value),
            right: c::ValueId(one),
        },
    )
}

fn branch(test: usize, yes: c::Edge, no: c::Edge) -> c::Terminator {
    c::Terminator::Branch {
        condition: c::ValueId(test),
        yes,
        no,
    }
}

#[derive(Default)]
struct Graph {
    next_value: usize,
    blocks: Vec<Option<c::Block>>,
}

struct Block<const N: usize> {
    id: usize,
    inputs: [usize; N],
    types: [c::Type; N],
    instructions: Vec<c::Instruction>,
}

impl<const N: usize> Block<N> {
    fn edge(&self, args: [usize; N]) -> c::Edge {
        edge(self.id, &args)
    }
}

impl Graph {
    fn fresh(&mut self) -> usize {
        let id = self.next_value;
        self.next_value += 1;
        id
    }

    fn block<const N: usize>(&mut self, types: [c::Type; N]) -> Block<N> {
        let id = self.blocks.len();
        self.blocks.push(None);
        Block {
            id,
            inputs: types.map(|_| self.fresh()),
            types,
            instructions: vec![],
        }
    }

    fn emit<const N: usize>(
        &mut self,
        block: &mut Block<N>,
        make: impl FnOnce(usize) -> c::Instruction,
    ) -> usize {
        let id = self.fresh();
        block.instructions.push(make(id));
        id
    }

    fn define<const N: usize>(&mut self, block: Block<N>, terminator: c::Terminator) {
        self.blocks[block.id] = Some(c::Block {
            parameters: block
                .inputs
                .map(c::ValueId)
                .into_iter()
                .zip(block.types)
                .collect(),
            instructions: block.instructions,
            terminator,
        });
    }

    fn finish(self) -> Vec<c::Block> {
        self.blocks
            .into_iter()
            .map(|block| block.expect("defined View block"))
            .collect()
    }
}

#[cfg(test)]
mod tests;
