//! Link the closed text-dispatch arms and their private update functions.
//! A failed conversion returns false without accessing any live field.
use super::super::{call, edge, host, instruction, model_append, params, word};
use super::*;
use crate::scalar_core::owned_text::projected_mut::{edits::action, schedule::Schedule};
use std::collections::BTreeMap;

pub(crate) mod functional;

pub(in crate::llbc_unit) struct Plan {
    pub(super) model: l::Id,
    selector: l::Id,
    workers: BTreeMap<l::Id, change::Change>,
    arms: Vec<(u32, Arm)>,
}

enum Arm {
    Append(Schedule, l::Id, l::Id),
    Search(l::Id, change::Wrapper),
    Set {
        callee: l::Id,
        field: usize,
        nominal: l::Id,
        tags: Vec<u32>,
    },
}

impl Plan {
    pub(super) fn check(
        source: &l::Source,
        root: &l::Declaration,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let graph = Graph::new(source)?;
        let action::Dispatch {
            selector,
            model,
            arms: source_arms,
        } = action::check(source, root, records)?;
        let mut workers = BTreeMap::new();
        let mut arms = Vec::new();
        for (tag, arm) in source_arms {
            let arm = match arm {
                action::Arm::Append { callee, plan, row } => Arm::Append(plan, row, callee),
                action::Arm::ById(id) => {
                    let wrapper = graph.get(id)?;
                    let worker = private_callee(&graph, wrapper)?.def_id;
                    if let std::collections::btree_map::Entry::Vacant(slot) = workers.entry(worker)
                    {
                        let checked = change::change(source, worker)?;
                        if checked.model != model {
                            return Err("text dispatch receiver identity mismatch".into());
                        }
                        slot.insert(checked);
                    }
                    let change = &workers[&worker];
                    let w = change::wrapper(source, id, change, false)
                        .or_else(|_| change::wrapper(source, id, change, true))?;
                    Arm::Search(worker, w)
                }
                action::Arm::Set {
                    callee,
                    field,
                    nominal,
                    tags,
                } => Arm::Set {
                    callee,
                    field,
                    nominal,
                    tags,
                },
            };
            arms.push((tag, arm));
        }
        Ok(Self {
            selector,
            model,
            workers,
            arms,
        })
    }

    pub(super) fn lower(
        &self,
        entry: c::FunctionId,
        unit: &mut LoweredLlbc<'_>,
    ) -> Result<c::Function> {
        let model = unit.records.ids[&self.model];
        let receiver = crate::external_core::drain_root_type(model);
        let mut effects = Effects {
            function: entry,
            capabilities: &mut unit.capabilities,
            abi: unit
                .targets
                .external
                .as_mut()
                .ok_or("missing dispatch authority")?,
        };
        effects.abi.roots.push(entry);
        let mut targets = BTreeMap::new();
        for (&id, worker) in &self.workers {
            effects.function = c::FunctionId(unit.functions.len());
            unit.functions.push(indexed_removal::lower_change(
                worker,
                &unit.records.ids,
                U32,
                &mut effects,
            )?);
            targets.insert(id, effects.function);
        }
        let mut choices = vec![];
        for (tag, arm) in &self.arms {
            effects.function = c::FunctionId(unit.functions.len());
            let (body, arg) = match arm {
                Arm::Append(plan, row, _) => {
                    let row = *unit.records.ids.get(row).ok_or("missing append layout")?;
                    (model_append::lower(plan, model, row, &mut effects), 3)
                }
                Arm::Search(worker, w) => (
                    indexed_removal::lower_wrapper(w, model, targets[worker], U32),
                    2,
                ),
                Arm::Set {
                    callee: _,
                    field,
                    nominal,
                    tags,
                } => {
                    let layout = unit
                        .records
                        .enums
                        .selected_layout(*nominal)
                        .ok_or("missing setter layout")?;
                    let write = effects.add(
                        "set_enum",
                        c::ExternalEffect::WriteDataField {
                            record: model,
                            field: *field,
                        },
                        &[receiver, c::Type::Enum(layout)],
                        c::Type::Unit,
                    );
                    let cases = tags
                        .iter()
                        .map(|&tag| (tag, Choice::Set(layout, tag, write)))
                        .collect::<Vec<_>>();
                    (choose(&[receiver, U32], &cases), 2)
                }
            };
            unit.functions.push(body);
            choices.push((*tag, Choice::Invoke(effects.function, arg)));
        }
        Ok(choose(&[receiver, U32, U32, c::Type::Str], &choices))
    }
}

enum Choice {
    Invoke(c::FunctionId, usize),
    Set(c::EnumId, u32, c::HostCapabilityId),
}

// Each test forwards the original frame on a miss. Each hit executes
// one witnessed private call or constructs a proved enum discriminant.
fn choose(frame: &[c::Type], cases: &[(u32, Choice)]) -> c::Function {
    let mut blocks = Vec::new();
    let mut next = 0;
    for (i, (tag, choice)) in cases.iter().enumerate() {
        let base = next;
        let value = base + frame.len();
        let args = (base..value).collect::<Vec<_>>();
        blocks.push(c::Block {
            parameters: params(base, frame),
            instructions: vec![
                word(value, *tag),
                instruction(
                    value + 1,
                    c::Operation::Compare {
                        ty: U32,
                        op: c::Comparison::Equal,
                        left: c::ValueId(base + 1),
                        right: c::ValueId(value),
                    },
                ),
            ],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(value + 1),
                yes: edge(2 * i + 1, &args),
                no: edge(2 * i + 2, if i + 1 == cases.len() { &[] } else { &args }),
            },
        });
        let base = value + 2;
        let out = base + frame.len();
        let instructions = match *choice {
            Choice::Invoke(target, arg) => vec![call(out, target, &[base, base + arg])],
            Choice::Set(layout, discriminant, write) => vec![
                instruction(
                    out,
                    c::Operation::EnumConstruct {
                        layout,
                        discriminant,
                    },
                ),
                host(out + 1, write, &[base, out]),
                instruction(out + 2, c::Operation::Literal(c::Value::Bool(false))),
            ],
        };
        next = out + instructions.len();
        blocks.push(c::Block {
            parameters: params(base, frame),
            instructions,
            terminator: c::Terminator::Return(c::ValueId(next - 1)),
        });
    }
    blocks.push(c::Block {
        parameters: vec![],
        instructions: vec![instruction(
            next,
            c::Operation::Literal(c::Value::Bool(false)),
        )],
        terminator: c::Terminator::Return(c::ValueId(next)),
    });
    c::Function {
        parameters: frame.to_vec(),
        result: c::Type::Bool,
        blocks,
    }
}
