//! Each comparison forwards the original receiver and input words. The
//! checked one-field event and transparent helper introduce no independent
//! effects. Only the matched arm gets the corresponding write capability.
use super::{Effects, U32, c, edge, external_core, host, instruction, word};
use crate::scalar_core::dispatch_prefix::writes::{Input, Writes};

pub(crate) fn lower(plan: &Writes, record: c::RecordId, effects: &mut Effects<'_>) -> c::Function {
    let receiver = external_core::drain_root_type(record);
    let n = plan.arms.len();
    let mut tests = Vec::with_capacity(2 * n + 1);
    let mut bodies = Vec::with_capacity(n);
    for (i, &(tag, field, input)) in plan.arms.iter().enumerate() {
        let a = 8 * i;
        let write = effects.add(
            &format!("write_{i}"),
            c::ExternalEffect::WriteDataField { record, field },
            &[receiver, U32],
            c::Type::Unit,
        );
        let compare = instruction(
            a + 4,
            c::Operation::Compare {
                ty: U32,
                op: c::Comparison::Equal,
                left: c::ValueId(a + 1),
                right: c::ValueId(a + 3),
            },
        );
        let value = match input {
            Input::Handle => a + 2,
            Input::Literal(_) => a + 5,
        };
        let mut instructions = vec![word(a + 3, tag), compare];
        if let Input::Literal(v) = input {
            instructions.push(word(a + 5, v));
        }
        tests.push(c::Block {
            parameters: super::params(a, &[receiver, U32, U32]),
            instructions,
            terminator: c::Terminator::Branch {
                condition: c::ValueId(a + 4),
                yes: edge(n + i, &[a, value]),
                no: if i + 1 < n {
                    edge(i + 1, &[a, a + 1, a + 2])
                } else {
                    edge(2 * n, &[])
                },
            },
        });
        let result = 8 * n + i;
        bodies.push(c::Block {
            parameters: super::params(a + 6, &[receiver, U32]),
            instructions: vec![host(result, write, &[a + 6, a + 7])],
            terminator: c::Terminator::Return(c::ValueId(result)),
        });
    }
    tests.extend(bodies);
    let end = 9 * n;
    tests.push(c::Block {
        parameters: vec![],
        instructions: vec![instruction(end, c::Operation::Literal(c::Value::Unit))],
        terminator: c::Terminator::Return(c::ValueId(end)),
    });
    c::Function {
        parameters: vec![receiver, U32, U32],
        result: c::Type::Unit,
        blocks: tests,
    }
}
