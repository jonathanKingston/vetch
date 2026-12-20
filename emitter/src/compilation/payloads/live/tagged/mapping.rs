//! A unary match that constructs a new variant from its bound words.
//! Functional projections of a repeated binding are pure. Charon must
//! witness one read, reused by the constructor or checked addition.
use super::*;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Mapping {
    variant: usize,
    operands: Vec<usize>,
    add: bool,
}

pub(super) fn arm(f: &Function, b: &Block, row: Id, count: usize, source: bool) -> Result<Arm> {
    let outer = c::RecordId(if source { count } else { 0 });
    let child = |index| c::RecordId(if source { index } else { index + 1 });
    // Aeneas binds an addition before constructing the new variant.
    // It must preserve both original locals and pass the exact sum.
    let (end, continuation) = match &b.terminator {
        End::Return(_) => (b, None),
        End::Jump(edge) if !source => {
            let next = f.blocks.get(edge.target.0).ok_or(BAD)?;
            let [(arg, _), (payload, _)] = b.parameters.as_slice() else {
                return Err(BAD.into());
            };
            let [_, _, (sum, WORD)] = next.parameters.as_slice() else {
                return Err(BAD.into());
            };
            let Some(last) = b.instructions.last() else {
                return Err(BAD.into());
            };
            if payload != &row
                || edge.arguments != [*arg, row, last.result]
                || !matches!(last.operation, Op::Binary { .. })
            {
                return Err(BAD.into());
            }
            (next, Some(*sum))
        }
        _ => return Err(BAD.into()),
    };
    let End::Return(out) = end.terminator else {
        return Err(BAD.into());
    };
    let Some((last, body)) = end.instructions.split_last() else {
        return Err(BAD.into());
    };
    let Op::Record {
        record,
        fields: slots,
    } = &last.operation
    else {
        return Err(BAD.into());
    };
    if last.result != out || *record != outer || slots.len() != count {
        return Err(BAD.into());
    }

    let mut reads = vec![];
    let mut sum = None;
    let mut payload = None;
    let mut selected = None;
    let mut index = 0;
    let prefix = if continuation.is_some() {
        b.instructions.as_slice()
    } else {
        &[]
    };
    for insn in prefix.iter().chain(body) {
        let id = insn.result;
        match &insn.operation {
            Op::RecordField { record, field }
                if *record == row && sum.is_none() && payload.is_none() =>
            {
                reads.push((id, *field));
            }
            Op::Binary {
                ty: c::UInt::U32,
                op: c::Arithmetic::Add,
                overflow: c::Overflow::Checked,
                left,
                right,
            } if sum.is_none() && payload.is_none() && (source || continuation.is_some()) => {
                sum = Some((continuation.unwrap_or(id), [*left, *right]));
            }
            Op::Record { record, fields } if payload.is_none() => {
                payload = Some((id, *record, fields));
            }
            Op::OptionNone(c::OptionPayload::Record(j))
                if *j == child(index) && slots.get(index) == Some(&id) =>
            {
                index += 1;
            }
            Op::OptionSome(v) if selected.is_none() && slots.get(index) == Some(&id) => {
                let (input, j, _) = payload.ok_or(BAD)?;
                if input != *v || j != child(index) {
                    return Err(BAD.into());
                }
                selected = Some(index);
                index += 1;
            }
            _ => return Err(BAD.into()),
        }
    }
    if index != count {
        return Err(BAD.into());
    }
    let (_, _, args) = payload.ok_or(BAD)?;
    let args = match &sum {
        Some((result, operands)) if args.as_slice() == [*result] => operands.as_slice(),
        Some(_) => return Err(BAD.into()),
        None => args.as_slice(),
    };
    // Require the same read order as the result operands. A source
    // re-read cannot be collapsed, even when the field names agree.
    let mut operands = Vec::with_capacity(args.len());
    let mut seen = BTreeMap::new();
    let mut pending = reads.into_iter();
    for arg in args {
        let field = if let Some(&field) = seen.get(arg) {
            field
        } else {
            let (id, field) = pending.next().ok_or(BAD)?;
            if id != *arg || (source && operands.contains(&field)) {
                return Err(BAD.into());
            }
            seen.insert(id, field);
            field
        };
        operands.push(field);
    }
    if pending.next().is_some() {
        return Err(BAD.into());
    }
    Ok(Arm::Map(Mapping {
        variant: selected.ok_or(BAD)?,
        operands,
        add: sum.is_some(),
    }))
}

impl Mapping {
    pub(super) fn capture(&self, mut get: impl FnMut(usize) -> Id) -> Vec<Id> {
        let mut cache = BTreeMap::new();
        self.operands
            .iter()
            .map(|&i| *cache.entry(i).or_insert_with(|| get(i)))
            .collect()
    }

    pub(super) fn construct(
        &self,
        count: usize,
        mut fields: Vec<Id>,
        mut push: impl FnMut(Op) -> Id,
    ) -> Id {
        if self.add {
            fields = vec![push(Op::Binary {
                ty: c::UInt::U32,
                op: c::Arithmetic::Add,
                overflow: c::Overflow::Checked,
                left: fields[0],
                right: fields[1],
            })];
        }
        let value = push(Op::Record {
            record: c::RecordId(self.variant + 1),
            fields,
        });
        let fields = (0..count)
            .map(|index| {
                push(if index == self.variant {
                    Op::OptionSome(value)
                } else {
                    Op::OptionNone(c::OptionPayload::Record(c::RecordId(index + 1)))
                })
            })
            .collect();
        push(Op::Record {
            record: OUTER,
            fields,
        })
    }
}
