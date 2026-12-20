//! Nested sum constructors. Each sum owns a contiguous range of private
//! rows. A child comes from a scalar helper, never a public record argument.
use super::*;
use serde_json::json;

const BAD: &str = "expected a closed nested payload constructor";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_nested_payloads: Document<Declaration, Record<Value>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadEnvelope {
    aeneas_nested_reads: Document<Declaration, Record<Value>>,
}

pub(crate) struct Output {
    pub source: crate::llbc::Source,
    pub names: Vec<String>,
    pub sums: BTreeMap<String, c::RecordId>,
    pub program: crate::compilation::Program,
}

fn layouts(input: &[Record<Value>]) -> Result<(Vec<Record>, BTreeMap<String, c::RecordId>)> {
    let mut records = Vec::new();
    let mut sums = BTreeMap::new();
    let mut children = std::collections::BTreeSet::new();
    while let Some(sum) = input.get(records.len()) {
        let base = records.len();
        if !(2..=32).contains(&sum.fields.len())
            || sums.insert(sum.name.clone(), c::RecordId(base)).is_some()
            || (base != 0 && !children.remove(&base))
        {
            return Err(BAD.into());
        }
        let mut fields = vec![];
        let mut rows = vec![];
        for (i, slot) in sum.fields.iter().enumerate() {
            let id = base + i + 1;
            let row = input.get(id).ok_or(BAD)?;
            if slot.ty != json!({"option":{"record":id}})
                || row.name != format!("{}.{}", sum.name, slot.name)
                || row.fields.len() > 16
            {
                return Err(BAD.into());
            }
            fields.push(Field {
                name: slot.name.clone(),
                ty: Scalar::Option {
                    option: OptionPayload::Record(id),
                },
            });
            let mut payload = vec![];
            for (j, field) in row.fields.iter().enumerate() {
                if field.name != format!("_{j}") {
                    return Err(BAD.into());
                }
                let ty = serde_json::from_value(field.ty.clone()).map_err(|_| BAD)?;
                match ty {
                    Scalar::Named(Primitive::U32 | Primitive::Bool) => {}
                    Scalar::Record { record } if base == 0 && record > sum.fields.len() => {
                        children.insert(record);
                    }
                    _ => return Err(BAD.into()),
                }
                payload.push(Field {
                    name: field.name.clone(),
                    ty,
                });
            }
            rows.push(Record {
                name: row.name.clone(),
                fields: payload,
            });
        }
        records.push(Record {
            name: sum.name.clone(),
            fields,
        });
        records.extend(rows);
    }
    if sums.len() < 2 || !children.is_empty() {
        return Err(BAD.into());
    }
    Ok((records, sums))
}

fn constructor(tree: &Value, base: usize, records: &[Record], depth: usize) -> Result<()> {
    if depth == 0 {
        return Err(BAD.into());
    }
    let (binding, result) = match parts(tree)? {
        ("branch", [test, yes, no]) => {
            match parts(test)? {
                ("param", [_]) => {}
                ("equal", [a, b])
                    if matches!(parts(a)?, ("param", [_]))
                        && matches!(parts(b)?, ("literal", [_])) => {}
                _ => return Err(BAD.into()),
            }
            constructor(yes, base, records, depth - 1)?;
            return constructor(no, base, records, depth - 1);
        }
        ("bind", [ty, call, rest]) if base == 0 => {
            let ("call", [_, args]) = parts(call)? else {
                return Err(BAD.into());
            };
            if !args
                .as_array()
                .is_some_and(|xs| xs.iter().all(super::word_outputs::operand))
            {
                return Err(BAD.into());
            }
            (Some(ty), rest)
        }
        ("ret", [_]) => (None, tree),
        _ => return Err(BAD.into()),
    };
    let ("ret", [value]) = parts(result)? else {
        return Err(BAD.into());
    };
    let ("record", [tag, slots]) = parts(value)? else {
        return Err(BAD.into());
    };
    let slots = slots.as_array().ok_or(BAD)?;
    if tag != base || slots.len() != records.get(base).ok_or(BAD)?.fields.len() {
        return Err(BAD.into());
    }
    let mut used = false;
    let mut active = false;
    for (i, slot) in slots.iter().enumerate() {
        let id = base + i + 1;
        match parts(slot)? {
            ("none", [ty]) if ty == &json!({"record":id}) => {}
            ("some", [v]) if !active => {
                let ("record", [row, args]) = parts(v)? else {
                    return Err(BAD.into());
                };
                let fields = &records.get(id).ok_or(BAD)?.fields;
                let args = args.as_array().ok_or(BAD)?;
                if row != id || fields.len() != args.len() {
                    return Err(BAD.into());
                }
                for (arg, field) in args.iter().zip(fields) {
                    match field.ty {
                        Scalar::Record { record }
                            if !used
                                && binding == Some(&json!({"record":record}))
                                && arg == &json!(["local", 0]) =>
                        {
                            used = true
                        }
                        Scalar::Named(_) if super::word_outputs::operand(arg) => {}
                        _ => return Err(BAD.into()),
                    }
                }
                active = true;
            }
            _ => return Err(BAD.into()),
        }
    }
    if !active || used != binding.is_some() {
        return Err(BAD.into());
    }
    Ok(())
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Output> {
    let Envelope {
        aeneas_nested_payloads: doc,
    } = serde_json::from_slice(input).map_err(|_| BAD)?;
    lower_sum(doc, roots, artifacts, false)
}

pub(crate) fn read(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Output> {
    let ReadEnvelope {
        aeneas_nested_reads: doc,
    } = serde_json::from_slice(input).map_err(|_| BAD)?;
    lower_sum(doc, roots, artifacts, true)
}

fn lower_sum(
    doc: Document<Declaration, Record<Value>>,
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
    read: bool,
) -> Result<Output> {
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    if doc.version != 1
        || !(2..=256).contains(&doc.functions.len())
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.records.len() > 256
        || roots != std::slice::from_ref(&doc.functions[0].name)
    {
        return Err(BAD.into());
    }
    let (records, sums) = layouts(&doc.records)?;
    if read {
        if doc.functions.len() != 2 {
            return Err(BAD.into());
        }
        for (i, f) in doc.functions.iter().enumerate() {
            let [Scalar::Record { record }] = f.parameters.as_slice() else {
                return Err(BAD.into());
            };
            if (i == 0) != (*record == 0)
                || !sums.values().any(|id| id.0 == *record)
                || !matches!(f.result, Scalar::Named(Primitive::U32))
            {
                return Err(BAD.into());
            }
        }
    } else {
        for (i, f) in doc.functions.iter().enumerate() {
            let Scalar::Record { record } = f.result else {
                return Err(BAD.into());
            };
            if (i == 0) != (record == 0)
                || !sums.values().any(|id| id.0 == record)
                || !f
                    .parameters
                    .iter()
                    .all(|p| matches!(p, Scalar::Named(Primitive::U32 | Primitive::Bool)))
            {
                return Err(BAD.into());
            }
            constructor(&f.body, record, &records, 33)?;
        }
    }
    let doc = Document {
        version: 1,
        functions: doc.functions,
        records,
        enums: vec![],
        hosts: vec![],
        source_target: None,
    };
    let (program, ids) = lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::WordOutputs,
        None,
    )?;
    let names = doc
        .functions
        .into_iter()
        .map(|f| f.name)
        .collect::<Vec<_>>();
    if names.len() != ids.len()
        || names
            .iter()
            .enumerate()
            .any(|(i, n)| ids.get(n) != Some(&c::FunctionId(i)))
    {
        return Err(BAD.into());
    }
    Ok(Output {
        source,
        names,
        sums,
        program,
    })
}
