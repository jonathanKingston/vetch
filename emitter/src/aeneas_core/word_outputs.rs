//! Closed constructors only. Aeneas determines the chosen variant, field
//! order and values. Its positional slots are private to this interchange.
use super::*;
use serde_json::json;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_payload_outputs: Document<Declaration, Record<Value>>,
}

const INVALID: &str = "expected a closed scalar payload constructor";

pub(super) fn operand(v: &Value) -> bool {
    matches!(parts(v), Ok(("param" | "literal" | "boolean", [_])))
}

pub(super) fn constructor(tree: &Value, count: usize, depth: usize) -> Result<()> {
    if depth == 0 {
        return Err("payload constructor depth exceeded".into());
    }
    match parts(tree)? {
        ("branch", [test, yes, no]) => {
            match parts(test)? {
                ("param", [_]) => {}
                ("equal", [a, b])
                    if matches!(parts(a)?, ("param", [_]))
                        && matches!(parts(b)?, ("literal", [_])) => {}
                _ => return Err(INVALID.into()),
            }
            constructor(yes, count, depth - 1)?;
            constructor(no, count, depth - 1)
        }
        ("ret", [value]) => {
            let ("record", [root, slots]) = parts(value)? else {
                return Err(INVALID.into());
            };
            let slots = slots.as_array().ok_or(INVALID)?;
            if root != 0 || slots.len() != count {
                return Err(INVALID.into());
            }
            let mut active = false;
            for (i, slot) in slots.iter().enumerate() {
                match parts(slot)? {
                    ("none", [ty]) if ty == &json!({"record":i+1}) => {}
                    ("some", [payload]) if !active => {
                        let ("record", [id, args]) = parts(payload)? else {
                            return Err(INVALID.into());
                        };
                        if id != (i + 1)
                            || !args.as_array().is_some_and(|xs| xs.iter().all(operand))
                        {
                            return Err(INVALID.into());
                        }
                        active = true;
                    }
                    _ => return Err(INVALID.into()),
                }
            }
            if !active {
                return Err(INVALID.into());
            }
            Ok(())
        }
        _ => Err(INVALID.into()),
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, String, crate::compilation::Program)> {
    let Envelope {
        aeneas_payload_outputs: doc,
    } = serde_json::from_slice(input).map_err(|e| format!("Aeneas payload output: {e}"))?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let [f] = doc.functions.as_slice() else {
        return Err(INVALID.into());
    };
    if roots != std::slice::from_ref(&f.name)
        || !f
            .parameters
            .iter()
            .all(|p| matches!(p, Scalar::Named(Primitive::U32 | Primitive::Bool)))
        || !matches!(f.result, Scalar::Record { record: 0 })
    {
        return Err(INVALID.into());
    }
    let count = doc.records.len().checked_sub(1).ok_or(INVALID)?;
    constructor(&f.body, count, 33)?;
    let (nominal, program) = lower_rows(doc, roots)?;
    Ok((source, nominal, program))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reads {
    aeneas_payload_reads: Document<Declaration, Record<Value>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Maps {
    aeneas_payload_maps: Document<Declaration, Record<Value>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pairs {
    aeneas_payload_pairs: Document<Declaration, Record<Value>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ObservationMode {
    Read,
    Map,
    Pair,
}

pub(crate) fn read(
    input: &[u8],
    mode: ObservationMode,
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(
    crate::llbc::Source,
    String,
    Vec<String>,
    crate::compilation::Program,
)> {
    let mapping = mode == ObservationMode::Map;
    let pairs = mode == ObservationMode::Pair;
    let doc = if pairs {
        serde_json::from_slice::<Pairs>(input)
            .map_err(|e| format!("Aeneas payload pairs: {e}"))?
            .aeneas_payload_pairs
    } else if mapping {
        serde_json::from_slice::<Maps>(input)
            .map_err(|e| format!("Aeneas payload maps: {e}"))?
            .aeneas_payload_maps
    } else {
        serde_json::from_slice::<Reads>(input)
            .map_err(|e| format!("Aeneas payload reads: {e}"))?
            .aeneas_payload_reads
    };
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let names: Vec<_> = doc.functions.iter().map(|f| f.name.clone()).collect();
    if pairs {
        let [f] = doc.functions.as_slice() else {
            return Err("expected one binary payload reader".into());
        };
        if roots != names
            || !matches!(
                f.parameters.as_slice(),
                [Scalar::Record { record: 0 }, Scalar::Record { record: 0 }]
            )
            || !matches!(f.result, Scalar::Named(Primitive::U32))
        {
            return Err("expected one binary payload reader".into());
        }
        let (nominal, program) = lower_rows(doc, roots)?;
        return Ok((source, nominal, names, program));
    }
    if mapping && names.len() != 1 {
        return Err("expected one unary payload map".into());
    }
    if !(1..=2).contains(&names.len())
        || roots.len() != 1
        || roots.first() != names.first()
        || doc.functions.iter().any(|f| {
            !matches!(f.parameters.as_slice(), [Scalar::Record { record: 0 }])
                || if mapping {
                    !matches!(f.result, Scalar::Record { record: 0 })
                } else {
                    !matches!(f.result, Scalar::Named(Primitive::U32))
                }
        })
    {
        return Err("expected one unary payload reader and at most one helper".into());
    }
    // Only the exact public forwarding call may link a private observer.
    if names.len() == 2 && doc.functions[0].body != json!(["call", names[1], [["param", 0]]]) {
        return Err("invalid payload forwarding call".into());
    }
    let (nominal, program) = lower_rows(doc, roots)?;
    Ok((source, nominal, names, program))
}

fn lower_rows(
    doc: Document<Declaration, Record<Value>>,
    roots: &[String],
) -> Result<(String, crate::compilation::Program)> {
    lower_with_product(doc, roots, None, Features::WordOutputs)
}

pub(super) fn lower_with_product(
    doc: Document<Declaration, Record<Value>>,
    roots: &[String],
    product: Option<Record>,
    features: Features<'_>,
) -> Result<(String, crate::compilation::Program)> {
    let [outer, rows @ ..] = doc.records.as_slice() else {
        return Err(INVALID.into());
    };
    if doc.version != 1
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || !(2..=32).contains(&rows.len())
        || outer.fields.len() != rows.len()
        || rows.iter().all(|r| r.fields.is_empty())
    {
        return Err(INVALID.into());
    }
    let mut records = vec![Record {
        name: outer.name.clone(),
        fields: vec![],
    }];
    for (i, (slot, row)) in outer.fields.iter().zip(rows).enumerate() {
        if slot.ty != json!({"option":{"record":i+1}})
            || row.name != format!("{}.{}", outer.name, slot.name)
            || row.fields.len() > 16
        {
            return Err("invalid functional payload layout".into());
        }
        records[0].fields.push(Field {
            name: slot.name.clone(),
            ty: Scalar::Option {
                option: OptionPayload::Record(i + 1),
            },
        });
        let mut fields = Vec::new();
        for (j, field) in row.fields.iter().enumerate() {
            let ty = match field.ty.as_str() {
                Some("u32") => Primitive::U32,
                Some("bool") => Primitive::Bool,
                _ => return Err(INVALID.into()),
            };
            if field.name != format!("_{j}") {
                return Err("expected positional payload field".into());
            }
            fields.push(Field {
                name: field.name.clone(),
                ty: Scalar::Named(ty),
            });
        }
        records.push(Record {
            name: row.name.clone(),
            fields,
        });
    }
    if let Some(product) = product {
        records.push(product);
    }
    let nominal = outer.name.clone();
    let program = lower_scalar_document(
        Document {
            version: 1,
            functions: doc.functions,
            records,
            enums: vec![],
            hosts: vec![],
            source_target: None,
        },
        roots,
        features,
    )?;
    Ok((nominal, program))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Products {
    aeneas_payload_records: Document<Declaration, Record<Value>>,
}

pub(crate) struct ProductOutput {
    pub source: crate::llbc::Source,
    pub nominal: String,
    pub product: String,
    pub declarations: Vec<String>,
    pub program: crate::compilation::Program,
}

const OBSERVE: &str = "expected an exhaustive observation of a fresh payload field";

/// Both matches inspect the same nominal sum. The caller can only forward
/// the original field to its observer or return a word from the new row.
/// The observer can use only the u32 fields of the selected variant.
fn observation(
    caller: &Declaration,
    make: &Declaration,
    observe: &Declaration,
    rows: &[Record<Value>],
    fields: &[Field],
) -> Result<()> {
    let id = rows.len();
    if !(3..=33).contains(&id)
        || !caller
            .parameters
            .iter()
            .all(|arg| matches!(arg, Scalar::Named(Primitive::U32 | Primitive::Bool)))
        || !matches!(caller.result, Scalar::Named(Primitive::U32))
        || !matches!(observe.result, Scalar::Named(Primitive::U32))
        || !matches!(
            observe.parameters.as_slice(),
            [Scalar::Record { record: 0 }]
        )
    {
        return Err(OBSERVE.into());
    }
    let ("bind", [ty, call, mut_body]) = parts(&caller.body)? else {
        return Err(OBSERVE.into());
    };
    let ("call", [name, args]) = parts(call)? else {
        return Err(OBSERVE.into());
    };
    if *ty != json!({"record":id})
        || *name != make.name
        || !args.as_array().is_some_and(|xs| {
            xs.len() == make.parameters.len()
                && xs.iter().all(|x| matches!(parts(x), Ok(("param", [_]))))
        })
    {
        return Err(OBSERVE.into());
    }
    let index = fields
        .iter()
        .position(|f| matches!(f.ty, Scalar::Record { record: 0 }))
        .ok_or(OBSERVE)?;
    let nested = json!(["field", id, index, ["local", 0]]);
    let mut body = mut_body;
    let mut reader = &observe.body;
    for (i, row) in rows[1..].iter().enumerate() {
        let ("match_option", [test, rest, arm]) = parts(body)? else {
            return Err(OBSERVE.into());
        };
        let ("match_option", [slot, no, yes]) = parts(reader)? else {
            return Err(OBSERVE.into());
        };
        if *test != json!(["field", 0, i, nested]) || *slot != json!(["field", 0, i, ["param", 0]])
        {
            return Err(OBSERVE.into());
        }
        let fallback = fields.iter().enumerate().any(|(j, f)| {
            matches!(f.ty, Scalar::Named(Primitive::U32))
                && *arm == json!(["ret", ["field", id, j, ["local", 0]]])
        });
        if !fallback && *arm != json!(["call", observe.name, [nested]]) {
            return Err(OBSERVE.into());
        }
        let word = |x: &Value| {
            row.fields
                .iter()
                .enumerate()
                .any(|(j, f)| f.ty == "u32" && *x == json!(["field", i + 1, j, ["local", 0]]))
        };
        match parts(yes)? {
            ("ret", [x]) if word(x) || matches!(parts(x), Ok(("literal", [_]))) => {}
            ("add", [x, y]) if word(x) && word(y) => {}
            _ => return Err(OBSERVE.into()),
        }
        body = rest;
        reader = no;
    }
    if *body != json!(["panic"]) || *reader != json!(["panic"]) {
        return Err(OBSERVE.into());
    }
    Ok(())
}

/// Only a value produced by the checked scalar constructor can fill the
/// nested field. It cannot come from a borrowed input or a private slot.
pub(crate) fn product(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<ProductOutput> {
    const BAD: &str = "expected a fresh record with one scalar payload constructor";
    let Products {
        aeneas_payload_records: mut doc,
    } = serde_json::from_slice(input).map_err(|e| format!("Aeneas payload record: {e}"))?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let (root, helper, observer) = match doc.functions.as_slice() {
        [make, construct] => (make, construct, None),
        [caller, make, observe, construct] => (make, construct, Some((caller, observe))),
        _ => return Err(BAD.into()),
    };
    let layout = doc.records.pop().ok_or(BAD)?;
    let id = doc.records.len();
    if roots != std::slice::from_ref(&doc.functions[0].name)
        || root.name == helper.name
        || !matches!(root.result, Scalar::Record { record } if record == id)
        || !matches!(helper.result, Scalar::Record { record: 0 })
        || !root
            .parameters
            .iter()
            .chain(&helper.parameters)
            .all(|p| matches!(p, Scalar::Named(Primitive::U32 | Primitive::Bool)))
    {
        return Err(BAD.into());
    }
    let ("bind", [ty, call, result]) = parts(&root.body)? else {
        return Err(BAD.into());
    };
    let ("call", [name, args]) = parts(call)? else {
        return Err(BAD.into());
    };
    let ("ret", [value]) = parts(result)? else {
        return Err(BAD.into());
    };
    let ("record", [index, fields]) = parts(value)? else {
        return Err(BAD.into());
    };
    let fields = fields.as_array().ok_or(BAD)?;
    let param = |x: &Value| matches!(parts(x), Ok(("param", [_])));
    if ty != &json!({"record":0})
        || *name != helper.name
        || !args
            .as_array()
            .is_some_and(|a| a.len() == helper.parameters.len() && a.iter().all(param))
        || *index != id
        || layout.fields.len() != fields.len()
        || fields.len() > 64
    {
        return Err(BAD.into());
    }
    let mut data = Vec::new();
    let mut nested = false;
    for (field, arg) in layout.fields.into_iter().zip(fields) {
        let ty = if field.ty == json!({"record":0}) && !nested && arg == &json!(["local", 0]) {
            nested = true;
            Scalar::Record { record: 0 }
        } else if field.ty == "bool" && param(arg) {
            Scalar::Named(Primitive::Bool)
        } else if field.ty == "u32" && param(arg) {
            Scalar::Named(Primitive::U32)
        } else {
            return Err(BAD.into());
        };
        data.push(Field {
            name: field.name,
            ty,
        });
    }
    if !nested {
        return Err(BAD.into());
    }
    constructor(&helper.body, id.checked_sub(1).ok_or(BAD)?, 33)?;
    if let Some((caller, observe)) = observer {
        observation(caller, root, observe, &doc.records, &data)?;
    }
    let declarations = doc.functions.iter().map(|f| f.name.clone()).collect();
    let product = layout.name;
    let (nominal, program) = lower_with_product(
        doc,
        roots,
        Some(Record {
            name: product.clone(),
            fields: data,
        }),
        Features::WordOutputs,
    )?;
    Ok(ProductOutput {
        source,
        nominal,
        product,
        declarations,
        program,
    })
}
