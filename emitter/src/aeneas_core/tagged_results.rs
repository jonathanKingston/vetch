//! A checked, flat error enum alongside a two-word success record.
//! The functional tree supplies every expression and branch. Charon is
//! retained for declaration identity and the erased Rust payload labels.
use super::*;
use serde_json::json;
const INVALID: &str = "expected a closed tagged Result traversal";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_tagged_results: Document<Declaration<Value>, Record<Value>>,
}

pub(crate) struct Checked {
    pub source: crate::llbc::Source,
    pub program: crate::compilation::Program,
    pub names: Vec<String>,
    pub error: String,
    pub product: String,
}

fn side(ty: &Value) -> Result<c::Type> {
    match serde_json::from_value(ty.clone()).map_err(|_| INVALID)? {
        s @ (Scalar::Named(Primitive::Unit | Primitive::U32) | Scalar::Record { .. }) => {
            Ok(s.core())
        }
        _ => Err(INVALID.into()),
    }
}

fn layout(ok: c::Type, err: c::Type) -> Result<c::ResultType> {
    if err != c::Type::Record(c::RecordId(0))
        || !matches!(
            ok,
            c::Type::Unit | c::Type::UInt(c::UInt::U32) | c::Type::Record(c::RecordId(1..))
        )
    {
        return Err(INVALID.into());
    }
    Ok(c::ResultType::new(
        scalar_results::payload(ok)?,
        scalar_results::payload(err)?,
    ))
}

pub(super) fn result(ty: &Value) -> Result<c::ResultType> {
    let Some([ok, err]) = ty
        .get("result")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
    else {
        return Err(INVALID.into());
    };
    if ty.as_object().is_none_or(|o| o.len() != 1) {
        return Err(INVALID.into());
    }
    layout(side(ok)?, side(err)?)
}

pub(super) fn constructor(
    tag: &str,
    other: &Value,
    ty: c::Type,
) -> Result<(c::ResultType, c::ResultArm)> {
    let other = side(other)?;
    if tag == "result_ok" {
        Ok((layout(ty, other)?, c::ResultArm::Ok))
    } else {
        Ok((layout(other, ty)?, c::ResultArm::Err))
    }
}

fn leaf(v: &Value) -> bool {
    matches!(
        parts(v),
        Ok(("local" | "param" | "literal" | "boolean", [_]) | ("unit", []))
    )
}
fn word(v: &Value) -> bool {
    leaf(v) || matches!(parts(v),Ok(("field",[_,_,x])) if leaf(x))
}
fn operation(v: &Value) -> bool {
    matches!(parts(v),Ok(("add"|"sub",[a,b])) if word(a)&&word(b))
}
fn predicate(v: &Value) -> bool {
    leaf(v)
        || matches!(parts(v),Ok(("equal"|"less"|"greater"|"less_equal"|"greater_equal"|"different",[a,b])) if word(a)&&word(b))
}

// Only the selected alternative receives a new local. A forged slot,
// omitted variant or false fallthrough must fail before Core construction.
fn observe(mut tree: &Value, count: usize) -> Result<()> {
    for i in 0..count {
        let ("match_option", [field, next, arm]) = parts(tree)? else {
            return Err(INVALID.into());
        };
        if field != &json!(["field", 0, i, ["local", 1]])
            || !(operation(arm) || matches!(parts(arm)?,("ret",[v]) if word(v)))
        {
            return Err(INVALID.into());
        }
        tree = next;
    }
    if tree != &json!(["panic"]) {
        return Err(INVALID.into());
    }
    Ok(())
}

fn plain(tree: &Value, depth: usize) -> Result<()> {
    match parts(tree)? {
        ("ret", [v]) if word(v) => Ok(()),
        ("branch", [test, yes, no]) if depth > 0 && predicate(test) => {
            plain(yes, depth - 1)?;
            plain(no, depth - 1)
        }
        _ if operation(tree) => Ok(()),
        _ => Err(INVALID.into()),
    }
}

fn call(value: &Value) -> bool {
    matches!(parts(value),Ok(("call",[Value::String(_), Value::Array(args)])) if args.iter().all(word))
}

// A Rust ? consumes the immediately preceding call exactly once. In
// particular, the Err payload is the new local, never a prior capture.
fn body(tree: &Value, success: &Value, count: usize, slot: usize, depth: usize) -> Result<()> {
    if depth == 0 {
        return Err(INVALID.into());
    }
    match parts(tree)? {
        ("branch", [test, yes, no]) if predicate(test) => {
            body(yes, success, count, slot, depth - 1)?;
            body(no, success, count, slot, depth - 1)
        }
        ("bind", [ty, rhs, next]) if ty == "u32" && operation(rhs) => {
            body(next, success, count, slot + 1, depth - 1)
        }
        ("bind", [ty, rhs, next]) if call(rhs) => {
            result(ty)?;
            let ("match_result", [v, ok, err]) = parts(next)? else {
                return Err(INVALID.into());
            };
            if v != &json!(["local", slot])
                || err != &json!(["ret", ["result_err", success, ["local", slot + 1]]])
            {
                return Err(INVALID.into());
            }
            body(ok, success, count, slot + 2, depth - 1)
        }
        ("ret", [v]) => match parts(v)? {
            ("result_ok", [error, x])
                if error == &json!({"record":0})
                    && (word(x)
                        || matches!(parts(x)?, ("record", [id, Value::Array(args)])
                            if id == count + 1 && args.len() == 2 && args.iter().all(word))) =>
            {
                Ok(())
            }
            ("result_err", [other, x]) if other == success => {
                word_outputs::constructor(&json!(["ret", x]), count, 1)
            }
            _ => Err(INVALID.into()),
        },
        _ => Err(INVALID.into()),
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Checked> {
    let Envelope {
        aeneas_tagged_results: mut doc,
    } = serde_json::from_slice(input).map_err(|e| format!("Aeneas tagged Results: {e}"))?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let row = doc.records.pop().ok_or(INVALID)?;
    if row.fields.len() != 2
        || row.fields.iter().any(|f| f.ty != "u32")
        || doc.functions.len() > 32
        || roots.is_empty()
    {
        return Err(INVALID.into());
    }
    let product = row.name;
    let pair = Record {
        name: product.clone(),
        fields: row
            .fields
            .into_iter()
            .map(|f| Field {
                name: f.name,
                ty: Scalar::Named(Primitive::U32),
            })
            .collect(),
    };
    let count = doc.records.first().ok_or(INVALID)?.fields.len();
    if !(2..=32).contains(&count) {
        return Err(INVALID.into());
    }
    let mut functions = Vec::new();
    let mut names = Vec::new();
    let mut record_call = false;
    for f in doc.functions {
        if !f
            .parameters
            .iter()
            .all(|t| matches!(t, Scalar::Named(Primitive::U32 | Primitive::Bool)))
        {
            return Err(INVALID.into());
        }
        let output = if f.result == "u32" {
            let ("bind", [ty, rhs, next]) = parts(&f.body)? else {
                return Err(INVALID.into());
            };
            let ("match_result", [v, ok, err]) = parts(next)? else {
                return Err(INVALID.into());
            };
            if !call(rhs)
                || ty != &json!({"result":[{"record":count+1},{"record":0}]})
                || v != &json!(["local", 0])
            {
                return Err(INVALID.into());
            }
            plain(ok, 32)?;
            observe(err, count)?;
            Scalar::Named(Primitive::U32)
        } else {
            let ty = result(&f.result)?;
            let success = &f.result["result"][0];
            if let c::Type::Record(id) = ty.payload(c::ResultArm::Ok) {
                if id.0 != count + 1 {
                    return Err(INVALID.into());
                }
                record_call = true;
            }
            body(&f.body, success, count, 0, 32)?;
            Scalar::DataResult(ty)
        };
        names.push(f.name.clone());
        functions.push(Declaration {
            name: f.name,
            parameters: f.parameters,
            result: output,
            body: f.body,
        });
    }
    if !record_call {
        return Err(INVALID.into());
    }
    let (error, program) = word_outputs::lower_with_product(
        Document {
            version: doc.version,
            functions,
            records: doc.records,
            enums: doc.enums,
            hosts: doc.hosts,
            source_target: None,
        },
        roots,
        Some(pair),
        Features::TaggedResults,
    )?;
    Ok(Checked {
        source,
        program,
        names,
        error,
        product,
    })
}
