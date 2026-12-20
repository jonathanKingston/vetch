//! Rust Result data constructed directly or after checked word arithmetic.
//! The effect of arithmetic failure is distinct from returning an Err.
use super::*;
use serde_json::json;

const INVALID: &str = "expected a direct or arithmetic scalar Rust Result";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_scalar_results: Arithmetic,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Arithmetic {
    version: u32,
    #[serde(default, deserialize_with = "error_record")]
    records: Option<Record>,
    functions: Vec<Declaration<Output, String>>,
}

// Absence is the original scalar envelope. An explicit null, an empty
// list or any second layout cannot stand in for the source error type.
fn error_record<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> std::result::Result<Option<Record>, D::Error> {
    let [record] = <[Record; 1]>::deserialize(d)?;
    Ok(Some(record))
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Output {
    Data { result: [String; 2] },
    Nested { result: (Inner, String) },
    Converted { result: (String, ErrorType) },
    Error(ErrorType),
    Scalar(String),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inner {
    result: [String; 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ErrorType {
    record: usize,
}

// Allocate the private Result layout after any nominal source record.
#[derive(Clone, Copy)]
pub(super) struct InnerPack {
    function: c::FunctionId,
    record: c::RecordId,
}

pub(crate) fn inner_layout() -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
        c::ResultPayload::Value(c::OptionPayload::Bool),
    )
}

fn nested_layout(record: c::RecordId) -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::Record(record)),
        c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
    )
}

fn leaf(ty: &str) -> Result<Primitive> {
    match ty {
        "u32" => Ok(Primitive::U32),
        "bool" => Ok(Primitive::Bool),
        "unit" => Ok(Primitive::Unit),
        _ => Err(INVALID.into()),
    }
}

pub(super) fn payload(ty: c::Type) -> Result<c::ResultPayload> {
    let p = c::OptionPayload::of(ty).ok_or(INVALID)?;
    Ok(c::ResultPayload::Value(p))
}

// The opposite type is present even for an uninhabited arm in the source.
// Check it independently, then require the constructed layout to agree with
// the declared return type in Core validation.
pub(super) fn constructor(
    tag: &str,
    other: &Value,
    ty: c::Type,
    pack: Option<InnerPack>,
) -> Result<(c::ResultType, c::ResultArm, Option<c::FunctionId>)> {
    if let c::Type::Result(inner) = ty {
        if tag != "result_ok" || other != "u32" || inner != inner_layout() {
            return Err(INVALID.into());
        }
        let pack = pack.ok_or(INVALID)?;
        return Ok((
            nested_layout(pack.record),
            c::ResultArm::Ok,
            Some(pack.function),
        ));
    }
    if tag == "result_err" && *other == json!({"result":["u32","bool"]}) {
        if pack.is_none() || ty != c::Type::UInt(c::UInt::U32) {
            return Err(INVALID.into());
        }
        return Ok((
            nested_layout(pack.ok_or(INVALID)?.record),
            c::ResultArm::Err,
            None,
        ));
    }
    if tag == "result_ok" && *other == json!({"record":0}) && ty == c::Type::UInt(c::UInt::U32) {
        return Ok((converted_layout(), c::ResultArm::Ok, None));
    }
    let opposite = payload(leaf(other.as_str().ok_or(INVALID)?)?.core())?;
    let value = payload(ty)?;
    match tag {
        "result_ok" => Ok((c::ResultType::new(value, opposite), c::ResultArm::Ok, None)),
        "result_err" => Ok((c::ResultType::new(opposite, value), c::ResultArm::Err, None)),
        _ => Err(INVALID.into()),
    }
}

fn direct(tree: &Value, output: &[String; 2], parameters: &[String]) -> Result<()> {
    let ("ret", [data]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let (tag, [other, value]) = parts(data)? else {
        return Err(INVALID.into());
    };
    let arm = match tag {
        "result_ok" => 0,
        "result_err" => 1,
        _ => return Err(INVALID.into()),
    };
    let ty = match parts(value)? {
        ("unit", []) => "unit",
        ("literal", [n]) if n.as_u64().is_some_and(|i| u32::try_from(i).is_ok()) => "u32",
        ("boolean", [b]) if b.is_boolean() => "bool",
        ("param", [n]) => {
            let index = usize::try_from(n.as_u64().ok_or(INVALID)?).map_err(|_| INVALID)?;
            parameters.get(index).ok_or(INVALID)?.as_str()
        }
        _ => return Err(INVALID.into()),
    };
    if other != &output[1 - arm] || ty != output[arm] {
        return Err(INVALID.into());
    }
    Ok(())
}

fn operand(v: &Value, arity: usize) -> Result<()> {
    let ("param", [n]) = parts(v)? else {
        return Err(INVALID.into());
    };
    if n.as_u64().is_some_and(|i| i < arity as u64) {
        Ok(())
    } else {
        Err(INVALID.into())
    }
}

fn arm(tree: &Value, arity: usize) -> Result<()> {
    let ("bind", [ty, operation, tail]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let ("add" | "sub", [a, b]) = parts(operation)? else {
        return Err(INVALID.into());
    };
    let ("ret", [data]) = parts(tail)? else {
        return Err(INVALID.into());
    };
    let ("result_ok" | "result_err", [other, value]) = parts(data)? else {
        return Err(INVALID.into());
    };
    if ty != "u32" || other != "u32" || *value != json!(["local", 0]) {
        return Err(INVALID.into());
    }
    operand(a, arity)?;
    operand(b, arity)
}

/// Only the selected arm may inspect a private word Result payload.
pub(super) fn word_result() -> c::ResultType {
    let word = c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32));
    c::ResultType::new(word, word)
}

fn literal(v: &Value) -> bool {
    matches!(parts(v), Ok(("literal", [n])) if n.as_u64().is_some_and(|i| u32::try_from(i).is_ok()))
}

struct ResultStep<'a> {
    callee: &'a str,
    args: &'a [Value],
    ok: &'a Value,
    err: &'a Value,
}

fn step(tree: &Value, slot: usize) -> Result<ResultStep<'_>> {
    let ("bind", [ty, call, arms]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let ("call", [callee, args]) = parts(call)? else {
        return Err(INVALID.into());
    };
    let ("match_result", [subject, ok, err]) = parts(arms)? else {
        return Err(INVALID.into());
    };
    if *ty != json!({"result":["u32","u32"]}) || *subject != json!(["local", slot]) {
        return Err(INVALID.into());
    }
    Ok(ResultStep {
        callee: callee.as_str().ok_or(INVALID)?,
        args: args.as_array().ok_or(INVALID)?,
        ok,
        err,
    })
}

// Only parameters and earlier successful payloads can be read as words.
// Each immediate match introduces two locals, the opaque Result, then
// its selected payload. Neither local survives a failed continuation.
fn chain(mut tree: &Value, arity: usize) -> Result<Vec<&str>> {
    let mut callees = Vec::new();
    for i in 0usize..=8 {
        let slot = i * 2;
        let word = |v: &Value| match parts(v) {
            Ok(("local", [j])) => j.as_u64().is_some_and(|j| j < slot as u64 && j % 2 == 1),
            _ => operand(v, arity).is_ok(),
        };
        if let ("bind", [ty, op, tail]) = parts(tree)?
            && let ("add" | "sub", [a, b]) = parts(op)?
        {
            if i == 0
                || ty != "u32"
                || !word(a)
                || !word(b)
                || *tail != json!(["ret", ["result_ok", "u32", ["local", slot]]])
            {
                return Err(INVALID.into());
            }
            return Ok(callees);
        }
        let ResultStep {
            callee,
            args,
            ok,
            err,
        } = step(tree, slot)?;
        if args.len() != 2
            || !args.iter().all(word)
            || *err != json!(["ret", ["result_err", "u32", ["local", slot + 1]]])
        {
            return Err(INVALID.into());
        }
        callees.push(callee);
        tree = ok;
    }
    Err(INVALID.into())
}

fn observer(f: &Declaration) -> Result<&str> {
    let ResultStep {
        callee,
        args,
        ok,
        err,
    } = step(&f.body, 0)?;
    let ("branch", [test, yes, no]) = parts(ok)? else {
        return Err(INVALID.into());
    };
    let ("equal", [compared, tag]) = parts(test)? else {
        return Err(INVALID.into());
    };
    let ("ret", [replacement]) = parts(yes)? else {
        return Err(INVALID.into());
    };
    let ("add", [base, increment]) = parts(err)? else {
        return Err(INVALID.into());
    };
    let word = c::Type::UInt(c::UInt::U32);
    let value = json!(["local", 1]);
    if f.result.core() != word
        || f.parameters.iter().map(|p| p.core()).ne([word, word])
        || args != [json!(["param", 0]), json!(["param", 1])]
        || *compared != value
        || *no != json!(["ret", value])
        || *base != value
        || !literal(tag)
        || !literal(replacement)
        || !literal(increment)
    {
        return Err(INVALID.into());
    }
    Ok(callee)
}

// The outer Err carries the *original* word. Only the Continue
// branch may wrap a comparison result in the second Result.
fn nested(tree: &Value) -> Result<&str> {
    let ResultStep {
        callee,
        args,
        ok,
        err,
    } = step(tree, 0)?;
    let ("branch", [test, yes, no]) = parts(ok)? else {
        return Err(INVALID.into());
    };
    let ("equal", [value, tag]) = parts(test)? else {
        return Err(INVALID.into());
    };
    let ("ret", [outer]) = parts(yes)? else {
        return Err(INVALID.into());
    };
    let ("result_ok", [error, inner]) = parts(outer)? else {
        return Err(INVALID.into());
    };
    let ("result_err", [success, flag]) = parts(inner)? else {
        return Err(INVALID.into());
    };
    if args != [json!(["param", 0]), json!(["param", 1])]
        || *value != json!(["local", 1])
        || !literal(tag)
        || error != "u32"
        || success != "u32"
        || !matches!(parts(flag)?, ("boolean", [b]) if b.is_boolean())
        || *no
            != json!([
                "ret",
                ["result_ok", "u32", ["result_ok", "bool", ["local", 1]]]
            ])
        || *err != json!(["ret",["result_err",{"result":["u32","bool"]},["local",1]]])
    {
        return Err(INVALID.into());
    }
    Ok(callee)
}

fn converted_layout() -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
        c::ResultPayload::Value(c::OptionPayload::Record(c::RecordId(0))),
    )
}

// The call belongs to the Err arm, after the producer. It reads exactly
// that arm's payload, and its successful return is the only error value.
fn conversion_roles(tree: &Value) -> Result<(&str, &str)> {
    let ResultStep {
        callee,
        args,
        ok,
        err,
    } = step(tree, 0)?;
    let ("bind", [layout, call, tail]) = parts(err)? else {
        return Err(INVALID.into());
    };
    let ("call", [converter, input]) = parts(call)? else {
        return Err(INVALID.into());
    };
    if args != [json!(["param", 0]), json!(["param", 1])]
        || *ok != json!(["ret",["result_ok",{"record":0},["local",1]]])
        || *layout != json!({"record":0})
        || *input != json!([["local", 1]])
        || *tail != json!(["ret", ["result_err", "u32", ["local", 2]]])
    {
        return Err(INVALID.into());
    }
    Ok((callee, converter.as_str().ok_or(INVALID)?))
}

// Mirror the pinned Aeneas dictionary path: the implementation is
// a member of the particular nominal error's instance namespace.
fn conversion_owner(record: &str, converter: &str) -> bool {
    let Some((instance, _)) = converter.rsplit_once('.') else {
        return false;
    };
    let Some((owner, _)) = instance.rsplit_once('.') else {
        return false;
    };
    owner.strip_suffix(".Insts") == Some(record)
        && converter.split('.').all(|s| {
            !s.is_empty()
                && !s.as_bytes()[0].is_ascii_digit()
                && s.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
        })
}

fn checked_conversion(body: &Value) -> Result<()> {
    let ("bind", [ty, add, tail]) = parts(body)? else {
        return Err(INVALID.into());
    };
    let ("add", [input, offset]) = parts(add)? else {
        return Err(INVALID.into());
    };
    if ty != "u32"
        || *input != json!(["param", 0])
        || !literal(offset)
        || *tail != json!(["ret", ["record", 0, [["local", 0]]]])
    {
        return Err(INVALID.into());
    }
    Ok(())
}

pub(crate) struct Lowered {
    pub(crate) records: Vec<c::RecordLayout>,
    pub(crate) inner_pack: Option<c::FunctionId>,
    pub(crate) functions: Vec<c::Function>,
    pub(crate) observers: BTreeSet<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bound {
    aeneas_bound_scalar_results: BoundArithmetic,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BoundArithmetic {
    version: u32,
    source_target: source_provenance::SourceTarget,
    #[serde(default, deserialize_with = "error_record")]
    records: Option<Record>,
    functions: Vec<Declaration<Output, String>>,
}

pub(crate) struct Checked {
    pub source: crate::llbc::Source,
    pub product: Option<String>,
    pub program: Lowered,
}

pub(crate) fn bound(
    input: &[u8],
    roots: &[String],
    artifacts: &SourceArtifacts,
) -> Result<Checked> {
    let doc = serde_json::from_slice::<Bound>(input)
        .map_err(|_| INVALID)?
        .aeneas_bound_scalar_results;
    let source = source_provenance::bound_source(Some(&doc.source_target), Some(artifacts))?;
    let product = doc.records.as_ref().map(|row| row.name.clone());
    let program = arithmetic(
        Arithmetic {
            version: doc.version,
            records: doc.records,
            functions: doc.functions,
        },
        roots,
    )?;
    Ok(Checked {
        source,
        product,
        program,
    })
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<Lowered> {
    let doc = serde_json::from_slice::<Envelope>(input)
        .map_err(|_| INVALID)?
        .aeneas_scalar_results;
    arithmetic(doc, roots)
}
fn arithmetic(doc: Arithmetic, roots: &[String]) -> Result<Lowered> {
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.len() > 256
        || doc
            .functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
    {
        return Err(INVALID.into());
    }
    let records: Vec<_> = doc.records.into_iter().collect();
    if let Some(layout) = records.first() {
        let [field] = layout.fields.as_slice() else {
            return Err(INVALID.into());
        };
        if !matches!(field.ty, Scalar::Named(Primitive::U32)) {
            return Err(INVALID.into());
        }
    }
    let mut functions = vec![];
    let mut has_result = false;
    let mut inner_pack = None;
    let pack = InnerPack {
        function: c::FunctionId(doc.functions.len()),
        record: c::RecordId(records.len()),
    };
    let mut observers = BTreeSet::new();
    // Match the resolver's root-first traversal. A trailing declaration
    // must be a producer reached from a checked observer.
    let mut order = roots.to_vec();
    let mut producers = BTreeSet::new();
    let mut direct_producers = BTreeSet::new();
    let mut converters = BTreeSet::new();
    let mut checked_converters = BTreeSet::new();
    let mut register = |name: &str, roles: &mut BTreeSet<String>| {
        let name = name.to_owned();
        if !order.contains(&name) {
            order.push(name.clone());
        }
        roles.insert(name);
    };
    for f in doc.functions {
        let parameters = f
            .parameters
            .iter()
            .map(|t| leaf(t).map(Scalar::Named))
            .collect::<Result<_>>()?;
        let output = match f.result {
            Output::Data { ref result } => result,
            Output::Converted {
                result: (ok, error),
            } => {
                let row = records.first().ok_or(INVALID)?;
                if functions.len() >= roots.len()
                    || f.parameters != ["u32", "u32"]
                    || ok != "u32"
                    || error.record != 0
                {
                    return Err(INVALID.into());
                }
                let (producer, converter) = conversion_roles(&f.body)?;
                if !conversion_owner(&row.name, converter) {
                    return Err(INVALID.into());
                }
                register(producer, &mut producers);
                register(converter, &mut converters);
                functions.push(Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::DataResult(converted_layout()),
                    body: f.body,
                });
                continue;
            }
            Output::Error(error) => {
                if functions.len() < roots.len()
                    || f.parameters != ["u32"]
                    || error.record != 0
                    || !converters.contains(&f.name)
                {
                    return Err(INVALID.into());
                }
                checked_conversion(&f.body)?;
                checked_converters.insert(f.name.clone());
                functions.push(Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::Record { record: 0 },
                    body: f.body,
                });
                continue;
            }
            Output::Nested { result: (ok, err) } => {
                if functions.len() >= roots.len()
                    || f.parameters != ["u32", "u32"]
                    || ok.result != ["u32", "bool"]
                    || err != "u32"
                {
                    return Err(INVALID.into());
                }
                register(nested(&f.body)?, &mut producers);
                inner_pack = Some(pack);
                functions.push(Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::DataResult(nested_layout(pack.record)),
                    body: f.body,
                });
                continue;
            }
            Output::Scalar(ref ty) => {
                let scalar = Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::Named(leaf(ty)?),
                    body: f.body,
                };
                if functions.len() >= roots.len() {
                    return Err(INVALID.into());
                }
                if !offset::companion(&scalar) {
                    register(observer(&scalar)?, &mut producers);
                    observers.insert(functions.len());
                }
                functions.push(scalar);
                continue;
            }
        };
        has_result = true;
        let arity = f.parameters.len();
        if matches!(parts(&f.body)?, ("bind", _)) {
            if functions.len() >= roots.len()
                || f.parameters.iter().any(|ty| ty != "u32")
                || *output != ["u32", "u32"]
            {
                return Err(INVALID.into());
            }
            for name in chain(&f.body, arity)? {
                register(name, &mut producers);
            }
            functions.push(Declaration {
                name: f.name,
                parameters,
                result: Scalar::DataResult(word_result()),
                body: f.body,
            });
            continue;
        }
        let ("branch", [cond, yes, no]) = parts(&f.body)? else {
            return Err(INVALID.into());
        };
        direct_producers.insert(f.name.clone());
        match parts(cond)? {
            ("param", [n]) => {
                let flag = usize::try_from(n.as_u64().ok_or(INVALID)?).map_err(|_| INVALID)?;
                if !matches!(f.parameters.get(flag),Some(s) if s=="bool")
                    || f.parameters.iter().any(|s| s != "bool" && s != "u32")
                    || output[1] == "unit"
                {
                    return Err(INVALID.into());
                }
                direct(yes, output, &f.parameters)?;
                direct(no, output, &f.parameters)?;
            }
            ("less", [left, right]) => {
                if f.parameters.iter().any(|t| t != "u32") || *output != ["u32", "u32"] {
                    return Err(INVALID.into());
                }
                operand(left, arity)?;
                operand(right, arity)?;
                arm(yes, arity)?;
                arm(no, arity)?;
            }
            _ => return Err(INVALID.into()),
        }
        let result = c::ResultType::new(
            payload(leaf(&output[0])?.core())?,
            payload(leaf(&output[1])?.core())?,
        );
        functions.push(Declaration {
            name: f.name,
            parameters,
            result: Scalar::DataResult(result),
            body: f.body,
        });
    }
    if !has_result
        || converters.is_empty() != records.is_empty()
        || converters != checked_converters
        || !producers.is_subset(&direct_producers)
        || functions.iter().map(|f| &f.name).ne(&order)
    {
        return Err(INVALID.into());
    }
    let word = c::Type::UInt(c::UInt::U32);
    for f in &functions {
        if producers.contains(&f.name)
            && (f.result.core() != c::Type::Result(word_result())
                || f.parameters.iter().map(|p| p.core()).ne([word, word]))
        {
            return Err(INVALID.into());
        }
    }
    let doc = Document {
        version: doc.version,
        functions,
        records,
        enums: vec![],
        hosts: vec![],
        source_target: None,
    };
    let program = lower_scalar_document(doc, roots, Features::ScalarResults(inner_pack))?;
    Ok(Lowered {
        records: program.records,
        inner_pack: inner_pack.map(|p| p.function),
        functions: program.functions,
        observers,
    })
}
