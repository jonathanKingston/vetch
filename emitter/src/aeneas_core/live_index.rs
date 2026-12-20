//! Translate a closed, typed Aeneas index into the existing live word
//! schedule. No LLBC function body or private result envelope is accepted
//! as the implementation. Source artifacts bind the target and input bytes.
use super::*;
use core_ir::word_vectors::{Absent, Action, Element as Item, Offset};
use serde_json::json;
use signed_signature::SignedType;

pub(crate) mod mixed;
type IndexDocument = Document<Declaration<SignedType, Parameter>>;

const READ: &str = "expected a closed live vector read with a checked u32 selector";

// As in LLBC, constant indices are below the largest possible array
// length. Computed u32 selectors retain their full range, including MAX.
fn literal_lookup(tree: &Value, tag: &str, receiver: &Value) -> Result<u32> {
    let ("vector_index", [item, base, index]) = parts(tree)? else {
        return Err(READ.into());
    };
    if item != tag || base != receiver {
        return Err(READ.into());
    }
    literal_usize(index)
}

fn literal_usize(index: &Value) -> Result<u32> {
    let ("cast", [target, operand]) = parts(index)? else {
        return Err(READ.into());
    };
    let ("literal", [k]) = parts(operand)? else {
        return Err(READ.into());
    };
    if target != "usize" {
        return Err(READ.into());
    }
    k.as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .filter(|&n| n < u32::MAX)
        .ok_or_else(|| READ.into())
}

fn constant_action(body: &Value, tag: &str) -> Result<Action> {
    let vector = json!(["param", 0]);
    let ("bind", [ty, first, next]) = parts(body)? else {
        return Ok(Action::Read(literal_lookup(body, tag, &vector)?));
    };
    let ("bind", [other, second, result]) = parts(next)? else {
        return Err(READ.into());
    };
    if tag != "u32" || ty != tag || other != tag {
        return Err(READ.into());
    }
    let (operation, [a, b]) = parts(result)? else {
        return Err(READ.into());
    };
    if *a != json!(["local", 0]) || *b != json!(["local", 1]) {
        return Err(READ.into());
    }
    // Even equal subscripts describe two independently fallible reads.
    Ok(Action::ReadPair {
        left: literal_lookup(first, tag, &vector)?,
        right: literal_lookup(second, tag, &vector)?,
        op: match operation {
            "add" => c::Arithmetic::Add,
            "sub" => c::Arithmetic::Sub,
            _ => return Err(READ.into()),
        },
    })
}

fn element(ty: Scalar, result: Scalar) -> Result<(Item, &'static str)> {
    let Scalar::Vector {
        vector: Element::Named(element),
    } = ty
    else {
        return Err(READ.into());
    };
    match (element, result) {
        (ElementPrimitive::F64, Scalar::Named(Primitive::F64)) => Ok((Item::F64, "f64")),
        (ElementPrimitive::I32, Scalar::Named(Primitive::I32)) => Ok((Item::I32, "i32")),
        (ElementPrimitive::U32, Scalar::Named(Primitive::U32)) => Ok((Item::U32, "u32")),
        (ElementPrimitive::Bool, Scalar::Named(Primitive::Bool)) => Ok((Item::Bool, "bool")),
        _ => Err(READ.into()),
    }
}

// Only this reader admits the wrappers Option<Vec<_>> and Vec<Vec<_>>.
// Their ABIs stay distinct from an owned flat Core vector.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Payload {
    vector: String,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Parameter {
    Ordinary(SignedType),
    Optional { option: Payload },
    Nested { vector: Payload },
}

// Split the exact match into a typed absent result and a single vector
// read. In the present arm the sole binder becomes the vector parameter.
// No other free variable, operation or use of the binder can survive.
fn optional_read(
    payload: &Payload,
    result: Scalar,
    body: &Value,
) -> Result<(Scalar, Absent, Value)> {
    let ("match_option", [subject, missing, present]) = parts(body)? else {
        return Err(READ.into());
    };
    if *subject != json!(["param", 0]) {
        return Err(READ.into());
    }
    let ("ret", [fallback]) = parts(missing)? else {
        return Err(READ.into());
    };
    let (kind, absent) = match (payload.vector.as_str(), result, parts(fallback)?) {
        ("u32", Scalar::Named(Primitive::U32), ("literal", [n])) => (
            ElementPrimitive::U32,
            Absent::Word(n.as_u64().and_then(|n| u32::try_from(n).ok()).ok_or(READ)?),
        ),
        ("bool", Scalar::Named(Primitive::Bool), ("boolean", [b])) => (
            ElementPrimitive::Bool,
            Absent::Flag(b.as_bool().ok_or(READ)?),
        ),
        _ => return Err(READ.into()),
    };
    let i = literal_lookup(present, &payload.vector, &json!(["local", 0]))?;
    let vector = Scalar::Vector {
        vector: Element::Named(kind),
    };
    let read = json!([
        "vector_index",
        payload.vector,
        ["param", 0],
        ["cast", "usize", ["literal", i]]
    ]);
    Ok((vector, absent, read))
}

fn separate(decl: Declaration<SignedType, Parameter>) -> Result<(Declaration, Option<Absent>)> {
    let result = decl.result.scalar();
    let (parameters, body, absent) = match decl.parameters.as_slice() {
        [Parameter::Optional { option }] => {
            let (vector, fallback, read) = optional_read(option, result, &decl.body)?;
            (vec![vector], read, Some(fallback))
        }
        _ => {
            let params = decl
                .parameters
                .into_iter()
                .map(|p| match p {
                    Parameter::Ordinary(ty) => Ok(ty.scalar()),
                    Parameter::Optional { .. } | Parameter::Nested { .. } => Err(READ.to_string()),
                })
                .collect::<Result<Vec<_>>>()?;
            (params, decl.body, None)
        }
    };
    Ok((
        Declaration {
            name: decl.name,
            parameters,
            result,
            body,
        },
        absent,
    ))
}

fn row_read(decl: &Declaration, records: &[Record]) -> Result<LiveVector> {
    use core_ir::word_vectors::{Row, RowOp};
    let [row] = records else {
        return Err(READ.into());
    };
    let ("bind", [ty, read, body]) = parts(&decl.body)? else {
        return Err(READ.into());
    };
    let ("vector_index", [item, receiver, index]) = parts(read)? else {
        return Err(READ.into());
    };
    let ("ret", [value]) = parts(body)? else {
        return Err(READ.into());
    };
    let ("field", [owner, field, local]) = parts(value)? else {
        return Err(READ.into());
    };
    if ty != &json!({"record": 0})
        || item != ty
        || receiver != &json!(["param", 0])
        || owner != 0
        || local != &json!(["local", 0])
    {
        return Err(READ.into());
    }
    let slot = field
        .as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or(READ)?;
    let selected = row.fields.get(slot).ok_or(READ)?;
    if selected.ty.core() != decl.result.core() {
        return Err(READ.into());
    }
    let fields = row.live_fields().ok_or(READ)?;
    Ok(LiveVector {
        element: fields[slot].1,
        action: Action::Read(literal_usize(index)?),
        receiver: LiveReceiver::Row {
            nominal: row.name.clone(),
            row: Row {
                fields,
                operation: RowOp::Field(slot),
            },
        },
    })
}

fn plan(decl: &Declaration, records: &[Record]) -> Result<LiveVector> {
    match decl.parameters.as_slice() {
        [
            Scalar::Vector {
                vector: Element::Record { record: 0 },
            },
        ] => row_read(decl, records),
        [Scalar::Record { record }] => {
            let [field] = records.get(*record).ok_or(READ)?.fields.as_slice() else {
                return Err(READ.into());
            };
            let (element, tag) = element(field.ty, decl.result)?;
            let receiver = json!(["field", record, 0, ["param", 0]]);
            let index = literal_lookup(&decl.body, tag, &receiver)?;
            Ok(LiveVector {
                element,
                action: Action::Read(index),
                receiver: LiveReceiver::Field(field.name.clone()),
            })
        }
        [ty] => {
            let (element, tag) = element(*ty, decl.result)?;
            Ok(LiveVector {
                element,
                action: constant_action(&decl.body, tag)?,
                receiver: LiveReceiver::Direct,
            })
        }
        _ => {
            let (element, action) = schedule(decl)?;
            Ok(LiveVector {
                element,
                action,
                receiver: LiveReceiver::Direct,
            })
        }
    }
}

// A mixed selection has already checked the complete source header.
// Still validate the vector terms as Core before using the live schedule.
pub(super) fn direct_reads(doc: Document, roots: &[String]) -> Result<Vec<LiveVector>> {
    let actions = doc
        .functions
        .iter()
        .map(|f| plan(f, &doc.records))
        .collect::<Result<_>>()?;
    validate(doc, roots, actions)
}

fn checked_offset(body: &Value, parameter: usize) -> Result<Offset> {
    match offset::literal(body, parameter)? {
        Some((c::Arithmetic::Add, k)) => Ok(Offset::Add(k)),
        Some((c::Arithmetic::Sub, k)) => Ok(Offset::Sub(k)),
        _ => Err(READ.into()),
    }
}

fn schedule(decl: &Declaration) -> Result<(Item, Action)> {
    let [ty, Scalar::Named(Primitive::U32)] = decl.parameters.as_slice() else {
        return Err(READ.into());
    };
    let (item, tag) = element(*ty, decl.result)?;
    // The selector alone may fail before length. Check both its exact
    // operand and its single use in the widening cast.
    let (action, tail, operand, slot) = match parts(&decl.body)? {
        ("bind", [ty, offset, next]) if ty == "u32" => {
            let offset = checked_offset(offset, 1)?;
            (Action::ReadOffset(offset), next, json!(["local", 0]), 1)
        }
        _ => (Action::ReadArgument, &decl.body, json!(["param", 1]), 0),
    };
    if *tail
        != json!([
            "bind",
            "usize",
            ["ret", ["cast", "usize", operand]],
            ["vector_index", tag, ["param", 0], ["local", slot]]
        ])
    {
        return Err(READ.into());
    }
    Ok((item, action))
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Vec<LiveVector>)> {
    // Preserve the exact document for the existing strict deserializer.
    // In particular, never parse a private envelope and relabel it.
    let inner = input
        .strip_prefix(br#"{"live_aeneas_index":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(READ)?;
    let (doc, rust) = bound_document(inner, roots, source)?;
    Ok((rust, lower_reads(doc, roots)?))
}

fn bound_document(
    inner: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<(IndexDocument, crate::llbc::Source)> {
    let doc: IndexDocument =
        serde_json::from_slice(inner).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if doc.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    if doc.source_target.is_none()
        || roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > roots.len()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(READ.into());
    }
    let rust = source_provenance::bound_source(doc.source_target.as_ref(), source)?;
    Ok((doc, rust))
}

// A nested read has its own Core schedule. The selected inner vector
// must come from the first successful lookup, never a second read of
// the outer storage. The original reborrow is checked before emission.
fn nested_read(tag: &str, result: Scalar, body: &Value) -> Result<LiveVector> {
    let element = match (tag, result) {
        ("u32", Scalar::Named(Primitive::U32)) => Item::U32,
        ("bool", Scalar::Named(Primitive::Bool)) => Item::Bool,
        _ => return Err(READ.into()),
    };
    let ("bind", [ty, first, tail]) = parts(body)? else {
        return Err(READ.into());
    };
    let ("vector_index", [row, outer, i]) = parts(first)? else {
        return Err(READ.into());
    };
    let ("vector_index", [leaf, inner, j]) = parts(tail)? else {
        return Err(READ.into());
    };
    if ty != &json!({"vector":tag})
        || row != ty
        || outer != &json!(["param", 0])
        || leaf != tag
        || inner != &json!(["local", 0])
    {
        return Err(READ.into());
    }
    Ok(LiveVector {
        element,
        action: Action::Nested {
            outer: literal_usize(i)?,
            inner: literal_usize(j)?,
        },
        receiver: LiveReceiver::Direct,
    })
}

fn lower_reads(doc: IndexDocument, roots: &[String]) -> Result<Vec<LiveVector>> {
    let mut actions = Vec::with_capacity(roots.len());
    let mut functions = Vec::with_capacity(roots.len());
    let mut flat_roots = Vec::with_capacity(roots.len());
    for raw in doc.functions {
        if let [Parameter::Nested { vector }] = raw.parameters.as_slice() {
            actions.push(nested_read(&vector.vector, raw.result.scalar(), &raw.body)?);
            continue;
        }
        let (decl, absent) = separate(raw)?;
        let mut action = plan(&decl, &doc.records)?;
        if let Some(fallback) = absent {
            action.receiver = LiveReceiver::Optional(fallback);
        }
        actions.push(action);
        flat_roots.push(decl.name.clone());
        functions.push(decl);
    }
    if functions.len() != roots.len()
        && actions.iter().any(|a| {
            !matches!(a.action, Action::Nested { .. })
                && !matches!(a.receiver, LiveReceiver::Row { .. })
        })
    {
        return Err(READ.into());
    }
    if functions.is_empty() {
        return if doc.records.is_empty() {
            Ok(actions)
        } else {
            Err(READ.into())
        };
    }
    let doc = Document {
        version: doc.version,
        functions,
        records: doc.records,
        enums: doc.enums,
        hosts: doc.hosts,
        source_target: doc.source_target,
    };
    validate(doc, &flat_roots, actions)
}

// The pinned extraction leaves F64 as an implicit type variable. This
// document is separate from ordinary reads and the Rust caller must check
// the original concrete vector element and selector before publication.
pub(crate) fn lower_f64(
    input: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Vec<LiveVector>)> {
    const INVALID: &str = "expected direct f64 vector reads";
    let inner = input
        .strip_prefix(br#"{"live_aeneas_f64_index":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc: Document<Declaration<Value, Value>> =
        serde_json::from_slice(inner).map_err(|e| format!("Aeneas f64 JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|f| &f.name).ne(roots)
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), source)?;
    let mut functions = Vec::with_capacity(roots.len());
    let mut actions = Vec::with_capacity(roots.len());
    for f in doc.functions {
        let ty = Scalar::Vector {
            vector: Element::Named(ElementPrimitive::F64),
        };
        let parameters = match f.parameters.as_slice() {
            [v] if *v == json!({"vector":"f64"}) => vec![ty],
            [v, index] if *v == json!({"vector":"f64"}) && index == "u32" => {
                vec![ty, Scalar::Named(Primitive::U32)]
            }
            _ => return Err(INVALID.into()),
        };
        if f.result != "f64" {
            return Err(INVALID.into());
        }
        let decl = Declaration {
            name: f.name,
            parameters,
            result: Scalar::Named(Primitive::F64),
            body: f.body,
        };
        let read = plan(&decl, &[])?;
        if !matches!(read.action, Action::Read(_) | Action::ReadArgument) {
            return Err(INVALID.into());
        }
        functions.push(decl);
        actions.push(read);
    }
    let checked = validate(
        Document {
            version: doc.version,
            functions,
            records: doc.records,
            enums: doc.enums,
            hosts: doc.hosts,
            source_target: doc.source_target,
        },
        roots,
        actions,
    )?;
    Ok((source, checked))
}

fn validate(doc: Document, roots: &[String], actions: Vec<LiveVector>) -> Result<Vec<LiveVector>> {
    let used = doc
        .functions
        .iter()
        .filter_map(|decl| match decl.parameters.first() {
            Some(
                Scalar::Record { record }
                | Scalar::Vector {
                    vector: Element::Record { record },
                },
            ) => Some(*record),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    if used.len() != doc.records.len() {
        return Err(READ.into());
    }
    // Validate every vector operation (including the projected Some arm)
    // and nominal layout before constructing the live word schedules.
    validate_live_vectors(doc, roots, Features::LiveReads, "read")?;
    Ok(actions)
}
#[cfg(test)]
mod tests {
    use super::*;

    fn declaration(body: Value) -> Declaration {
        serde_json::from_value(json!({
            "name": "Sample.load",
            "parameters": [{"vector": "u32"}, "u32"],
            "result": "u32",
            "body": body
        }))
        .unwrap()
    }

    #[test]
    fn nested_bounds_use_distinct_selectors_and_only_the_bound_row() {
        let word = Scalar::Named(Primitive::U32);
        let idx = |n| json!(["cast", "usize", ["literal", n]]);
        let check = |a, b, name: &str, slot: u32| {
            let row = json!({"vector":"u32"});
            nested_read(
                "u32",
                word,
                &json!([
                    "bind",
                    row,
                    ["vector_index", row, ["param", 0], idx(a)],
                    ["vector_index", "u32", [name, slot], idx(b)]
                ]),
            )
        };
        let edge = u32::MAX - 1;
        assert_eq!(
            check(1, edge, "local", 0).unwrap().action,
            Action::Nested {
                outer: 1,
                inner: edge
            }
        );
        assert!(check(1, u32::MAX, "local", 0).is_err());
        assert!(check(u32::MAX, 2, "local", 0).is_err());
        assert!(check(1, 2, "param", 0).is_err());
        assert!(check(1, 2, "local", 1).is_err());
    }

    fn read(operand: Value, slot: u32) -> Value {
        json!([
            "bind",
            "usize",
            ["ret", ["cast", "usize", operand]],
            ["vector_index", "u32", ["param", 0], ["local", slot]]
        ])
    }

    #[test]
    fn direct_or_checked_offset_must_dominate_the_only_read() {
        let i = json!(["param", 1]);
        let local = json!(["local", 0]);
        assert_eq!(
            schedule(&declaration(read(i.clone(), 0))).unwrap(),
            (Item::U32, Action::ReadArgument)
        );
        for (op, offset) in [
            ("add", Offset::Add(u32::MAX)),
            ("sub", Offset::Sub(u32::MAX)),
        ] {
            let selector = json!([op, i, ["literal", u32::MAX]]);
            let body = |tail: Value| declaration(json!(["bind", "u32", selector, tail]));
            assert_eq!(
                schedule(&body(read(local.clone(), 1))).unwrap(),
                (Item::U32, Action::ReadOffset(offset))
            );
            for tail in [
                read(i.clone(), 1),
                read(local.clone(), 0),
                read(json!(["local", 1]), 1),
            ] {
                assert!(schedule(&body(tail)).is_err());
            }
        }
    }

    #[test]
    fn constant_schedule_keeps_both_observations_and_operand_order() {
        let get = |k: u32| {
            json!([
                "vector_index",
                "u32",
                ["param", 0],
                ["cast", "usize", ["literal", k]]
            ])
        };
        for k in [0, 1, u32::MAX - 1] {
            let pair = |op: &str, a: u32, b: u32| {
                json!([
                    "bind",
                    "u32",
                    get(k),
                    ["bind", "u32", get(k), [op, ["local", a], ["local", b]]]
                ])
            };
            assert_eq!(constant_action(&get(k), "u32").unwrap(), Action::Read(k));
            assert_eq!(
                constant_action(&pair("sub", 0, 1), "u32").unwrap(),
                Action::ReadPair {
                    left: k,
                    right: k,
                    op: c::Arithmetic::Sub
                }
            );
            for bad in [pair("sub", 1, 0), pair("add", 0, 0), pair("mul", 0, 1)] {
                assert!(constant_action(&bad, "u32").is_err());
            }
        }
        assert!(constant_action(&get(u32::MAX), "u32").is_err());
    }

    #[test]
    fn indexed_row_projection_requires_the_exact_bound_row_and_field_type() {
        let records: Vec<Record> = serde_json::from_value(json!([{
            "name":"Sample.Point", "fields":[{"name":"x","ty":"u32"},{"name":"enabled","ty":"bool"}]
        }]))
        .unwrap();
        let input = json!({
            "name":"Sample.read", "parameters":[{"vector":{"record":0}}], "result":"bool",
            "body":["bind", {"record":0},
                ["vector_index",{"record":0},["param",0],["cast","usize",["literal",4294967294_u64]]],
                ["ret",["field",0,1,["local",0]]]]
        });
        let read = |value: Value| plan(&serde_json::from_value(value).unwrap(), &records);
        let valid = read(input.clone()).unwrap();
        assert_eq!(valid.action, Action::Read(u32::MAX - 1));
        assert_eq!(valid.element, Item::Bool);
        let LiveReceiver::Row { nominal, row } = valid.receiver else {
            panic!("expected a row")
        };
        assert_eq!(nominal, "Sample.Point");
        assert_eq!(row.operation, c::word_vectors::RowOp::Field(1));
        for (ptr, replacement) in [
            ("/result", json!("u32")),
            ("/body/1/record", json!(1)),
            ("/body/2/1/record", json!(1)),
            ("/body/2/3/1", json!("u32")),
            ("/body/2/3/2/1", json!(u32::MAX)),
            ("/body/2/3/2/1", json!(1_u64 << 32)),
            ("/body/2/3/2/1", json!(u64::MAX)),
            ("/body/3/1/1", json!(1)),
            ("/body/3/1/2", json!(2)),
            ("/body/3/1/3/1", json!(1)),
        ] {
            let mut forged = input.clone();
            *forged.pointer_mut(ptr).unwrap() = replacement;
            assert!(read(forged).is_err(), "admitted {ptr}");
        }
    }

    #[test]
    fn record_identity_and_projection_have_to_agree() {
        let layout =
            |name, key| json!({"name": name, "fields":[{"name":key,"ty":{"vector":"bool"}}]});
        let records: Vec<Record> =
            serde_json::from_value(json!([layout("A", "left"), layout("B", "right")])).unwrap();
        let read = |parent: u32, slot: u32| {
            serde_json::from_value(json!({
                "name": "Sample.get", "parameters": [{"record": 1}], "result": "bool",
                "body": ["vector_index", "bool", ["field", parent, slot, ["param", 0]],
                         ["cast", "usize", ["literal", 1]]]
            }))
            .unwrap()
        };
        let valid = plan(&read(1, 0), &records).unwrap();
        assert!(matches!(valid.receiver, LiveReceiver::Field(name) if name == "right"));
        assert_eq!(valid.action, Action::Read(1));
        assert!(plan(&read(0, 0), &records).is_err());
        assert!(plan(&read(1, 1), &records).is_err());
        assert!(plan(&read(1, 0), &records[..1]).is_err());
    }

    #[test]
    fn optional_reads_check_both_branches_and_the_bound_receiver() {
        for (tag, literal, result, absent) in [
            (
                "u32",
                json!(["literal", u32::MAX]),
                Primitive::U32,
                Absent::Word(u32::MAX),
            ),
            (
                "bool",
                json!(["boolean", false]),
                Primitive::Bool,
                Absent::Flag(false),
            ),
        ] {
            let valid = json!([
                "match_option",
                ["param", 0],
                ["ret", literal],
                [
                    "vector_index",
                    tag,
                    ["local", 0],
                    ["cast", "usize", ["literal", 2]]
                ]
            ]);
            let payload = Payload { vector: tag.into() };
            let check = |body: &Value| optional_read(&payload, Scalar::Named(result), body);
            let (_, fallback, read) = check(&valid).unwrap();
            assert_eq!(fallback, absent);
            assert_eq!(constant_action(&read, tag).unwrap(), Action::Read(2));
            for (path, bad) in [
                ("/1", json!(["local", 0])),
                ("/2/1", json!(["literal", 4294967296u64])),
                ("/2/1", json!(["param", 0])),
                ("/3/2", json!(["param", 0])),
                ("/3/2", json!(["local", 1])),
                ("/3/3/2/1", json!(u32::MAX)),
                ("/3/3/2/1", json!(-1)),
            ] {
                let mut mutated = valid.clone();
                *mutated.pointer_mut(path).unwrap() = bad;
                assert!(check(&mutated).is_err());
            }
            for raw in [
                json!({"option":{"vector":tag,"extra":0}}),
                json!({"option":{"vector":tag},"vector":tag}),
                json!({"option":{"vector":{"bool":null}}}),
            ] {
                assert!(serde_json::from_value::<Parameter>(raw).is_err());
            }
        }
    }

    #[test]
    fn reject_non_words_and_other_selector_operations() {
        for literal in [
            json!(-1),
            json!(1u64 << 32),
            json!(1.0),
            json!("1"),
            json!(null),
        ] {
            let bad = declaration(json!([
                "bind",
                "u32",
                ["add", ["param", 1], ["literal", literal]],
                read(json!(["local", 0]), 1)
            ]));
            assert!(schedule(&bad).is_err());
        }
        for op in ["mul", "call", "wrapping_add"] {
            let bad = declaration(json!([
                "bind",
                "u32",
                [op, ["param", 1], ["literal", 1]],
                read(json!(["local", 0]), 1)
            ]));
            assert!(schedule(&bad).is_err());
        }
    }
}
