//! Private Option<Record> control flow with a single owned result. All
//! inputs are words or flags. No host, borrowed data or vector update
//! can introduce sharing with a caller or observe a moved-from value.
use super::*;
use crate::{compilation::Program, llbc as l};
use serde_json::json;

const PROFILE: &str = "expected a fresh record with one word vector and a private record option";
const SOURCE: &str = "fresh record does not match the bound Rust declarations";
const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const VECTOR: c::VectorElement = c::VectorElement::UInt(c::UInt::U32);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    fresh_aeneas_record: Document,
}

// Check nominal Rust layout and signatures alongside the separately
// verified source and callee equations.
fn adt(id: usize, types: &[Value]) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"builtin":null,"generics":{
        "regions":[],"types":types,"const_generics":[],"trait_refs":[]
    }}}})
}

fn primitive(ty: c::Type) -> Option<Value> {
    match ty {
        WORD => Some(json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})),
        c::Type::Bool => Some(json!({"Untagged":{"Scalar":"Bool"}})),
        _ => None,
    }
}

fn nominal<'a>(
    source: &'a l::Source,
    path: &[&str],
    local: bool,
) -> Option<&'a l::TypeDeclaration> {
    let mut decls = source
        .translated
        .type_decls
        .iter()
        .enumerate()
        .filter_map(|(id, d)| {
            let d = d.as_ref()?;
            let names = d.item_meta.name.iter().map(l::PathPart::ident);
            (names.eq(path.iter().copied().map(Some))
                && d.def_id == id
                && d.item_meta.is_local == local
                && !d.item_meta.is_extern)
                .then_some(d)
        });
    let found = decls.next()?;
    decls.next().is_none().then_some(found)
}

fn verify_source(doc: &Document, rust: &l::Source, namespace: &str) -> Option<()> {
    let layout = doc.records.first()?;
    let krate = rust.translated.crate_name.as_str();
    let (prefix, key) = layout.name.split_once('.')?;
    if prefix != namespace || namespace.is_empty() || krate.is_empty() {
        return None;
    }
    let record = nominal(rust, &[krate, key], true)?;
    let option = nominal(rust, &["core", "option", "Option"], false)?;
    let vector = nominal(rust, &["alloc", "vec", "Vec"], false)?;
    let fields = record.kind.get("Struct")?.as_array()?;
    if !record.item_meta.attr_info.public
        || fields.len() != layout.fields.len()
        || record.generics.values().any(|v| !v.is_empty())
    {
        return None;
    }
    for (expected, field) in layout.fields.iter().zip(fields) {
        let ty = match expected.ty.core() {
            c::Type::Vector(VECTOR) => adt(vector.def_id, &[primitive(WORD)?]),
            t => primitive(t)?,
        };
        if field.get("name")? != &expected.name
            || field.get("ty")? != &ty
            || !field.pointer("/attr_info/public")?.as_bool()?
        {
            return None;
        }
    }
    for (i, d) in doc.functions.iter().enumerate() {
        let mut candidates = rust.translated.fun_decls.iter().flatten().filter(|f| {
            f.item_meta.is_local
                && f.item_meta.name.first().and_then(l::PathPart::ident) == Some(krate)
                && qualified_rust_declaration(namespace, rust, f.def_id).as_ref() == Some(&d.name)
        });
        let f = candidates.next()?;
        let inputs = d
            .parameters
            .iter()
            .map(|ty| primitive(ty.core()))
            .collect::<Option<Vec<_>>>()?;
        let base = adt(record.def_id, &[]);
        let output = if matches!(d.result, Scalar::OptionalRecord { .. }) {
            adt(option.def_id, &[base])
        } else {
            base
        };
        if candidates.next().is_some()
            || f.item_meta.is_extern
            || f.src != "Normal"
            || f.generics.values().any(|v| !v.is_empty())
            || f.body.get("Structured").is_none()
            || (i == 0 && !f.item_meta.attr_info.public)
            || f.signature
                != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
                "inputs":inputs,"output":output})
        {
            return None;
        }
    }
    Some(())
}

// There is exactly one vector in a result and its only source is a
// fresh allocation. Rebuilding a record can forward that vector but
// cannot expose two aliases, read through it, append or mutate it.
fn pure(step: &c::Operation) -> bool {
    use c::Operation as Op;
    matches!(
        step,
        Op::VectorEmpty(VECTOR)
            | Op::Record { .. }
            | Op::RecordField { .. }
            | Op::OptionalRecordSome(_)
            | Op::OptionalRecordNone(_)
            | Op::Literal(
                c::Value::Bool(_)
                    | c::Value::UInt {
                        ty: c::UInt::U32,
                        ..
                    }
            )
            | Op::Binary {
                ty: c::UInt::U32,
                op: c::Arithmetic::Add | c::Arithmetic::Sub,
                overflow: c::Overflow::Checked,
                ..
            }
            | Op::Copy(_)
            | Op::Call { .. }
    )
}

fn closed_tree(body: &Value, fuel: usize) -> bool {
    let Some(next) = fuel.checked_sub(1) else {
        return false;
    };
    match parts(body) {
        Ok(("ret", [_]) | ("call" | "add" | "sub", [_, _])) => true,
        Ok(("bind" | "branch", [_, a, b]) | ("match_optional_record", [_, _, _, a, b])) => {
            closed_tree(a, next) && closed_tree(b, next)
        }
        _ => false,
    }
}

pub(crate) fn lower(input: &[u8], roots: &[String], files: &SourceArtifacts) -> Result<Program> {
    let Envelope {
        fresh_aeneas_record: doc,
    } = serde_json::from_slice(input).map_err(|_| PROFILE)?;
    let [layout] = doc.records.as_slice() else {
        return Err(PROFILE.into());
    };
    let [root] = roots else {
        return Err(PROFILE.into());
    };
    let Some(first) = doc.functions.first() else {
        return Err(PROFILE.into());
    };
    let (namespace, _) = root.split_once('.').ok_or(PROFILE)?;
    let record = c::Type::Record(c::RecordId(0));
    let optional = c::Type::OptionalRecord(c::RecordId(0));
    if doc.version != 1
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.functions.len() > 256
        || first.name != *root
        || first.result.core() != record
        || !doc.functions.iter().any(|d| d.result.core() == optional)
        || doc.functions.iter().any(|d| {
            !closed_tree(&d.body, 128)
                || ![record, optional].contains(&d.result.core())
                || d.parameters
                    .iter()
                    .any(|t| !matches!(t.core(), WORD | c::Type::Bool))
        })
        || layout
            .fields
            .iter()
            .filter(|f| f.ty.core() == c::Type::Vector(VECTOR))
            .count()
            != 1
        || layout
            .fields
            .iter()
            .any(|f| !matches!(f.ty.core(), WORD | c::Type::Bool | c::Type::Vector(VECTOR)))
    {
        return Err(PROFILE.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), Some(files))?;
    verify_source(&doc, &source, namespace).ok_or(SOURCE)?;
    let (program, ids) = lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::Scalar,
        None,
    )?;
    if ids.len() != doc.functions.len()
        || program.functions.iter().flat_map(|f| &f.blocks).any(|b| {
            !b.instructions.iter().all(|step| pure(&step.operation))
                || !matches!(
                    b.terminator,
                    c::Terminator::Jump(_)
                        | c::Terminator::Return(_)
                        | c::Terminator::Branch { .. }
                        | c::Terminator::MatchOptionalRecord { .. }
                )
        })
    {
        return Err(PROFILE.into());
    }
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn record_moves_do_not_allow_growth_or_a_repeated_fallback() {
        let call = json!(["call", "Demo.fresh", []]);
        let no = json!(["bind", "u32", ["add", ["param", 1], ["literal", 1]], call]);
        let mut body = json!([
            "match_optional_record",
            0,
            [],
            ["local", 0],
            ["ret", ["local", 1]],
            no
        ]);
        assert!(closed_tree(&body, 128));
        assert!(!closed_tree(&body, 2));
        for replacement in [
            json!(["loop", "bool", [], [], call]),
            json!(["vector_append", "u32", [], []]),
            json!(["match_option", ["local", 0], call, call]),
        ] {
            body[5] = replacement;
            assert!(!closed_tree(&body, 128));
        }
        assert!(pure(&c::Operation::VectorEmpty(VECTOR)));
        assert!(!pure(&c::Operation::VectorEmpty(c::VectorElement::Bool)));
        assert!(!pure(&c::Operation::VectorAppend {
            vector: c::ValueId(0),
            value: c::ValueId(1)
        }));
    }
}
