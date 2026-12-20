//! A closed, linear chain of functional pushes. A Vec supplied by the caller
//! could already exceed the dense JS bound on a 64-bit source. Here the number
//! of successful pushes is the length, independent of all argument values.
use super::*;

fn scalar(ty: Scalar) -> bool {
    matches!(ty, Scalar::Named(Primitive::Bool | Primitive::U32))
}

pub(crate) fn lower(bytes: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = document(bytes)?;
    if !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.source_target.is_some()
        || doc.functions.len() != roots.len()
        || roots.is_empty()
        || doc
            .records
            .iter()
            .any(|record| record.fields.iter().any(|f| !scalar(f.ty)))
    {
        return Err("fresh vectors require closed roots and flat scalar records".into());
    }
    if !doc
        .functions
        .iter()
        .any(|d| matches!(d.result, Scalar::Vector { .. }))
    {
        return Err("fresh vector result required".into());
    }
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::FreshVectors,
        None,
    )
    .map(|(program, _)| program)
}

// Accept a source-bound private decoder only inside an assembled vector
// module. The ordinary fresh mode still requires its plain interchange.
pub(crate) fn bound_words(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<crate::compilation::Program> {
    const BAD: &str = "expected a fresh word vector with the original parameter order";
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Bound {
        private_aeneas_result: Document,
    }
    let bound: Bound = serde_json::from_slice(input).map_err(|_| BAD)?;
    let doc = bound.private_aeneas_result;
    if doc.version != 1
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || roots.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(BAD.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let context = crate::llbc_unit::source_records(&source, c::PointerWidth::Bits64, &[], false)?;
    for f in &doc.functions {
        let (_, name) = f.name.split_once('.').ok_or(BAD)?;
        let d = crate::compilation::word_vectors::public_root(&source, name)?;
        if f.result.core() != c::Type::Vector(c::VectorElement::UInt(c::UInt::U32))
            || !f
                .parameters
                .iter()
                .all(|p| matches!(p, Scalar::Named(Primitive::U32)))
        {
            return Err(BAD.into());
        }
        let original = context.returned_word_parameters(d, f.parameters.len())?;
        let mut body = &f.body;
        for (i, slot) in original.iter().enumerate() {
            let push = if i + 1 == original.len() {
                body
            } else {
                let ("bind", [_, push, next]) = parts(body)? else {
                    return Err(BAD.into());
                };
                body = next;
                push
            };
            let ("vector_append", [_, _, item]) = parts(push)? else {
                return Err(BAD.into());
            };
            if *item != serde_json::json!(["param", slot]) {
                return Err(BAD.into());
            }
        }
    }
    // The existing grammar verifies every intermediate type and that each
    // vector receiver is exactly the result of the previous append.
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::FreshVectors,
        None,
    )
    .map(|(program, _)| program)
}

fn parameter(value: &Value) -> bool {
    matches!(parts(value), Ok(("param", [index])) if index.as_u64().is_some())
}

// This is also call discovery for this closed grammar. No nested operands
// besides parameter references and flat constructors can hide a dependency.
// The ordinary expression, layout and Core checks still validate all types.
pub(super) fn check(function: &Declaration) -> Result<()> {
    // A literal step on the root's one word cannot call a vector
    // constructor or retain its result. Still require a vector above.
    if offset::companion(function) {
        return Ok(());
    }
    let Scalar::Vector { vector } = function.result else {
        return Err("fresh vector result required".into());
    };
    if !function.parameters.iter().copied().all(scalar)
        || !matches!(
            vector,
            Element::Named(ElementPrimitive::Bool | ElementPrimitive::U32) | Element::Record { .. }
        )
    {
        return Err("unsupported fresh vector signature".into());
    }
    let element = vector.core();
    let mut cursor = &function.body;
    let mut length = 0u32;
    loop {
        let (push, next) = match parts(cursor)? {
            ("bind", [ty, step, rest]) => {
                let bound: Scalar =
                    serde_json::from_value(ty.clone()).map_err(|_| "unsupported bind type")?;
                if bound.core() != function.result.core() {
                    return Err("fresh vector bind type mismatch".into());
                }
                (step, Some(rest))
            }
            _ => (cursor, None),
        };
        let ("vector_append", [tag, base, item]) = parts(push)? else {
            return Err("expected linear fresh vector append".into());
        };
        if render_replay::parse_element(tag)? != element {
            return Err("functional vector append element type mismatch".into());
        }
        match (length.checked_sub(1), parts(base)?) {
            (None, ("vector_empty", [tag])) if render_replay::parse_element(tag)? == element => {}
            (Some(last), ("local", [index])) if index.as_u64() == Some(u64::from(last)) => {}
            _ => return Err("expected empty vector or preceding append result".into()),
        }
        let valid = match vector {
            Element::Named(_) => parameter(item),
            Element::Record { record } => matches!(parts(item)?,
                ("record", [id, fields]) if id.as_u64() == u64::try_from(record).ok()
                    && fields.as_array().is_some_and(|args| args.iter().all(parameter))),
        };
        if !valid {
            return Err(
                "fresh vector item must be a scalar parameter or flat record of parameters".into(),
            );
        }
        length = length
            .checked_add(1)
            .ok_or("fresh vector exceeds dense length limit")?;
        match next {
            Some(rest) => cursor = rest,
            None => return Ok(()),
        }
    }
}

// The extractor can share a previous, pure String::from(&str). Remember the
// source parameter for each such local. A vector local instead carries the
// unique receiver, and only the most recent receiver may flow to a push.
fn text_operands(function: &Declaration) -> Result<Vec<usize>> {
    const BAD: &str = "expected a fresh sequence of borrowed string copies";
    if function.result.core() != c::Type::Vector(c::VectorElement::String)
        || function.parameters.is_empty()
        || !function
            .parameters
            .iter()
            .all(|ty| ty.core() == c::Type::Str)
    {
        return Err(BAD.into());
    }
    let mut strings = BTreeMap::new();
    let mut receiver = None;
    let mut operands = vec![];
    let mut cursor = &function.body;
    let mut slot = 0u64;
    loop {
        let (step, rest) = match parts(cursor)? {
            ("bind", [ty, step, rest]) => {
                if ty == "string" {
                    let ("string_from_str", [source]) = parts(step)? else {
                        return Err(BAD.into());
                    };
                    let ("param", [index]) = parts(source)? else {
                        return Err(BAD.into());
                    };
                    let index = index
                        .as_u64()
                        .and_then(|i| usize::try_from(i).ok())
                        .filter(|&i| i < function.parameters.len())
                        .ok_or(BAD)?;
                    strings.insert(slot, index);
                    cursor = rest;
                    slot += 1;
                    continue;
                }
                if ty != &serde_json::json!({"vector":"string"}) {
                    return Err(BAD.into());
                }
                (step, Some(rest))
            }
            _ => (cursor, None),
        };
        let ("vector_append", [tag, base, item]) = parts(step)? else {
            return Err(BAD.into());
        };
        let ("local", [id]) = parts(item)? else {
            return Err(BAD.into());
        };
        let first_or_latest = match (receiver, parts(base)?) {
            (None, ("vector_empty", [element])) => element == "string",
            (Some(last), ("local", [index])) => index.as_u64() == Some(last),
            _ => false,
        };
        if tag != "string" || !first_or_latest || operands.len() >= u32::MAX as usize {
            return Err(BAD.into());
        }
        operands.push(*strings.get(&id.as_u64().ok_or(BAD)?).ok_or(BAD)?);
        let Some(next) = rest else {
            return Ok(operands);
        };
        receiver = Some(slot);
        slot += 1;
        cursor = next;
    }
}

pub(crate) fn text_copies(bytes: &[u8], roots: &[String]) -> Result<Vec<(usize, Vec<usize>)>> {
    let doc = document(bytes)?;
    if roots.is_empty()
        || roots.len() > 256
        || roots.len() != doc.functions.len()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.source_target.is_some()
    {
        return Err("fresh string vectors require a closed text-only document".into());
    }
    // The manifest has unique, nonempty names. Check exact coverage before
    // reusing the same Core constructor as the LLBC text vector producer.
    roots
        .iter()
        .map(|name| {
            let f = doc
                .functions
                .iter()
                .find(|f| f.name == *name)
                .ok_or("missing functional root")?;
            Ok((f.parameters.len(), text_operands(f)?))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use crate::compilation::{compile, compile_fresh_aeneas};
    use serde_json::{Value, json};

    const MANIFEST: &[u8] = br#"{"roots":["other"],"exports":[{"name":"out","function":0}],"boundary":"checked_rust_scalars"}"#;

    fn document() -> Value {
        json!({"version":1, "functions":[{"name":"other","parameters":["bool","bool"],"result":{"vector":"bool"},
            "body":["bind",{"vector":"bool"},["vector_append","bool",["vector_empty","bool"],["param",1]],
                ["bind",{"vector":"bool"},["vector_append","bool",["local",0],["param",1]],
                ["vector_append","bool",["local",1],["param",0]]]]}]})
    }

    #[test]
    fn fresh_vectors_accept_only_opted_in_linear_construction() {
        use core_ir::{FunctionId, Value::Bool};
        let source = document().to_string();
        assert!(compile("aeneas", source.as_bytes(), MANIFEST).is_err());
        let unit = compile_fresh_aeneas(source.as_bytes(), MANIFEST).unwrap();
        let result = unit
            .execute(FunctionId(0), &[Bool(false), Bool(true)], 1000)
            .unwrap();
        let core_ir::Value::Vector { elements, .. } = result else {
            panic!("expected vector")
        };
        assert_eq!(elements.as_ref(), &[Bool(true), Bool(true), Bool(false)]);
    }

    #[test]
    fn independent_offsets_cannot_reach_a_vector_or_replace_its_constructor() {
        let policy = br#"{"roots":["x","other"],"exports":[{"name":"rows","function":1},{"name":"step","function":0}],"boundary":"checked_rust_scalars"}"#;
        let mut doc = document();
        let offset = json!({"name":"x","parameters":["u32"],"result":"u32",
            "body":["sub",["param",0],["literal",3]]});
        doc["functions"].as_array_mut().unwrap().insert(0, offset);
        let compile = |value: &Value| compile_fresh_aeneas(value.to_string().as_bytes(), policy);
        let unit = compile(&doc).unwrap();
        assert_eq!(unit.exports()[0].name, "rows");
        for (pointer, bad) in [
            ("/functions/0/body", json!(["call", "other", []])),
            ("/functions/0/body/2/1", json!(4294967296u64)),
            (
                "/functions/1/body/2/3",
                json!(["call", "x", [["literal", 3]]]),
            ),
        ] {
            let mut wrong = doc.clone();
            *wrong.pointer_mut(pointer).unwrap() = bad;
            assert!(compile(&wrong).is_err());
        }
        doc["functions"][1] = doc["functions"][0].clone();
        doc["functions"][1]["name"] = json!("other");
        assert!(compile(&doc).is_err());
    }

    #[test]
    fn fresh_vectors_reject_stale_aliases_effects_and_bad_signatures() {
        for (path, replacement) in [
            ("/body/3/3/2", json!(["local", 0])),
            ("/body/3/2/2", json!(["vector_empty", "bool"])),
            ("/body/2/2", json!(["param", 0])),
            ("/body/2/2/1", json!("u32")),
            ("/parameters/0", json!({"vector":"bool"})),
            ("/parameters/0", json!("u32")),
            ("/body/1", json!({"vector":"u32"})),
            ("/body/2/3", json!(["call", "other", []])),
            ("/body/3/2", json!(["loop", "bool", [], []])),
            ("/body/3/3/3", json!(["param", 2])),
            ("/body/3/3/3", json!(["local", 0])),
            ("/result", json!({"vector":"u8"})),
        ] {
            let mut doc = document();
            *doc["functions"][0].pointer_mut(path).unwrap() = replacement;
            assert!(
                compile_fresh_aeneas(doc.to_string().as_bytes(), MANIFEST).is_err(),
                "{doc}"
            );
        }
    }
}
