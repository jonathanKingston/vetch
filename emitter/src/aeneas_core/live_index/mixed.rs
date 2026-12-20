//! A mixed document binds all root positions before either family is lowered.
//! Root bodies are independent. Neither family admits calls to another root.
use super::*;

pub(crate) enum Slot {
    Vector(usize),
    Scalar(usize),
}

pub(crate) struct Mixed<V = Vec<LiveVector>> {
    pub slots: Vec<Slot>,
    pub vector_roots: Vec<String>,
    pub vectors: V,
    pub scalars: Vec<c::Function>,
}

const MIXED: &str = "expected independent vector reads and checked scalar offsets";

pub(crate) fn lower_mixed(
    input: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Mixed)> {
    let inner = input
        .strip_prefix(br#"{"mixed_aeneas_index":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(MIXED)?;
    let (doc, rust) = bound_document(inner, roots, source)?;
    Ok((rust, partition(doc)?))
}

fn partition(mut doc: IndexDocument) -> Result<Mixed> {
    let mut slots = Vec::with_capacity(doc.functions.len());
    let mut vectors = Vec::new();
    let mut offsets = Vec::new();
    let mut vector_roots = Vec::new();
    for raw in doc.functions {
        // Classify by the signature first. A failed vector plan cannot be
        // retried as an owned operation by this partition.
        if matches!(
            raw.parameters.as_slice(),
            [Parameter::Ordinary(SignedType::Ordinary(Scalar::Named(
                Primitive::U32
            )))]
        ) {
            let (decl, absent) = separate(raw)?;
            if absent.is_some() {
                return Err(MIXED.into());
            }
            slots.push(Slot::Scalar(offsets.len()));
            offsets.push(decl);
        } else {
            slots.push(Slot::Vector(vectors.len()));
            vector_roots.push(raw.name.clone());
            vectors.push(raw);
        }
    }
    if offsets.is_empty() || vectors.is_empty() {
        return Err(MIXED.into());
    }
    doc.functions = vectors;
    let vectors = lower_reads(doc, &vector_roots)?;
    let scalars = lower_offsets(offsets)?;
    Ok(Mixed {
        slots,
        vector_roots,
        vectors,
        scalars,
    })
}

pub(in crate::aeneas_core) fn lower_offsets(offsets: Vec<Declaration>) -> Result<Vec<c::Function>> {
    offsets
        .into_iter()
        .map(|decl| {
            if !offset::companion(&decl) {
                return Err("expected a checked u32 offset".into());
            }
            offset::lower(decl.name, decl.body)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read() -> Value {
        json!({"name":"M.get","parameters":[{"vector":"u32"},"u32"],"result":"u32",
            "body":["bind","usize",["ret",["cast","usize",["param",1]]],["vector_index","u32",["param",0],["local",0]]]})
    }

    fn arithmetic(op: &str, n: u32) -> Value {
        json!({"name":"M.compute","parameters":["u32"],"result":"u32",
            "body":[op,["param",0],["literal",n]]})
    }

    fn decode(functions: Vec<Value>) -> Result<Mixed> {
        partition(serde_json::from_value(json!({"version":1,"functions":functions})).unwrap())
    }

    #[test]
    fn both_families_must_be_present_and_closed() {
        assert!(decode(vec![read()]).is_err());
        assert!(decode(vec![arithmetic("add", 1)]).is_err());
        for op in ["add", "sub"] {
            let scalar = arithmetic(op, u32::MAX);
            let mixed = decode(vec![scalar.clone(), read()]).unwrap();
            assert!(matches!(
                mixed.slots.as_slice(),
                [Slot::Scalar(0), Slot::Vector(0)]
            ));
            assert_eq!(mixed.scalars.len(), 1);
            assert_eq!(mixed.vectors.len(), 1);
            assert_eq!(mixed.vector_roots, ["M.get"]);
            for (path, value) in [
                ("/body/0", json!("mul")),
                ("/body/1", json!(["param", 1])),
                ("/body/2", json!(["literal", 4294967296u64])),
                ("/result", json!("i32")),
                ("/body", json!(["call", "M.get", []])),
            ] {
                let mut wrong = scalar.clone();
                *wrong.pointer_mut(path).unwrap() = value;
                assert_eq!(
                    decode(vec![read(), wrong]).err().as_deref(),
                    Some("expected a checked u32 offset"),
                    "{path}"
                );
            }
            let mut vector = read();
            vector["body"] = scalar["body"].clone();
            assert!(decode(vec![vector, scalar]).is_err());
        }
    }
}
