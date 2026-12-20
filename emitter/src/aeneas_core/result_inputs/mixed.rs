//! A single exact document, partitioned by its public signatures. No
//! body is retried under another decoder on a failed check.
use super::*;

const INVALID: &str = "expected independent Rust Result matches and indexed word reads";

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Input {
    Result { result: [Leaf; 2] },
    Vector { vector: Leaf },
    Scalar(Leaf),
}

pub(crate) struct Selection {
    pub source: crate::llbc::Source,
    pub layouts: Layouts,
    pub receivers: Vec<Plan>,
    pub vectors: Vec<LiveVector>,
    pub indices: Vec<usize>,
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Selection> {
    let inner = input
        .strip_prefix(br#"{"mixed_aeneas_result_index":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc: Document<Declaration<Leaf, Input>> =
        serde_json::from_slice(inner).map_err(|e| format!("Aeneas mixed reads JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let layouts = Layouts::read(roots, vec![])?;
    let mut receivers = vec![];
    let mut functions = vec![];
    let mut indices = vec![];
    let mut names = vec![];
    for (
        i,
        Declaration {
            name,
            parameters,
            result,
            body,
        },
    ) in doc.functions.into_iter().enumerate()
    {
        use Leaf::{Bool, U32};
        match (parameters.as_slice(), result) {
            (
                [
                    Input::Result {
                        result: kinds @ [U32, Bool],
                    },
                    Input::Scalar(U32),
                ],
                U32,
            ) => {
                let d = Declaration {
                    name,
                    parameters: vec![
                        Shape::Result {
                            result: kinds.map(Payload::from),
                        },
                        Shape::Scalar(U32),
                    ],
                    result: Shape::Scalar(result),
                    body,
                };
                receivers.push(Plan::read(d, &layouts)?);
            }
            ([Input::Vector { vector: U32 }, Input::Scalar(U32)], U32) => {
                let word = Scalar::Named(Primitive::U32);
                indices.push(i);
                names.push(name.clone());
                functions.push(Declaration {
                    name,
                    parameters: vec![
                        Scalar::Vector {
                            vector: Element::Named(ElementPrimitive::U32),
                        },
                        word,
                    ],
                    result: word,
                    body,
                });
            }
            _ => return Err(INVALID.into()),
        }
    }
    if receivers.is_empty() || indices.is_empty() {
        return Err(INVALID.into());
    }
    let vectors = live_index::direct_reads(
        Document {
            version: doc.version,
            functions,
            records: doc.records,
            enums: doc.enums,
            hosts: doc.hosts,
            source_target: doc.source_target,
        },
        &names,
    )?;
    Ok(Selection {
        source,
        layouts,
        receivers,
        vectors,
        indices,
    })
}
