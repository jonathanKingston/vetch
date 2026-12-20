//! Fixed-width record-input interchange. The ordinary, private and hosted
//! documents keep their existing scalar decoder. In particular, none of
//! their result, loop-state or expression annotations acquire signed types.
use super::*;

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Leaf {
    Bool,
    U32,
    I32,
}
impl Leaf {
    fn scalar(self) -> Scalar {
        Scalar::Named(match self {
            Self::Bool => Primitive::Bool,
            Self::U32 => Primitive::U32,
            Self::I32 => Primitive::I32,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Products {
    version: u32,
    functions: Vec<Declaration<Leaf>>,
    records: Vec<Record<Leaf>>,
}

/// A field computation needs the original evaluation order, even when
/// the result has a scalar type. Authenticate the whole document before
/// either frontend is used for the live access check.
pub(crate) fn arithmetic(
    bytes: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(
    crate::compilation::Program,
    crate::llbc::Source,
    Vec<String>,
)> {
    arithmetic_document(document(bytes)?, roots, artifacts)
}

fn arithmetic_document(
    doc: Document,
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(
    crate::compilation::Program,
    crate::llbc::Source,
    Vec<String>,
)> {
    let flat = |record: &Record| {
        !record.fields.is_empty()
            && record
                .fields
                .iter()
                .all(|f| matches!(f.ty, Scalar::Named(Primitive::Bool | Primitive::U32)))
    };
    let parent = |record: &Record, child: usize| {
        !record.fields.is_empty()
            && record
                .fields
                .iter()
                .all(|f| matches!(f.ty,Scalar::Record{record} if record==child))
    };
    let layout = match doc.records.as_slice() {
        [leaf] => flat(leaf),
        [a, b] => (flat(a) && parent(b, 0)) || (flat(b) && parent(a, 1)),
        _ => false,
    };
    if !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !layout
    {
        return Err("expected closed source-bound record arithmetic".into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let names = doc.records.iter().map(|r| r.name.clone()).collect();
    Ok((
        lower_scalar_document(doc, roots, Features::Scalar)?,
        source,
        names,
    ))
}

// Authenticate the whole document once. Neither role grants calls, so
// each root belongs to exactly one independent section of the module.
// The same nominal layout and original LLBC must check in both sections.
pub(crate) struct MixedProducts {
    pub(crate) read_indices: Vec<usize>,
    pub(crate) edit_indices: Vec<usize>,
    pub(crate) reads: crate::compilation::Program,
    pub(crate) names: Vec<String>,
    pub(crate) source: crate::llbc::Source,
    pub(crate) edits: record_updates::CheckedUpdates,
}

pub(crate) fn mixed(
    bytes: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<MixedProducts> {
    const BAD: &str = "expected closed read and update roots over one flat product";
    let mut doc = document(bytes)?;
    if !(2..=128).contains(&roots.len())
        || doc.records.len() != 1
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(BAD.into());
    }
    let ns = roots[0].split_once('.').ok_or(BAD)?.0;
    if ns.is_empty()
        || roots.iter().any(|s| {
            !matches!(s.split_once('.'), Some((prefix, name))
        if prefix == ns && !name.is_empty() && !name.contains('.'))
        })
    {
        return Err(BAD.into());
    }
    let mut subset = Document {
        version: doc.version,
        records: doc.records.clone(),
        hosts: vec![],
        enums: vec![],
        functions: vec![],
        source_target: doc.source_target.clone(),
    };
    let mut read_indices = vec![];
    let mut edit_indices = vec![];
    let mut reads = vec![];
    for (i, d) in doc.functions.into_iter().enumerate() {
        if !matches!(d.parameters.first(), Some(Scalar::Record { record: 0 })) {
            return Err(BAD.into());
        }
        match d.result.core() {
            c::Type::Record(c::RecordId(0)) => {
                edit_indices.push(i);
                subset.functions.push(d);
            }
            c::Type::UInt(c::UInt::U32) => {
                read_indices.push(i);
                reads.push(d);
            }
            _ => return Err(BAD.into()),
        }
    }
    if read_indices.is_empty() || edit_indices.is_empty() {
        return Err(BAD.into());
    }
    doc.functions = reads;
    let selected = |indices: &[usize]| {
        indices
            .iter()
            .map(|&i| roots[i].clone())
            .collect::<Vec<_>>()
    };
    let (reads, source, names) = arithmetic_document(doc, &selected(&read_indices), artifacts)?;
    let edits =
        record_updates::bound_updates(subset, &selected(&edit_indices), &source, false, false)?;
    if reads.records != edits.0.records {
        return Err(BAD.into());
    }
    Ok(MixedProducts {
        read_indices,
        edit_indices,
        reads,
        names,
        source,
        edits,
    })
}

pub(crate) fn lower(bytes: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let input: Products = serde_json::from_slice(bytes)
        .map_err(|_| "expected a read-only functional record decision tree")?;
    if input.version != 1 || input.functions.len() != roots.len() {
        return Err("expected all functional product roots in version 1".into());
    }
    let mut functions = Vec::new();
    for decl in input.functions {
        if !matches!(decl.parameters.as_slice(), [Scalar::Record { .. }]) {
            return Err("expected a read-only functional record decision tree".into());
        }
        functions.push(Declaration {
            name: decl.name,
            parameters: decl.parameters,
            result: decl.result.scalar(),
            body: decl.body,
        });
    }
    let doc = Document {
        version: input.version,
        functions,
        records: input
            .records
            .into_iter()
            .map(|r| Record {
                name: r.name,
                fields: r
                    .fields
                    .into_iter()
                    .map(|f| Field {
                        name: f.name,
                        ty: f.ty.scalar(),
                    })
                    .collect(),
            })
            .collect(),
        enums: vec![],
        hosts: vec![],
        source_target: None,
    };
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::Scalar,
        None,
    )
    .map(|(program, _)| program)
}
