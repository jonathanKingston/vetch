//! Checked public Option<Record> roots use a distinct, source-bound envelope.
//! The private product protocol does not authorize JavaScript publication.
use super::*;
use crate::{compilation::Program, llbc};

pub(crate) struct Bound {
    pub(crate) source: llbc::Source,
    pub(crate) nominal: String,
    pub(crate) program: Program,
}

const BAD: &str = "expected a direct optional field read or fresh conditional record";

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<Bound> {
    let inner = input
        .strip_prefix(br#"{"live_aeneas_record_options":"#)
        .and_then(|b| b.strip_suffix(b"}"))
        .ok_or(BAD)?;
    let doc: Document =
        serde_json::from_slice(inner).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    let [layout] = doc.records.as_slice() else {
        return Err(BAD.into());
    };
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|f| &f.name).ne(roots)
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || layout.fields.is_empty()
        || layout.live_fields().is_none()
    {
        return Err(BAD.into());
    }
    let nominal = layout.name.clone();
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let mut program = lower_scalar_document(doc, roots, Features::RecordOptions)?;
    if program.functions.len() != roots.len() {
        return Err(BAD.into());
    }
    for f in &mut program.functions {
        // Aeneas captures the original option after the payload in Some.
        // A direct projection has no use for that capture. Drop only that
        // argument and parameter. Full Core validation below still rejects
        // any reference to the removed SSA value.
        if let [c::Type::OptionalRecord(record)] = f.parameters.as_slice() {
            let [entry, left, right] = f.blocks.as_mut_slice() else {
                return Err(BAD.into());
            };
            let c::Terminator::MatchOptionalRecord { option, some, none } = &mut entry.terminator
            else {
                return Err(BAD.into());
            };
            let block = match (some.target.0, none.target.0) {
                (1, 2) => left,
                (2, 1) => right,
                _ => return Err(BAD.into()),
            };
            if some.arguments != [*option]
                || !matches!(block.parameters.as_slice(),
                [(_, c::Type::Record(id)), (_, c::Type::OptionalRecord(captured))] if id == record && captured == record)
            {
                return Err(BAD.into());
            }
            some.arguments.clear();
            block.parameters.pop();
        }
    }
    Ok(Bound {
        source,
        nominal,
        program,
    })
}
