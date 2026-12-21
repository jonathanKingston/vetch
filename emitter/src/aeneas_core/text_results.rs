//! Closed, conditional &str -> Result<String, u32>. The original loan,
//! conversion and drop witnesses must agree before constructing Core.
use super::*;
use serde_json::json;

const INVALID: &str = "expected a conditional borrowed text Rust Result";

use crate::compilation::{TextResultError as ErrorInput, TextResultPlan as Plan};

impl Plan {
    fn read(d: Declaration<Value, Value>) -> Result<Self> {
        if d.result != json!({"result":["string","u32"]}) || !matches!(d.parameters.len(), 2 | 3) {
            return Err(INVALID.into());
        }
        let index = |ty: &str| d.parameters.iter().position(|p| p == ty).ok_or(INVALID);
        let view = index("str")?;
        let flag = index("bool")?;
        let ("branch", [guard, yes, no]) = parts(&d.body)? else {
            return Err(INVALID.into());
        };
        if guard != &json!(["param", flag]) {
            return Err(INVALID.into());
        }
        let success = json!([
            "bind",
            "string",
            ["string_from_str", ["param", view]],
            ["ret", ["result_ok", "u32", ["local", 0]]]
        ]);
        let positive = yes == &success;
        if !positive && no != &success {
            return Err(INVALID.into());
        }
        let failure = if positive { no } else { yes };
        let ("ret", [err]) = parts(failure)? else {
            return Err(INVALID.into());
        };
        let ("result_err", [ty, operand]) = parts(err)? else {
            return Err(INVALID.into());
        };
        if ty != "string" {
            return Err(INVALID.into());
        }
        let error = match (d.parameters.len(), parts(operand)?) {
            (2, ("literal", [n])) => ErrorInput::Literal(
                n.as_u64()
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or(INVALID)?,
            ),
            (3, ("param", [n])) if n.as_u64() == Some(index("u32")? as u64) => {
                ErrorInput::Parameter(index("u32")?)
            }
            _ => return Err(INVALID.into()),
        };
        Ok(Self {
            view,
            flag,
            positive,
            error,
        })
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Vec<Plan>)> {
    let bytes = input
        .strip_prefix(br#"{"live_aeneas_text_result":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc: Document<Declaration<Value, Value>> =
        serde_json::from_slice(bytes).map_err(|e| format!("Aeneas text Result JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || !doc.records.is_empty()
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let plans = doc
        .functions
        .into_iter()
        .map(Plan::read)
        .collect::<Result<_>>()?;
    Ok((source, plans))
}
